"""Independent checks for native certificates, graph predicates and minor verdicts."""

import argparse
from itertools import combinations
import json
from pathlib import Path
from random import Random
import runpy
import subprocess

import networkx as nx
from pysat.solvers import Solver


def word(graph):
    assert list(graph) == list(range(len(graph)))
    return nx.to_graph6_bytes(graph, header=False).decode().strip()


def check_model(graph, masks):
    assert len(masks) == 7
    bags = [{v for v in graph if mask >> v & 1} for mask in masks]
    used = set()
    for mask, bag in zip(masks, bags):
        assert bag and mask == sum(1 << v for v in bag)
        assert used.isdisjoint(bag) and nx.is_connected(graph.subgraph(bag))
        used |= bag
    assert all(any(graph.has_edge(u, v) for u in left for v in right)
               for left, right in combinations(bags, 2))


def graph_pairs(graph):
    return [(u, v) for v in graph for u in range(v)]


def planarity_profile(graph):
    return "".join("1" if nx.check_planarity(graph.subgraph(set(graph) - {u, v}))[0]
                   else "0" for u, v in graph_pairs(graph))


def z3_minor(graph, timeout_ms):
    """SAT with layered reachability from each bag's minimum vertex."""
    n = len(graph)
    if n < 7:
        return "unsat", []
    clauses = ["(set-option :timeout %d)" % timeout_ms, "(set-logic QF_UF)"]

    def define(name, formula):
        clauses.append(f"(define-fun {name} () Bool {formula})")

    def assertion(formula):
        clauses.append(f"(assert {formula})")

    def either(values):
        values = " ".join(values)
        return f"(or {values})" if values else "false"

    def x(bag, vertex):
        return f"x{bag}_{vertex}"

    for v in graph:
        for bag in range(7):
            clauses.append(f"(declare-const {x(bag, v)} Bool)")
        for left, right in combinations(range(7), 2):
            assertion(f"(or (not {x(left, v)}) (not {x(right, v)}))")

    for bag in range(7):
        for v in graph:
            previous = [x(bag, u) for u in range(v)]
            define(f"r{bag}_{v}_0", f"(and {x(bag, v)} (not {either(previous)}))")
            if bag:
                assertion(f"(=> {x(bag, v)} {either(x(bag-1, u) for u in range(v))})")
        assertion(either(x(bag, v) for v in graph))
        for layer in range(1, n - 6):
            for v in graph:
                reached = either(f"r{bag}_{u}_{layer-1}" for u in [v, *graph[v]])
                define(f"r{bag}_{v}_{layer}", f"(and {x(bag, v)} {reached})")
        for v in graph:
            assertion(f"(=> {x(bag, v)} r{bag}_{v}_{n-7})")

    directed = [(u, v) for a, b in graph.edges for u, v in [(a, b), (b, a)]]
    for left, right in combinations(range(7), 2):
        assertion(either(f"(and {x(left, u)} {x(right, v)})" for u, v in directed))

    symbols = [x(bag, v) for bag in range(7) for v in graph]
    query = "\n".join([*clauses, "(check-sat)", "(get-value (" + " ".join(symbols) + "))"])
    run = subprocess.run(["z3", "-in"], input=query, text=True, capture_output=True)
    verdict, _, contents = run.stdout.partition("\n")
    assert verdict in {"sat", "unsat", "unknown"}, (run.stdout, run.stderr)
    if verdict != "sat":
        return verdict, []
    values = contents.replace("(", " ").replace(")", " ").split()
    model = dict(zip(values[::2], values[1::2]))
    masks = [sum(1 << v for v in graph if model[x(bag, v)] == "true") for bag in range(7)]
    check_model(graph, masks)
    return verdict, masks


def fixtures():
    minus = nx.complete_graph(7)
    minus.remove_edge(0, 1)
    k7_subdivided = minus.copy()
    k7_subdivided.add_edges_from([(0, 7), (7, 1)])
    ico = nx.convert_node_labels_to_integers(nx.icosahedral_graph())
    apex_joins = {edge: nx.convert_node_labels_to_integers(
        nx.full_join(ico, nx.complete_graph(2) if edge else nx.empty_graph(2), rename=("b", "a")))
                 for edge in (False, True)}
    return {
        "K7": (nx.complete_graph(7), 6, False, True),
        "K7_minus": (minus, 5, True, False),
        "K7_subdivided": (k7_subdivided, 2, False, True),
        "K2222": (nx.complete_multipartite_graph(2, 2, 2, 2), 6, True, False),
        "K1_join_K2222": (nx.complete_multipartite_graph(1, 2, 2, 2, 2), 7, False, True),
        "K22222": (nx.complete_multipartite_graph(2, 2, 2, 2, 2), 8, False, True),
        "K334": (nx.complete_multipartite_graph(3, 3, 4), 6, False, False),
        "K2_join_independent12": (nx.complete_multipartite_graph(1, 1, 12), 2, True, False),
        "K2_join_icosahedron": (apex_joins[True], 7, True, False),
        "2K1_join_icosahedron": (apex_joins[False], 7, True, False),
        "two_components": (nx.disjoint_union(nx.path_graph(3), nx.complete_graph(7)), 0, False, True),
    }


def inspect(binary, graphs, mode, timeout):
    lines = "".join(f"{name} {word(graph)}\n" for name, graph in graphs.items())
    result = subprocess.run([binary, mode, str(timeout)], input=lines, text=True,
                            capture_output=True, check=True)
    records = {}
    for line in result.stdout.splitlines():
        name, kappa, profile, verdict, method, *bags = line.split()
        assert name in graphs and name not in records
        if int(verdict) == 10:
            check_model(graphs[name], list(map(int, bags)))
        else:
            assert not bags
        records[name] = int(kappa), profile, int(verdict), method
    assert records.keys() == graphs.keys()
    return records


def test_pruned_export(generator):
    run = subprocess.run([generator, "-D1", "7", "0:1"], text=True,
                         capture_output=True, check=True)
    encoded, = run.stdout.splitlines()
    complement = nx.from_graph6_bytes(encoded.encode())
    assert len(complement) == 7 and complement.number_of_edges() == 1
    assert max(dict(complement.degree()).values()) == 1
    print("PASS pruned graph6 export on K7 and K7-minus", flush=True)


def selftest(binary, timeout):
    suite = fixtures()
    suite["K8"] = (nx.complete_graph(8), 7, False, True)
    for m in range(5):
        graph = nx.complete_graph(9)
        graph.remove_edges_from((2*i, 2*i+1) for i in range(m))
        suite[f"K9_minus_{m}_matching_edges"] = (graph, 7 if m else 8, False, True)
    assert chromatic_number(suite["K2_join_icosahedron"][0])[0] == 6
    assert chromatic_number(suite["2K1_join_icosahedron"][0])[0] == 5
    graphs = {name: data[0] for name, data in suite.items()}
    independent = {}
    for name, (graph, kappa, apex, minor) in suite.items():
        k = nx.node_connectivity(graph)
        pairs = planarity_profile(graph)
        status, _ = z3_minor(graph, timeout)
        assert (k, "1" in pairs, status) == (kappa, apex, "sat" if minor else "unsat"), (
            name, k, pairs, status)
        independent[name] = (k, pairs, 10 if minor else 20)
        print(f"PASS {name} kappa={k} pairs={len(pairs)} 2apex={apex} z3={status}", flush=True)
    for mode in ("inspect", "sat"):
        for name, result in inspect(binary, graphs, mode, timeout).items():
            assert result[:2] == independent[name][:2], (mode, name, result)
            assert result[:3] == independent[name], (mode, name, result)
            print(f"PASS {mode} {name} verdict={result[2]} method={result[3]}", flush=True)

    rng = Random(731)
    samples = {f"random_{n}_{p}": nx.gnp_random_graph(n, p/10, seed=rng.randrange(1 << 32))
               for n in range(7, 12) for p in (3, 5, 7, 9)}
    for name, (kappa, pairs, verdict, _) in inspect(binary, samples, "inspect", timeout).items():
        graph = samples[name]
        assert (kappa, pairs) == (nx.node_connectivity(graph), planarity_profile(graph)), name
        status, _ = z3_minor(graph, timeout)
        assert verdict == {"sat": 10, "unsat": 20}[status], name
        if len(graph) >= 8:
            six_cut = any(not nx.is_connected(graph.subgraph(set(graph) - set(cut)))
                          for cut in combinations(graph, 6))
            assert six_cut == (kappa < 7), name
    print(f"PASS {len(samples)} seeded cross-checks", flush=True)

    # Reuse the original constructions, running the original checks on each.
    namespace = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                                   "hc7_s0_constant_tw_probe" / "verify_families.py"))
    tests = namespace["main"].__globals__
    original = tests["check_host"]

    def record(graph, colours):
        original(graph, colours)
        assert nx.check_planarity(graph.subgraph(set(graph) - {"a", "b"}))[0]
        print(f"PASS verify_families n={len(graph)} kappa=7 planar-deletion=a,b", flush=True)

    tests["check_host"] = record
    tests["main"]()


def chromatic_number(graph):
    vertices = len(graph)
    for colours in range(1, vertices + 1):
        clauses = [[v*colours+c for c in range(1, colours+1)] for v in graph]
        clauses += [[-(u*colours+c), -(v*colours+c)]
                    for u, v in graph.edges for c in range(1, colours+1)]
        with Solver(name="g4", bootstrap_with=clauses) as solver:
            if not solver.solve():
                continue
            positive = {lit for lit in solver.get_model() if lit > 0}
            assignment = [next(c for c in range(1, colours+1) if v*colours+c in positive)
                          for v in graph]
            assert all(assignment[u] != assignment[v] for u, v in graph.edges)
            return colours, assignment
    raise AssertionError("no colouring at order bound")


def check_records(args):
    seen = set()
    checked = 0
    for path in args.records:
        with path.open() as stream:
            for line in stream:
                if not line.startswith("RECORD "):
                    continue
                _, group, name, encoded, result, delta, *bags = line.split()
                graph = nx.from_graph6_bytes(encoded.encode())
                if group == "small":
                    graph = nx.complement(graph)
                assert min(dict(graph.degree()).values()) == int(delta)
                if result == "minor":
                    check_model(graph, list(map(int, bags)))
                    checked += 1
                    continue
                encoded = word(graph)
                if encoded in seen:
                    continue
                seen.add(encoded)
                kappa = nx.node_connectivity(graph)
                profile = planarity_profile(graph)
                assert kappa >= 7 and "1" not in profile
                native = inspect(args.binary, {name: graph}, "sat", args.timeout)[name]
                assert native[:2] == (kappa, profile)
                status, model = z3_minor(graph, args.timeout)
                if native[2] and status != "unknown":
                    assert native[2] == (10 if status == "sat" else 20), name
                if status == "sat" or native[2] == 10:
                    print(group, name, "minor", model, flush=True)
                elif status == "unsat" and native[2] == 20:
                    chi, colouring = chromatic_number(graph)
                    print(json.dumps({
                        "group": group, "id": name, "graph6": encoded, "kappa": kappa,
                        "delta": int(delta), "chi": chi, "colouring": colouring,
                        "adjacency": [sorted(graph[v]) for v in graph],
                        "nonplanar_pairs": len(profile), "minor": "independent-CaDiCaL-and-Z3-unsat"
                    }), flush=True)
                else:
                    print(group, name, "unresolved", native[2], status, encoded, flush=True)
    print(f"Checked {checked} seven-bag certificates and {len(seen)} residual graphs", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--timeout", type=int, default=60_000)
    parser.add_argument("--records", type=Path, nargs="+")
    parser.add_argument("--geng", help="check the patched generator’s graph6 writer")
    args = parser.parse_args()
    if args.records is None:
        if args.geng:
            test_pruned_export(args.geng)
        selftest(args.binary, args.timeout)
        return
    check_records(args)


if __name__ == "__main__":
    main()
