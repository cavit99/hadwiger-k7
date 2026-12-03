"""Probe a planar deletion obtained by removing a vertex of a triangulation.

Default invocation from the repository root:
    uv run --frozen python3 archive/hc7_world_ab_all_order_probes/world_a_probe/probe.py

Use --certificates FILE to write one JSON record per host. The graph6 words
use labels 0,...,n-1. A minor certificate lists seven disjoint vertex sets.
"""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from random import Random
from runpy import run_path

import networkx as nx


CENSUS = Path(__file__).resolve().parents[3] / "active" / "experiments" / "hc7_jorgensen7_census"
check_model = run_path(str(CENSUS / "verify.py"))["check_model"]


def capped_tube(width, rings):
    """Triangulated sphere with two poles and equal-length latitude cycles."""
    n = width * rings
    graph = nx.empty_graph(n + 2)
    for i in range(n):
        ring, j = divmod(i, width)
        successor = width * ring + (j + 1) % width
        graph.add_edge(i, successor)
        if ring < rings - 1:
            graph.add_edge(i, i + width)
            graph.add_edge(i, successor + width)
        if ring == 0:
            graph.add_edge(i, n)
        if ring == rings - 1:
            graph.add_edge(i, n + 1)
    return graph


def triangulations(count, rng):
    """Sample distinct labelled triangulations by five-connectivity-preserving flips."""
    seen = set()
    while len(seen) < count:
        width, rings = rng.randint(5, 8), rng.randint(3, 5)
        graph = capped_tube(width, rings)
        for _ in range(4 * len(graph)):
            u, v = rng.choice(sorted(graph.edges()))
            if min(graph.degree(u), graph.degree(v)) <= 5:
                continue
            opposites = sorted(set(graph[u]) & set(graph[v]))
            if len(opposites) != 2 or graph.has_edge(*opposites):
                continue
            graph.remove_edge(u, v)
            graph.add_edge(*opposites)
            if nx.node_connectivity(graph) < 5:
                graph.remove_edge(*opposites)
                graph.add_edge(u, v)
                continue
            key = nx.to_graph6_bytes(graph, header=False).strip()
            if key in seen:
                continue
            seen.add(key)
            yield graph.copy()
            if len(seen) == count:
                return


def attachments(planar, rng):
    """Four apex edge counts, one perturbed attachment per count, and one control."""
    c = rng.choice(sorted(planar))
    a, b = len(planar), len(planar) + 1
    for edge_count in (None, 0, 1, 2, 3):
        host = planar.copy()
        host.add_nodes_from((a, b))
        triangle = [(a, b), (a, c), (b, c)]
        if edge_count is None:
            host.add_edges_from(triangle)
        else:
            host.add_edges_from(rng.sample(triangle, edge_count))
        for v in sorted(set(planar) - {c}):
            # Before perturbation, use the sparsest assignment sustaining
            # degree seven at each old vertex other than the designated c.
            need = max(0, 7 - planar.degree(v))
            host.add_edges_from((v, x) for x in rng.sample([a, b], need))
        if edge_count is not None:
            # A single extra neighbour off the face can suffice to destroy
            # the planar pair. Add more only if c would have degree below 7.
            far = sorted(set(planar) - {c} - set(planar[c]))
            extra = max(1, 7 - host.degree(c))
            host.add_edges_from((c, v) for v in rng.sample(far, extra))
        for x in (a, b):
            far = sorted(set(planar) - {c} - set(host[x]))
            host.add_edges_from((x, v) for v in rng.sample(far, max(0, 7 - host.degree(x))))
        assert min(dict(host.degree).values()) >= 7
        yield ("control" if edge_count is None else str(edge_count)), host, (a, b, c)


def remove_edges(planar, maximum, rng):
    """Keep the parent five-connected while introducing nontriangular faces."""
    if maximum == 0:
        return
    candidates = sorted(planar.edges())
    rng.shuffle(candidates)
    removed = 0
    for u, v in candidates:
        if min(planar.degree(u), planar.degree(v)) <= 5:
            continue
        planar.remove_edge(u, v)
        if nx.node_connectivity(planar) < 5:
            planar.add_edge(u, v)
            continue
        removed += 1
        if removed == maximum:
            break


def search_model(graph, trials, rng):
    """Random greedy contraction. Failure has no mathematical interpretation."""
    size = len(graph)
    for _ in range(trials):
        neighbours = [sum(1 << w for w in graph[v]) for v in range(size)]
        bags = [1 << v for v in graph]
        alive = list(graph)
        while len(alive) >= 7:
            minimum = min(neighbours[v].bit_count() for v in alive)
            if minimum == len(alive) - 1:
                return [bags[v] for v in alive[:7]]
            if len(alive) == 7:
                break
            weak = [v for v in alive if neighbours[v].bit_count() <= minimum + rng.randrange(2)]
            u = rng.choice(weak)
            choices = [v for v in alive if neighbours[u] >> v & 1]
            if not choices:
                break
            # Each common neighbour costs one simple edge on contraction.
            overlap = min((neighbours[u] & neighbours[v]).bit_count() for v in choices)
            choices = [v for v in choices
                       if (neighbours[u] & neighbours[v]).bit_count() <= overlap + rng.randrange(2)]
            v = rng.choice(choices)
            merged = neighbours[u] | neighbours[v]
            neighbours[u] = merged & ~((1 << u) | (1 << v))
            bags[u] |= bags[v]
            alive.remove(v)
            for w in alive:
                if neighbours[w] >> v & 1:
                    neighbours[w] = (neighbours[w] & ~(1 << v)) | (1 << u)
    return None


def planar_pairs(graph):
    """Screen every pair by Euler's bound, then test the surviving graphs."""
    bound = 3 * (len(graph) - 2) - 6
    edges = graph.number_of_edges()
    for u, v in combinations(graph, 2):
        remaining = edges - graph.degree(u) - graph.degree(v) + graph.has_edge(u, v)
        if remaining <= bound and nx.check_planarity(graph.subgraph(set(graph) - {u, v}))[0]:
            yield (u, v)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, default=256)
    parser.add_argument("--remove-edges", type=int, default=0,
                        help="delete up to this many parent edges while keeping five-connectivity")
    parser.add_argument("--seed", type=int, default=771203)
    parser.add_argument("--certificates", type=Path)
    args = parser.parse_args()
    if args.bases < 1 or args.remove_edges < 0:
        parser.error("--bases must be positive and --remove-edges must be nonnegative")
    rng = Random(args.seed)
    model_rng = Random(args.seed + 1)
    # Positive and negative controls for the contraction code and certificate checker.
    complete = nx.complete_graph(7)
    check_model(complete, search_model(complete, 1, model_rng))
    complete.remove_edge(0, 1)
    assert search_model(complete, 10, model_rng) is None

    counts = Counter()
    root_counts = Counter()
    bases = set()
    orders = set()
    deficits = Counter()
    out = args.certificates.open("w") if args.certificates else None
    try:
        for planar in triangulations(args.bases, rng):
            remove_edges(planar, args.remove_edges, rng)
            deficits[3 * len(planar) - 6 - planar.number_of_edges()] += 1
            for group, graph, apex in attachments(planar, rng):
                a, b, c = apex
                core = graph.subgraph(set(graph) - set(apex))
                if group == "control":
                    assert nx.check_planarity(core)[0] and nx.node_connectivity(core) >= 4
                    bases.add(nx.to_graph6_bytes(core, header=False).strip())
                    orders.add(len(core))
                pairs = list(planar_pairs(graph))
                roots = set(core) & set(graph[a]) & set(graph[b]) & set(graph[c])
                if group == "3":
                    with_star = core.copy()
                    with_star.add_node(a)
                    with_star.add_edges_from((a, v) for v in roots)
                    cofacial = nx.check_planarity(with_star)[0]
                    root_counts[("at_least_four" if len(roots) >= 4 else "fewer_than_four",
                                 "cofacial" if cofacial else "noncofacial")] += 1
                if group == "control":
                    assert pairs == [(a, b)]
                record = {"group": group, "graph6": nx.to_graph6_bytes(graph, header=False).decode().strip(),
                          "apex": apex}
                if nx.node_connectivity(graph) < 7:
                    status = "low_connectivity"
                elif pairs:
                    status = "planar_pair"
                    record["pair"] = pairs[0]
                else:
                    bags = search_model(graph, 256, model_rng)
                    if bags:
                        check_model(graph, bags)
                        record["bags"] = [[v for v in graph if mask >> v & 1] for mask in bags]
                        status = "verified_K7"
                    else:
                        status = "unresolved"
                record["status"] = status
                counts[group, status] += 1
                if out:
                    out.write(json.dumps(record) + "\n")
    finally:
        if out:
            out.close()
    print(f"{args.bases} parent triangulations; {len(bases)} distinct labelled planar cores, "
          f"orders {min(orders)} through {max(orders)}")
    print("parent edge deletions and counts", sorted(deficits.items()))
    for (group, status), n in sorted(counts.items()):
        print(group, status, n)
    for classes, n in sorted(root_counts.items()):
        print("triangle triple-common set", *classes, n)


if __name__ == "__main__":
    main()
