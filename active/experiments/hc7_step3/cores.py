"""Deterministic six-chromatic cores and labelled spanning K5 models for Step 3."""

import argparse
import itertools
import json
import random
from pathlib import Path

import networkx as nx


def join_clique(graph, order):
    result = graph.copy()
    first = len(result)
    result.add_edges_from((v, w) for w in range(first, first + order) for v in range(w))
    return result


def cycle_power(order, power):
    graph = nx.Graph()
    graph.add_nodes_from(range(order))
    graph.add_edges_from((v, (v + i) % order) for v in range(order) for i in range(1, power + 1))
    return graph


def add_twin(graph, vertex):
    graph = graph.copy()
    new = len(graph)
    graph.add_edges_from((new, v) for v in list(graph[vertex]))
    return graph


def labelled_line_graph(graph):
    line = nx.line_graph(graph)
    edges = sorted(tuple(sorted(e)) for e in graph.edges)
    return nx.relabel_nodes(line, {e: edges.index(tuple(sorted(e))) for e in line})


def klein_base():
    # Graph 3 in the Kawarabayashi–Král’–Kynčl–Lidický accompanying graph data.
    higher = [(2, 3, 4, 7, 9), (2, 3, 4, 5, 6, 8), (3, 4, 5, 6, 9),
              (4, 5), (5, 6, 7, 8, 9), (6, 8), (7, 8, 9), (8, 9)]
    return nx.Graph((u, v) for u, neighbours in enumerate(higher) for v in neighbours)


def icosahedron_with_matched_clique():
    """A seven-connected example whose two-root deletion is K2 joined to a planar graph."""
    ico = nx.icosahedral_graph()
    g = nx.disjoint_union(nx.complete_graph(5), ico)
    a, b = 4, 5
    neighbours = sorted(g[b])
    g.add_edges_from(zip([0, 1, 2, 3, a], neighbours[:3] + [b, neighbours[3]]))
    g = join_clique(g, 2)
    labels = {v: i for i, v in enumerate(sorted(set(g) - {a, b}))}
    j = nx.relabel_nodes(g.subgraph(labels), labels, copy=True)
    bags = [{0, 3, neighbours[0]}, {1, neighbours[1]}, {2, neighbours[2]}, {17}, {18}]
    paths = nx.multi_source_dijkstra_path(g.subgraph(range(6, 17)), neighbours[:3])
    for path in paths.values():
        bags[neighbours.index(path[0])].add(path[-1])
    rows = [sorted(labels[v] for v in bag) for bag in bags]
    example = [sorted(labels[v] for v in g[r]) for r in (a, b)]
    assert nx.check_planarity(j.subgraph(range(15)))[0]
    return j, rows, example


def antiprism_with_two_face_vertices():
    """K2 joined to the 11-antiprism with one vertex in each 11-gon face."""
    planar = cycle_power(22, 2)
    for parity in (0, 1):
        planar.add_edges_from((22 + parity, v + parity) for v in (0, 6, 12, 18))
    assert nx.check_planarity(planar)[0]
    graph = join_clique(planar, 2)
    rows = [list(range(8)) + [22], list(range(8, 15)) + [23],
            list(range(15, 22)), [24], [25]]
    return graph, rows


def spanning_rows(graph):
    """Contract adjacent bags, preferring contractions that keep the quotient dense."""
    rng = random.Random(7107)
    order = len(graph)
    neighbours = [sum(1 << v for v in graph[u]) for u in range(order)]

    def adjacent(left, right):
        return any(neighbours[u] & right for u in range(order) if left >> u & 1)

    for attempt in range(80):
        bags = [1 << i for i in range(order)]
        while len(bags) > 5:
            pairs = [(i, j) for i, j in itertools.combinations(range(len(bags)), 2)
                     if adjacent(bags[i], bags[j])]
            if not pairs:
                break
            def score(pair):
                i, j = pair
                common = sum(adjacent(bags[i], z) and adjacent(bags[j], z)
                             for z in bags if z != bags[i] and z != bags[j])
                return common + rng.random() * (1 + attempt % 3)
            i, j = min(pairs, key=score)
            bags[i] |= bags.pop(j)
        if len(bags) == 5 and all(adjacent(a, b) for a, b in itertools.combinations(bags, 2)):
            return [[v for v in range(order) if bag >> v & 1] for bag in bags]
    raise ValueError("no spanning partition found")


def seeds():
    torus = cycle_power(11, 3)
    yield "torus-c11-cubed", torus
    yield "antiprism-10-plus-two", join_clique(cycle_power(10, 2), 2)
    yield "klein-3-twin", add_twin(klein_base(), 3)
    odd_wheel = join_clique(cycle_power(9, 1), 3)
    yield "odd-cycle-9-plus-three", odd_wheel
    yield "mycielski-k5", nx.mycielskian(nx.complete_graph(5))
    missing = [(0, 1), (1, 2), (3, 4), (5, 6), (2, 3)]
    graph = nx.complete_graph(7)
    graph.remove_edges_from(missing)
    yield "line-overfull-seven", labelled_line_graph(graph)
    yield "klein-3-two-twins", add_twin(add_twin(klein_base(), 3), 1)
    yield "torus-c11-cubed-twin", add_twin(torus, 0)
    yield "antiprism-14-plus-two", join_clique(cycle_power(14, 2), 2)
    yield "double-mycielski-k4", nx.mycielskian(nx.mycielskian(nx.complete_graph(4)))
    graph = cycle_power(9, 2)
    graph.add_edges_from([(0, 3), (1, 5), (2, 6)])
    yield "line-overfull-nine", labelled_line_graph(graph)


def doubled_torus_core(reroute_apex=False):
    """Glue two copies of the apex over C11 cubed along a common seven-set."""
    base = join_clique(cycle_power(11, 3), 1)
    a, b = 4, 10
    shared = {0, 1, 2, 3, 11, a, b}
    unshared = sorted(set(base) - shared)
    second = {v: len(base) + i for i, v in enumerate(unshared)}
    full = nx.compose(base, nx.relabel_nodes(base, second))
    if reroute_apex:
        full.remove_edge(11, second[5])
        full.add_edge(0, second[5])
    labels = {v: i for i, v in enumerate(sorted(set(full) - {a, b}))}
    j = nx.relabel_nodes(full.subgraph(labels), labels, copy=True)
    bags = [[0, *unshared], [1], [2], [3, *second.values()], [11]]
    rows = [sorted(labels[v] for v in bag) for bag in bags]
    example = [sorted(labels[v] for v in full[t]) for t in (a, b)]
    planar = base.subgraph(set(base) - {a, b, 5, 11})
    assert nx.check_planarity(planar)[0]
    assert nx.is_connected(nx.complement(j)) == reroute_apex
    return j, rows, example


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = []
    for name, graph in seeds():
        assert set(graph) == set(range(len(graph))), name
        rows = spanning_rows(graph)
        assert all(nx.is_connected(graph.subgraph(row)) for row in rows)
        assert nx.node_connectivity(graph) >= 5, name
        data.append(dict(name=name, n=len(graph),
                         edges=sorted([min(u, v), max(u, v)] for u, v in graph.edges),
                         rows=rows))
    graph, rows, example = icosahedron_with_matched_clique()
    data.append(dict(name="icosahedron-matched-clique", n=len(graph),
                     edges=sorted([min(u, v), max(u, v)] for u, v in graph.edges),
                     rows=rows, example=example))
    graph, rows = antiprism_with_two_face_vertices()
    data.append(dict(name="antiprism-22-two-face-vertices-plus-two", n=len(graph),
                     edges=sorted([min(u, v), max(u, v)] for u, v in graph.edges),
                     rows=rows))
    for name, reroute in [("double-torus-apex", False), ("double-torus-rerouted", True)]:
        graph, rows, example = doubled_torus_core(reroute)
        data.append(dict(name=name, n=len(graph),
                         edges=sorted([min(u, v), max(u, v)] for u, v in graph.edges),
                         rows=rows, example=example))
    args.output.write_text(json.dumps(data, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
