"""Check prescribed planarising sets and the sharp connectivity examples."""

from itertools import combinations, product

import networkx as nx


def planarising_sets(graph, size):
    vertices = set(graph)
    return {
        frozenset(deletion)
        for deletion in combinations(graph, size)
        if nx.check_planarity(graph.subgraph(vertices.difference(deletion)))[0]
    }


def capped_band():
    width = 6
    graph = nx.Graph()
    for i in range(width):
        j = (i + 1) % width
        graph.add_edges_from([
            (i, j), (i + width, j + width), (i, i + width), (j, i + width),
            (2 * width, i), (2 * width + 1, i + width),
        ])
    return graph


def hosts():
    for adjacent in (False, True):
        core = nx.icosahedral_graph()
        graph = core.copy()
        graph.add_edges_from(product(core, ("a", "b")))
        if adjacent:
            graph.add_edge("a", "b")
        yield graph
    core = capped_band()
    graph = core.copy()
    graph.add_edges_from(product(range(12), ("a", "b")))
    graph.add_edges_from([("a", 12), ("b", 13)])
    yield graph


def main():
    counts = []
    for graph in hosts():
        assert nx.node_connectivity(graph) == 7
        pair = frozenset(["a", "b"])
        triples = planarising_sets(graph, 3)
        assert triples == {pair | {z} for z in set(graph) - pair}
        counts.append(len(triples))

    graph = nx.complete_multipartite_graph(2, 2, 2, 1)
    assert nx.node_connectivity(graph) == 5
    assert frozenset([6]) in planarising_sets(graph, 1)
    assert frozenset([0, 1]) in planarising_sets(graph, 2)
    graph = nx.complete_multipartite_graph(2, 2, 2, 2)
    assert nx.node_connectivity(graph) == 6
    assert frozenset([0, 1]) in planarising_sets(graph, 2)
    assert frozenset([2, 3, 4]) in planarising_sets(graph, 3)
    print(f"PASS: planarising triple counts {counts}; both connectivity examples verified")


if __name__ == "__main__":
    main()
