"""A finite observation about four boundary vertices of a polyhedral disk.

The disks are the rectangular face of a triangular prism, wheels with rim
lengths four through eight, and a capped two-ring band of each such length
with every subset of the chosen slant edges deleted.  A candidate is a strict
interior vertex sharing an interior face with each of the four roots.  The
four faces used as witnesses of cofaciality may differ.  Across these disks
at most two candidates occur, and a pair always spans an interior bridge.
"""

from itertools import combinations

import networkx as nx


def faces(graph):
    planar, embedding = nx.check_planarity(graph)
    assert planar
    seen = set()
    return [
        set(embedding.traverse_face(u, v, seen))
        for u in embedding
        for v in embedding[u]
        if (u, v) not in seen
    ]


def check_disk(graph, rim):
    assert nx.node_connectivity(graph) >= 3
    facial_sets = faces(graph)
    facial_sets.remove(rim)
    interior = set(graph) - rim
    bridges = {frozenset(edge) for edge in nx.bridges(graph.subgraph(interior))}
    contacts = {
        p: set().union(*(face & rim for face in facial_sets if p in face))
        for p in interior
    }
    counts = [0, 0, 0]
    for four in combinations(sorted(rim), 4):
        candidates = {p for p in interior if contacts[p].issuperset(four)}
        assert len(candidates) <= 2
        if len(candidates) == 2:
            assert frozenset(candidates) in bridges
        counts[len(candidates)] += 1
    return counts


def band(length):
    rim = set(range(length))
    graph = nx.Graph()
    nx.add_cycle(graph, range(length))
    nx.add_cycle(graph, range(length, 2 * length))
    for i in range(length):
        graph.add_edges_from([
            (i, length + i),
            ((i + 1) % length, length + i),
            (length + i, 2 * length),
        ])
    return graph, rim


def main():
    # Equality in the bound, with the rectangular face of a triangular prism.
    prism = nx.cycle_graph(4)
    prism.add_edges_from([(4, 0), (4, 1), (4, 5), (5, 2), (5, 3)])
    assert check_disk(prism, set(range(4))) == [0, 0, 1]

    totals = [0, 0, 1]
    for length in range(4, 9):
        wheel = nx.wheel_graph(length + 1)
        counts = check_disk(wheel, set(wheel) - {0})
        assert counts[1] > 0 and not counts[0] and not counts[2]
        totals[1] += counts[1]
        base, rim = band(length)
        diagonals = [((i + 1) % length, length + i) for i in range(length)]
        for bits in range(1 << length):
            graph = base.copy()
            graph.remove_edges_from(edge for i, edge in enumerate(diagonals)
                                    if bits & (1 << i))
            counts = check_disk(graph, rim)
            totals = [a + b for a, b in zip(totals, counts)]
    print(f"PASS: quartets with zero, one or two cofacial candidates: {totals}")


if __name__ == "__main__":
    main()
