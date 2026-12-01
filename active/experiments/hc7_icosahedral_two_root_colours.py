"""Check the two incompatible root palettes on the join of K2 and the icosahedron.

Run with uv run python3 active/experiments/hc7_icosahedral_two_root_colours.py.
"""

from itertools import combinations

import networkx as nx


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    plane = nx.Graph()
    for i in range(5):
        j = (i + 1) % 5
        plane.add_edges_from([(i, j), (5 + i, 5 + j), (5 + i, i),
                              (5 + i, j), (10, i), (11, 5 + i)])
    assert nx.check_planarity(plane)[0]
    core = plane.copy()
    for v in plane:
        core.add_edges_from([(12, v), (13, v)])
    core.add_edge(12, 13)
    host = core.copy()
    omissions = ({0, 2, 8}, {0, 2, 11})
    for root, missed in zip((14, 15), omissions):
        host.add_edges_from((root, v) for v in core if v not in missed)
    assert nx.node_connectivity(core) == nx.node_connectivity(host) == 7

    # Fix the names on a triangle. The fourth name is then determined too.
    assigned = {0: 0, 1: 1, 5: 2}
    assert all(plane.has_edge(u, v) for u, v in combinations(assigned, 2))
    remaining = sorted(set(plane) - set(assigned))

    def enumerate_partitions(i):
        if i == len(remaining):
            yield tuple({v for v in plane if assigned[v] == c} for c in range(4))
            return
        v = remaining[i]
        forbidden = {assigned[w] for w in plane[v] if w in assigned}
        for c in sorted(set(range(4)) - forbidden):
            assigned[v] = c
            yield from enumerate_partitions(i + 1)
            del assigned[v]

    signatures = []
    for planar_classes in enumerate_partitions(0):
        assert all(len(bag) == 3 for bag in planar_classes)
        classes = planar_classes + ({12}, {13})
        for s, t in combinations(classes, 2):
            assert nx.is_connected(core.subgraph(s | t))
        missing = [[c for c in classes if c.isdisjoint(host[root])] for root in (14, 15)]
        for i in range(2):
            if missing[i]:
                assert missing[i] == [omissions[i]]
                assert len(missing[i][0].intersection(host[15 - i])) == 1
        signatures.append(tuple(bool(palette) for palette in missing))
    assert len(signatures) == 10
    counts = [signatures.count(s) for s in [(True, False), (False, True), (True, True)]]
    assert counts == [2, 2, 0]

    bags = [{12}, {13}, {14}, {1}, {0, 5}, {6}, {2, 10}]
    assert all(nx.is_connected(host.subgraph(b)) for b in bags)
    for bag, other in combinations(bags, 2):
        assert bag.isdisjoint(other)
        assert any(host.has_edge(v, w) for v in bag for w in other)
    print("10 partitions, every bichromatic subgraph connected")
    print("2 extend only at a, 2 extend only at b, 0 extend at both")
    print("7-connected host, one marked neighbour, explicit K7 minor")


if __name__ == "__main__":
    main()
