"""Verify the 34-vertex double-apex example. Run with uv run python3."""

from itertools import combinations, product

import networkx as nx


BASE_ROWS = {
    0: (1, 2, 5, 9, 11, 20), 1: (2, 11, 21), 2: (6, 7, 20),
    3: (4, 7, 8, 9, 10, 12, 20), 4: (8, 10, 14, 19),
    5: (9, 10, 11, 15, 18, 19), 6: (7, 12, 13, 17, 18), 7: (12, 20),
    8: (12, 13, 14), 9: (10, 20), 10: (19,), 11: (15, 21),
    12: (13,), 13: (14, 18), 14: (18, 19), 15: (17, 18, 21),
    17: (18, 21), 18: (19,), 19: (), 20: (), 21: (),
}
A, B = 18, 3
COLOURS = range(6)
PHI = (2, 0, 1, None, 0, 0, 3, 0, 3, 1, 2, 1, 2, 0, 2, 2, 2,
       0, None, 3, 3, 3, 1, 2, 1, 3, 2, 0, 3, 0, 1, 3, 4, 5)


def graphs():
    base = nx.Graph()
    for v, higher in BASE_ROWS.items():
        base.add_node(v)
        base.add_edges_from((v, w) for w in higher)
    plane = base.copy()
    boundary = [6, 17, 21, 1, 2]
    outer = list(range(22, 27))
    inner = list(range(27, 32))
    for i in range(5):
        plane.add_edges_from([(outer[i], outer[i-1]), (inner[i], inner[i-1]),
                              (boundary[i], outer[i]), (boundary[i], outer[i-1]),
                              (outer[i], inner[i]), (outer[i], inner[i-1]),
                              (inner[i], 16)])
    host = plane.copy()
    host.add_edges_from((32, v) for v in plane if v not in {22, 23})
    host.add_edges_from((33, v) for v in plane if v not in {24, 25})
    host.add_edge(32, 33)
    return base, plane, host


def colourings(graph, k):
    """Enumerate unlabelled colour partitions in restricted-growth order."""
    order = []
    while len(order) < len(graph):
        earlier = set(order)
        order.append(max(set(graph) - earlier,
                         key=lambda v: (len(earlier.intersection(graph[v])),
                                        graph.degree[v], -v)))
    assignment = {}

    def extend(i, used):
        if i == len(order):
            yield dict(assignment)
            return
        v = order[i]
        forbidden = {assignment[w] for w in graph[v] if w in assignment}
        for c in range(min(k, used + 1)):
            if c not in forbidden:
                assignment[v] = c
                yield from extend(i + 1, max(used, c + 1))
                del assignment[v]

    yield from extend(0, 0)


def components(core, phi, c, d):
    return list(nx.connected_components(core.subgraph(v for v in phi if phi[v] in {c, d})))


def swapped(phi, c, d, vertices):
    return {v: c + d - x if v in vertices else x for v, x in phi.items()}


def check_locks(host, core, phi):
    na, nb = set(host[A]), set(host[B])
    f = 1
    for c, d in combinations(COLOURS, 2):
        parts = components(core, phi, c, d)
        if f in (c, d):
            other = c + d - f
            z = {9}
            ac = {v for v in na if phi[v] == other}
            bc = {v for v in nb if phi[v] == other}
            assert any(part & z and part & ac for part in parts)
            assert any(part & bc and part & (ac | z) for part in parts)
        else:
            assert any({phi[v] for v in part & nb} == {c, d} for part in parts)
        for choices in product((False, True), repeat=len(parts)):
            vertices = set().union(*(p for p, take in zip(parts, choices) if take))
            moved = swapped(phi, c, d, vertices)
            assert any(len({moved[v] for v in n}) == 6 for n in (na, nb))


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    base, plane, host = graphs()
    core = host.subgraph(set(host) - {A, B})
    phi = {v: x for v, x in enumerate(PHI) if x is not None}
    assert set(phi) == set(core) and all(phi[v] != phi[w] for v, w in core.edges)
    assert A not in host[B] and set(host) == set(range(34)) and len(host.edges) == 151
    assert nx.check_planarity(plane)[0]
    assert [nx.node_connectivity(g) for g in (plane, host, core)] == [5, 7, 6]
    bags = [{A}, {B}, {5, 9, 10}, {4, 8, 13}, {2, 6, 20}, {32}, {33}]
    for i, bag in enumerate(bags):
        assert nx.is_connected(host.subgraph(bag))
        for j, prev in enumerate(bags[:i]):
            assert not bag & prev
            assert any(host.has_edge(u, v) for u in bag for v in prev) == ((j, i) != (0, 1))

    planar_core = plane.subgraph(set(core) & set(plane))
    assert max(dict(planar_core.degree).values()) == 7
    assert len(nx.max_weight_matching(planar_core, maxcardinality=True)) == 15
    all_base = list(colourings(base, 4))
    assert len(all_base) == 284 and all(d[A] != d[B] for d in all_base)
    assert not any(colourings(base.subgraph(set(core) & set(base)), 3))
    marked = {v for v in phi if phi[v] == 1}
    common_nonneighbours = set(core) - set(host[A]) - set(host[B])
    assert len(common_nonneighbours) == 16 and len(marked & common_nonneighbours) == 5
    assert all(any(host.has_edge(v, w) for v, w in combinations(six, 2))
               for six in combinations(common_nonneighbours, 6))
    assert set(host[B]) & marked == {9}
    assert {phi[v] for v in host[A]} == set(COLOURS) - {1}
    assert {phi[v] for v in host[B]} == set(COLOURS)
    remainder_b = (set(core) - marked) | {B}
    assert not any(colourings(base.subgraph(remainder_b), 3))
    assert nx.is_connected(nx.complement(host.subgraph(remainder_b)))
    check_locks(host, core, phi)

    for c, d, part in [(2, 3, {0, 20}), (1, 3, {8})]:
        assert part in components(core, phi, c, d)
        phi = swapped(phi, c, d, part)
        assert 1 not in {phi[v] for v in host[A]}
    phi.update({A: 1, B: 3})
    assert all(phi[v] != phi[w] for v, w in host.edges)
    print("PASS: 34 vertices, 284 base partitions, minimum one marked neighbour, maximum class size six,")
    print("all five Type-A paths and both locks, ten other locks, two swaps to extension")


if __name__ == "__main__":
    main()
