"""Verify the sparse edge with every recolouring of one fixed quotient class locked."""

from itertools import combinations

import networkx as nx


X, Y = 3, 20
APICES = (34, 35)
CLASS = {6, 10, 14, 21, 32}
QUOTIENT = (
    3, 2, 4, 5, 4, 2, 5, 3, 2, 3, 5, 3, 2, 4, 5, 2, 2, 4,
    3, 2, 5, 5, 0, 2, 0, 1, 3, 1, 3, 4, 3, 4, 5, 4, 0, 1,
)
WHOLE = (
    2, 3, 2, 3, 4, 3, 4, 5, 4, 2, 4, 2, 3, 2, 3, 2, 3, 4,
    5, 4, 5, 2, 0, 4, 0, 1, 4, 1, 3, 5, 3, 5, 3, 4, 0, 1,
)


def annulus(graph, outer, inner):
    assert len(outer) == len(inner)
    for i, vertex in enumerate(outer):
        graph.add_edge(vertex, inner[i])
        graph.add_edge(vertex, inner[(i + 1) % len(inner)])


def graph():
    plane = nx.Graph()
    rings = [list(range(start, start + 5)) for start in range(0, 20, 5)]
    for ring in rings:
        nx.add_cycle(plane, ring)
    for outer, inner in zip(rings, rings[1:]):
        annulus(plane, outer, inner)
    for cap, ring in ((20, rings[0]), (21, rings[-1])):
        plane.add_edges_from((cap, v) for v in ring)
    plane.remove_edge(10, 14)
    plane.add_edge(9, 15)

    boundary = [10, 9, 14, 19, 21, 16]
    assert set(plane[15]) == set(boundary)
    plane.remove_node(15)
    for start in (22, 28):
        inner = list(range(start, start + 6))
        nx.add_cycle(plane, inner)
        # The new ring here is offset in the reverse direction.
        for i, v in enumerate(boundary):
            plane.add_edge(v, inner[i])
            plane.add_edge(v, inner[i - 1])
        boundary = inner
    plane.add_edges_from((15, v) for v in boundary)

    host = plane.copy()
    host.add_edge(*APICES)
    for apex, missed in ((34, {22, 23, 24}), (35, {25, 26, 27})):
        host.add_edges_from((apex, v) for v in plane if v not in missed)
    return host


def three_colourings(graph):
    assigned = {}

    def extend():
        if len(assigned) == len(graph):
            yield assigned.copy()
            return
        def forbidden(v):
            return {assigned[n] for n in graph[v] if n in assigned}
        vertex = max((v for v in graph if v not in assigned),
                     key=lambda v: (len(forbidden(v)), graph.degree[v], v))
        for colour in sorted({2, 3, 4} - forbidden(vertex)):
            assigned[vertex] = colour
            yield from extend()
            del assigned[vertex]

    yield from extend()


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable certificate checks.')
    host = graph()
    plane = set(host) - set(APICES)
    assert len(host) == 36 and nx.check_planarity(host.subgraph(plane))[0]
    planar = host.subgraph(plane)
    assert len(nx.max_weight_matching(planar, maxcardinality=True)) == 17
    assert max(dict(planar.degree).values()) == 8
    assert {v for v, degree in planar.degree if degree > 7} == {9}
    assert nx.node_connectivity(host) == 7
    assert nx.node_connectivity(nx.complement(host)) == 3
    assert host.degree[X] == host.degree[Y] == 7
    assert set(host[X]) & set(host[Y]) == {2, 4, *APICES}
    j = set(host) - {X, Y}
    h = j - CLASS
    assert nx.is_connected(nx.complement(host.subgraph(h)))
    assert all(WHOLE[u] != WHOLE[v] for u, v in host.edges)
    cut = host.copy()
    cut.remove_edge(X, Y)
    assert all(QUOTIENT[u] != QUOTIENT[v] for u, v in cut.edges)
    assert {v for v in host if QUOTIENT[v] == 5} == CLASS | {X, Y}
    wheel = [11, 12, 18, 21, 16]
    assert set(wheel + [17]) <= j
    assert all(host.has_edge(v, wheel[i - 1]) for i, v in enumerate(wheel))
    for v in wheel + [17]:
        assert all(host.has_edge(a, v) for a in APICES)
    assert all(host.has_edge(17, v) for v in wheel)

    # Each five-colouring of H restricts, after permuting colour names,
    # to exactly three available colours on this old planar subgraph.
    old = set(range(22)) - {15}
    assert all(old <= set(host[a]) for a in APICES)
    old_h = host.subgraph(old & h)
    assert len(list(three_colourings(nx.complete_graph(3)))) == 6
    assert not list(three_colourings(nx.complete_graph(4)))
    count = 0
    for colours in three_colourings(old_h):
        count += 1
        colours.update((v, 5) for v in old - h)
        for i in (2, 3, 4):
            allowed = [v for v in old if colours[v] in (i, 5)]
            assert nx.has_path(cut.subgraph(allowed), X, Y)
    assert count > 0
    # The two other paths run through the individual apices.
    assert set(APICES) <= set(cut[X]) & set(cut[Y])

    rest = plane - {0, 1, 2, 20}
    bags = [{0}, {2}, {1}, {20}, rest, {34}, {35}]
    assert set.union(*bags) == set(host)
    assert sum(map(len, bags)) == len(host)
    assert all(nx.is_connected(host.subgraph(b)) for b in bags)
    for i, j in combinations(range(7), 2):
        contact = any(host.has_edge(u, v) for u in bags[i] for v in bags[j])
        assert contact == ((i, j) != (0, 1))
    print('order 36; connectivity 7; complement connectivity 3; codegree 4')
    print(f'{count} labelled three-colourings; all five paths for every five-colouring of H')
    print('chi(G)=chi(J)=6; connected complement of H; spanning singleton shores 0 and 2')


if __name__ == '__main__':
    main()
