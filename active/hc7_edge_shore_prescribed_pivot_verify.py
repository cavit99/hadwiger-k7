"""Verify the two-apex prescribed-pivot example, using NetworkX and exact colouring."""

from itertools import combinations

import networkx as nx


X, Y, Z = 2, 3, 0
APICES = (32, 33)
QUOTIENT_COLOURS = (
    6, 1, 6, 6, 3, 4, 3, 5, 4, 3, 2, 3, 5, 4, 3, 5, 1,
    5, 5, 4, 3, 5, 4, 5, 4, 3, 5, 4, 3, 4, 3, 2, 1, 2,
)
LOCKED_COLOURS = (
    6, 1, 6, 6, 3, 5, 3, 5, 4, 5, 2, 3, 5, 4, 3, 5, 1,
    6, 4, 6, 3, 6, 3, 6, 4, 6, 5, 6, 3, 4, 3, 2, 1, 2,
)


def graph():
    plane = nx.Graph()
    rim = list(range(5))
    middle = list(range(5, 18))
    lower = list(range(18, 31))
    for ring in (rim, middle, lower):
        nx.add_cycle(plane, ring)
    gaps = (2, 3, 3, 3, 2)
    start = 0
    for vertex, gap in zip(rim, gaps):
        for offset in range(gap + 1):
            plane.add_edge(vertex, middle[(start + offset) % 13])
        start += gap
    for i, vertex in enumerate(lower):
        plane.add_edge(vertex, middle[i])
        plane.add_edge(vertex, middle[(i + 1) % 13])
        plane.add_edge(vertex, 31)

    host = plane.copy()
    host.add_edge(*APICES)
    for apex, omissions in zip(APICES, ({1, 3, 16}, {2, 10, 31})):
        host.add_edges_from((apex, vertex) for vertex in plane if vertex not in omissions)
    return host


def colourable(host, limit):
    """Try every extension up to permutation of the as-yet unused colours."""
    assigned = {}

    def extend(used):
        if len(assigned) == len(host):
            return True
        candidates = []
        for vertex in host:
            if vertex not in assigned:
                forbidden = {assigned[u] for u in host[vertex] if u in assigned}
                candidates.append((len(forbidden), host.degree[vertex], vertex, forbidden))
        _, _, vertex, forbidden = max(candidates)
        for colour in range(min(limit, used + 1)):
            if colour not in forbidden:
                assigned[vertex] = colour
                if extend(max(used, colour + 1)):
                    return True
                del assigned[vertex]
        return False

    return extend(0)


def model(host, first, second, rows):
    bags = [first, second, *rows]
    assert len(rows) == 5 and all(bags)
    assert set.union(*bags) == set(host)
    assert sum(map(len, bags)) == len(host)
    assert all(nx.is_connected(host.subgraph(bag)) for bag in bags)
    for i, j in combinations(range(7), 2):
        contact = any(host.has_edge(u, v) for u in bags[i] for v in bags[j])
        assert contact == ((i, j) != (0, 1))


def main():
    host = graph()
    assert len(host) == 34
    assert nx.node_connectivity(host) == 7
    assert nx.node_connectivity(nx.complement(host)) == 3
    assert host.degree[Z] == 7
    j = host.subgraph(set(host) - {X, Y})
    common = set(host[X]) & set(host[Y])
    assert common == {13} and nx.is_connected(j.subgraph(set(j) - common))

    rows = [
        {32},
        {0, 1, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31},
        {33}, {4, 14, 15, 16}, {13, 17, 26, 27, 28, 29},
    ]
    model(host, {X, Y}, {5}, rows)
    for i, row in enumerate(rows):
        assert bool(row & set(host[X])) == (i in (0, 1, 4))
        assert bool(row & set(host[Y])) == (i in (2, 3, 4))
    small = {18, 20, 19, 21, 31, *APICES}
    model(host, {18}, {20}, [{19}, {21, 31}, {32}, {33}, set(host) - small])

    plane = host.subgraph(set(host) - set(APICES))
    for edge in (None, (X, Z), (Y, Z)):
        test = plane.copy()
        if edge:
            assert not test.has_edge(*edge)
            test.add_edge(*edge)
        assert nx.check_planarity(test)[0]

    assert colourable(nx.complete_graph(5), 5)
    assert not colourable(nx.complete_graph(6), 5)
    assert colourable(host, 6) and not colourable(j, 5)
    colours = QUOTIENT_COLOURS
    assert {v for v in host if colours[v] == 6} == {X, Y, Z}
    cut = host.copy()
    cut.remove_edge(X, Y)
    assert all(colours[u] != colours[v] for u, v in cut.edges)
    h = set(host) - {X, Y, Z}
    assert not colourable(host.subgraph(h), 4)
    for root in (X, Y):
        assert not colourable(host.subgraph(h | {root}), 5)

    for colours, expected in ((QUOTIENT_COLOURS, [4]), (LOCKED_COLOURS, list(range(1, 6)))):
        assert all(colours[u] != colours[v] for u, v in cut.edges)
        assert colours[X] == colours[Y] == colours[Z] == 6
        locks = []
        for i in range(1, 6):
            kempe = cut.subgraph(v for v in host if colours[v] in (i, 6))
            if nx.has_path(kempe, X, Y):
                locks.append(i)
        assert locks == expected
    second_core = {v for v in host if LOCKED_COLOURS[v] != 6}
    assert not colourable(host.subgraph(second_core), 4)
    for root in (X, Y):
        assert colourable(host.subgraph(second_core | {root}), 5)
    print("order 34; connectivity 7; complement connectivity 3; degree(z) 7")
    print("spanning ranks (1,2) and (1,1); both prescribed edge additions two-apex")
    print("chi(G)=chi(J)=6; S6={z}; chi(H)=5; both neighbourhoods universally colourful")
    print("joining colours i in the two displayed (i,6) tests: [4] and [1, 2, 3, 4, 5]")


if __name__ == "__main__":
    main()
