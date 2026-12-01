"""Check the thirty-vertex split-neighbourhood barrier and its supplied colourings."""

from itertools import combinations, product

import networkx as nx


P = (0, 1, 2)
D = (3, 4, 5, 6)
U, X = 28, 29

# In row-major (p,d) order. Digits refer to vertices 0,...,27,29.
RESPONSES = (
    "50152340321235321213010151104",
    "50125343202532521053120100104",
    "50123542023525030130201311014",
    "50123453134534540451040311102",
    "05152343252023520130151210114",
    "05125342513030351030212101004",
    "05123542132313531350150121104",
    "05123454534313450310150510112",
    "01552343523230320130151250114",
    "01525343212023010150130121014",
    "01523542532323010301010131004",
    "01523454534034010310151531012",
)


def build_graph():
    graph = nx.Graph()
    graph.add_edges_from(combinations(P, 2))
    graph.add_edges_from(combinations(D, 2))
    outer, inner = tuple(range(7, 16)), tuple(range(16, 25))
    for cap, ring in ((P, outer), (D[:3], inner)):
        for i, v in enumerate(ring):
            graph.add_edge(v, ring[(i + 1) % 9])
        for i, v in enumerate(cap):
            graph.add_edges_from((v, ring[(3 * i + j) % 9]) for j in range(4))
    for i, v in enumerate(outer):
        graph.add_edge(v, inner[i])
        graph.add_edge(v, inner[(i + 1) % 9])
    for i in range(3):
        graph.add_edges_from((25 + i, v) for v in (D[i], D[(i + 1) % 3], 6))
    graph.add_edges_from((X, v) for v in range(28) if v not in (3, 6))
    graph.add_edges_from((U, v) for v in P + D)
    return graph


def main():
    graph = build_graph()
    assert set(graph) == set(range(30))
    assert set(graph[U]) == set(P + D)
    assert all(not graph.has_edge(p, d) for p, d in product(P, D))
    assert all(graph.degree(p) == 8 for p in P)
    assert nx.is_planar(graph.subgraph(set(graph) - {U, X}))
    assert nx.node_connectivity(graph) == 4
    assert nx.node_connectivity(graph.subgraph(set(graph) - set(P))) == 4
    assert nx.is_connected(graph.subgraph(set(graph) - {U, *P, *D}))
    full = "243312443413121212124234323100"
    assert len(full) == len(graph) and set(full) == set("01234")
    assert all(full[v] != full[w] for v, w in graph.edges)

    host = graph.subgraph(set(graph) - {U})
    demands = 0
    for (p, d), row in zip(product(P, D), RESPONSES, strict=True):
        colour = dict(zip(sorted(host), row, strict=True))
        assert set(colour.values()) == set("012345")
        assert all(colour[v] != colour[w] for v, w in host.edges)
        assert colour[p] == colour[d] == "5"
        left, right = set(P) - {p}, set(D) - {d}
        assert {colour[v] for v in left | right} == set("01234")
        for a, b in product(left, right):
            layer = host.subgraph(v for v in host if colour[v] in (colour[a], colour[b]))
            path = nx.shortest_path(layer, a, b)
            assert set(path[1:-1]).isdisjoint(P + D)
            demands += 1
    print(f"PASS: 30 vertices, 12 contraction colourings, {demands} Kempe paths")


if __name__ == "__main__":
    main()
