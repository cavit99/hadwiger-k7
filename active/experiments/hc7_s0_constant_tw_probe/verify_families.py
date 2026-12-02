"""Check finite members of the two spherical families in the working manuscript."""

import networkx as nx


def triangulate_annulus(graph, inner, outer):
    assert len(inner) == len(outer)
    nx.add_cycle(graph, outer)
    for i, vertex in enumerate(inner):
        graph.add_edge(vertex, outer[i])
        graph.add_edge(vertex, outer[(i + 1) % len(outer)])


def check_host(graph, colours):
    assert set(colours) == set(graph)
    assert set(colours.values()) <= set(range(6))
    assert all(colours[u] != colours[v] for u, v in graph.edges)
    assert nx.node_connectivity(graph) == 7
    planar_remainder = graph.subgraph(set(graph) - {"a", "b"})
    assert nx.check_planarity(planar_remainder)[0]


def cylinder(m):
    graph = nx.Graph()
    rows = [[(j, i) for i in range(m)] for j in range(m)]
    nx.add_cycle(graph, rows[0])
    for inner, outer in zip(rows, rows[1:]):
        triangulate_annulus(graph, inner, outer)
    for cap, rim in (("u", rows[0]), ("v", rows[-1])):
        graph.add_edges_from((cap, x) for x in rim)
    core = tuple(graph)
    for apex in ("a", "b"):
        graph.add_edges_from((apex, x) for x in core)
    graph.add_edge("a", "b")
    colours = {(j, i): (i + j) % 3 for row in rows for j, i in row}
    colours.update(u=3, v=3, a=4, b=5)
    check_host(graph, colours)
    paths = list(zip(*rows))
    assert all(nx.is_path(graph, path) for path in paths)
    assert len({x for path in paths for x in path}) == m * m
    for path in paths:
        assert all(graph.has_edge(x, path[0]) for x in ("a", "u"))
        assert all(graph.has_edge(x, path[-1]) for x in ("b", "v"))


def colour_even_cycle(rim, lists, colours):
    assert len(rim) % 2 == 0
    # Two colours at each vertex suffice. If lists change, start at a change
    # with a colour absent from the final list, so the last edge is proper.
    options = [set(sorted(available)[:2]) for available in lists]
    assert all(len(pair) == 2 for pair in options)
    start = next((i for i, pair in enumerate(options) if pair != options[i - 1]), None)
    if start is None:
        first, second = sorted(options[0])
        for i, v in enumerate(rim):
            colours[v] = (first, second)[i % 2]
        return
    colours[rim[start]] = min(options[start] - options[start - 1])
    for offset in range(1, len(rim)):
        i = (start + offset) % len(rim)
        colours[rim[i]] = min(options[i] - {colours[rim[i - 1]]})


def concentrated(h):
    graph = nx.Graph()
    palette = set(range(4))
    rim = [(1, i) for i in range(9)]
    nx.add_cycle(graph, rim)
    graph.add_edges_from(("o", x) for x in rim)
    colours = {x: i % 3 for i, x in enumerate(rim)}
    colours["o"] = 3
    for j in range(2, h + 1):
        outer = [(j, i) for i in range(6 * len(rim))]
        nx.add_cycle(graph, outer)
        for i, v in enumerate(rim):
            shared = outer[6 * i]
            graph.add_edges_from(((shared, rim[i - 1]), (shared, v)))
            colours[shared] = min(palette - {colours[rim[i - 1]], colours[v]})
        for i, v in enumerate(rim):
            for k in range(1, 6):
                index = 6 * i + k
                private = outer[index]
                graph.add_edge(v, private)
                forbidden = {colours[v], colours[outer[index - 1]]}
                if k == 5:
                    forbidden.add(colours[outer[(index + 1) % len(outer)]])
                colours[private] = min(palette - forbidden)
        rim = outer
    collar = [(h + 1, i) for i in range(len(rim))]
    triangulate_annulus(graph, rim, collar)
    lists = [palette - {colours[v], colours[rim[i - 1]]} for i, v in enumerate(rim)]
    colour_even_cycle(collar, lists, colours)
    graph.add_edges_from(("z", x) for x in collar)
    for apex in ("a", "b"):
        graph.add_edges_from((apex, x) for x in rim + collar)
    graph.add_edge("a", "b")
    colours.update(z=4, a=4, b=5)
    check_host(graph, colours)
    remainder = graph.subgraph(set(graph) - {"a", "b"})
    ball = nx.single_source_shortest_path_length(remainder, "z", cutoff=2)
    for apex in ("a", "b"):
        assert set(graph[apex]) & set(remainder) <= ball.keys()


def main():
    for m in (6, 9):
        cylinder(m)
    for h in (2, 3):
        concentrated(h)
    print("PASS: cylinders m=6,9 and concentrated disks h=2,3")


if __name__ == "__main__":
    main()
