"""Finite checks of the displayed cap-cross models and the two-rail handoff."""

from itertools import combinations

import networkx as nx


def is_model(graph, bags):
    if any(not bag or not nx.is_connected(graph.subgraph(bag)) for bag in bags):
        return False
    for first, second in combinations(bags, 2):
        if first & second or not any(set(graph[u]) & second for u in first):
            return False
    return True


def cap_model(rows, chords):
    """Replace every cell by a four-vertex interval, preserving its row order."""
    height, width = len(rows), len(rows[0])
    graph = nx.grid_2d_graph(height, 4 * width)
    for (r, c), (s, d) in chords:
        graph.add_edge((r, 0 if c == 0 else 4 * width - 1),
                       (s, 0 if d == 0 else 4 * width - 1))
    bags = [set() for _ in range(7)]
    for r, row in enumerate(rows):
        for c, owner in enumerate(row):
            cells = {(r, 4 * c + offset) for offset in range(4)}
            if owner.isdigit():
                bags[int(owner) - 1].update(cells)
            if r == height - 1:
                # Both the used blocks and the reserve have distinct common neighbours.
                for cell in cells:
                    for apex in "abc":
                        graph.add_edge(cell, apex)
            if owner == "R":
                bags[4].add((r, 4 * c))
                bags[5].add((r, 4 * c + 2))
    for bag, apex in zip(bags[4:], "abc"):
        bag.add(apex)
    return graph, bags


def check_caps():
    examples = [
        ([".33333", ".3.444", ".34433", "R31234"],
         [((0, 5), (2, 5)), ((1, 5), (3, 5))]),
        (["..1111", "4.1224", "4R1233"],
         [((1, 0), (1, 5)), ((0, 5), (2, 5))]),
        (["411122", "33R124"],
         [((0, 0), (1, 5)), ((1, 0), (0, 5))]),
    ]
    for rows, chords in examples:
        graph, bags = cap_model(rows, chords)
        assert is_model(graph, bags)
        graph.remove_edges_from(list(graph.edges("c")))
        assert not is_model(graph, bags)


def check_handoffs():
    for circumference in range(3, 13):
        graph = nx.cartesian_product(nx.cycle_graph(circumference), nx.path_graph(5))
        # Column 1 lies just before the X-cut, column 2 just before the Y-cut.
        left_x = {(0, 0), (0, 1)} | {(j, 1) for j in range(2, circumference)}
        left_x.update({(2, 2), (2, 3)})
        left_y = {(1, i) for i in range(3)}
        right_x = {(0, i) for i in (2, 3, 4)}
        right_y = {(1, i) for i in (3, 4)}
        bags = [left_x, left_y, right_x, right_y]
        assert is_model(graph, bags)
        graph.remove_edge((2, 3), (1, 3))
        assert not is_model(graph, bags)


def check_pinwheel():
    # Norin--Thomas, section 10, Figure 8. The two rails exchange ends.
    top = "733334444455"
    bottom = "555666667777"
    bags = [set() for _ in range(7)]
    graph = nx.Graph()
    for row, owners in enumerate((top, bottom)):
        for col, owner in enumerate(owners):
            bags[int(owner) - 1].add((row, col))
            if col:
                graph.add_edge((row, col - 1), (row, col))
        graph.add_edge((row, 11), (1 - row, 0))
    for col in range(12):
        if col % 2 == 0:
            graph.add_edge((0, col), (1, col))
        else:
            centre = (2, col)
            bags[(col // 2) % 2].add(centre)
            graph.add_edges_from((centre, v) for v in ((0, col), (1, col), "a", "b"))
    bags[0].add("a")
    bags[1].add("b")
    assert is_model(graph, bags)
    for row in (0, 1):
        graph.remove_edge((row, 11), (1 - row, 0))
        graph.add_edge((row, 11), (row, 0))
    assert not is_model(graph, bags)
    graph.remove_nodes_from(("a", "b"))
    assert nx.check_planarity(graph)[0]


def check_end_caps():
    # In the middle only a has contacts. The other planarising vertex sees the ends.
    circumference, length = 6, 18
    core = nx.cartesian_product(nx.cycle_graph(circumference), nx.path_graph(length))
    for i in range(circumference):
        for j in range(length - 1):
            core.add_edge((i, j), ((i + 1) % circumference, j + 1))
        core.add_edge("left", (i, 0))
        core.add_edge("right", (i, length - 1))
    assert nx.check_planarity(core)[0]
    host = core.copy()
    host.add_edges_from(("b", (i, j)) for i in range(circumference)
                        for j in (0, length - 1))
    host.add_edges_from([("b", "left"), ("b", "right")])
    assert not nx.check_planarity(host)[0]
    host.add_edges_from(("a", v) for v in list(host))
    assert nx.node_connectivity(host) == 7
    host.remove_nodes_from(("a", "b"))
    assert nx.utils.graphs_equal(host, core)


if __name__ == "__main__":
    check_caps()
    check_handoffs()
    check_pinwheel()
    check_end_caps()
    print("PASS: three cap models, ten handoffs, twisted and ordinary pinwheels, and a seven-connected two-cap host")
