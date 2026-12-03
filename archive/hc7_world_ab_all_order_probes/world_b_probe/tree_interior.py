"""Check the two branch-set constructions on triangulated strips of widths 2 and 3."""

from itertools import combinations, product

import networkx as nx


def strip(length):
    """The interior path has the given number of vertices."""
    core = [f"p{i}" for i in range(length)]
    left = [f"l{i}" for i in range(length - 1)]
    right = [f"r{i}" for i in range(length - 1)]
    rim = ["x1", "x2", *left, "y1", "y2", *reversed(right)]
    graph = nx.Graph()
    nx.add_cycle(graph, rim)
    nx.add_path(graph, core)
    for i in range(length - 1):
        graph.add_edges_from(product((left[i], right[i]), core[i : i + 2]))
    for tip, pair in [(core[0], ("x1", "x2")), (core[-1], ("y1", "y2"))]:
        graph.add_edges_from(product([tip], (*pair, "a", "b")))
        graph.add_edges_from(product(pair, ("a", "b", "u", "v")))
    graph.add_edge("u", "v")
    return graph, core, rim


def model(graph, core, rim):
    full = {"x1", "x2", "y1", "y2"}
    other = set(rim) - full
    if all(set(graph[z]) & other for z in ("u", "v")):
        return [
            {"a", "x1"}, {"b", "x2"}, {"u"}, {"v"}, {"y1"}, {"y2"},
            set(core) | other,
        ]
    # The split endpoint of rim degree four already sees both apices.
    low, partner = ("u", "v") if not set(graph["u"]) & other else ("v", "u")
    return [
        {"a", core[0]}, {"b"}, {low}, {partner, "x1"},
        set(rim[1 : rim.index("y1")]) | set(core[1:]), {"y1"}, {"y2"},
    ]


def check(graph, bags):
    assert len(bags) == 7
    for bag in bags:
        assert nx.is_connected(graph.subgraph(bag))
    for first, second in combinations(bags, 2):
        assert first.isdisjoint(second)
        assert any(graph.has_edge(i, j) for i in first for j in second)


def main():
    counts = [0, 0]
    for length in (2, 3):
        base, core, rim = strip(length)
        flanks = [z for z in rim if z[0] in "lr"]
        optional = list(product(("u", "v"), [*flanks, "a", "b"]))
        for choices in product((False, True), repeat=len(optional)):
            graph = base.copy()
            graph.add_edges_from(edge for edge, include in zip(optional, choices) if include)
            if any(graph.degree(z) < 7 for z in ("u", "v")):
                continue
            check(graph, model(graph, core, rim))
            both_extra = all(set(graph[z]) & set(flanks) for z in ("u", "v"))
            counts[int(both_extra)] += 1
    print(f"PASS: {counts[0]} four-neighbour cases, {counts[1]} other cases")


if __name__ == "__main__":
    main()
