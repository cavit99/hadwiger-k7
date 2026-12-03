"""Test all 128 labelled omission patterns on the chorded pentagon minor."""

from itertools import combinations, product

import networkx as nx


RIM = tuple(range(5))
INNER = (0, 2, 3, 4)
APICES = ("a", "b")
SPLIT = ("u", "v")


def graph_with_chord(omissions, joined):
    graph = nx.cycle_graph(RIM)
    graph.add_edge(0, 2)
    graph.add_edges_from(product(RIM, APICES))
    graph.add_edge(*SPLIT)
    if joined:
        graph.add_edge(*APICES)
    for vertex, missed in zip(SPLIT, omissions):
        graph.add_edges_from((vertex, x) for x in (*RIM, *APICES) if x != missed)
    return graph


def model(omissions):
    missed = set(omissions)
    if missed.isdisjoint({0, 1, 2}):
        return [{"a", 3}, {"b", 4}, {"u"}, {"v"}, {0}, {1}, {2}]

    # Use the shared rim contact at 1 to complete the missing apex edge.
    first = next((z for z in APICES if z in missed), "a")
    second = "b" if first == "a" else "a"
    outside = [{first, 1}, {second}, {"u"}, {"v"}]
    blocked = missed.intersection(INNER)
    for left, right in zip(INNER, (*INNER[1:], INNER[0])):
        if blocked.issubset({left, right}):
            return outside + [{left, right}] + [{v} for v in INNER if v not in (left, right)]

    # The two splitters see both apices and miss opposite vertices of the square.
    if blocked == {0, 3}:
        return [{"a", 3}, {"b"}, {"u"}, {"v"}, {0, 4}, {1}, {2}]
    assert blocked == {2, 4}
    return [{"a", 4}, {"b"}, {"u"}, {"v"}, {2, 3}, {1}, {0}]


def main():
    for omissions in product((None, *RIM, *APICES), repeat=2):
        bags = model(omissions)
        for joined in (False, True):
            graph = graph_with_chord(omissions, joined)
            assert len(bags) == 7
            for bag in bags:
                assert nx.is_connected(graph.subgraph(bag))
            for first, second in combinations(bags, 2):
                assert first.isdisjoint(second)
                assert any(graph.has_edge(x, y) for x in first for y in second)
    print("PASS: 128 chorded pentagon models")


if __name__ == "__main__":
    main()
