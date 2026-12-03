"""Check the rim-arc models on unicyclic disk interiors with and without a leaf."""

from itertools import product

import networkx as nx

from tree_interior import check


def disk(cycle_length, pendant_length):
    core = list(range(cycle_length + pendant_length))
    graph = nx.cycle_graph(cycle_length)
    tail = list(range(cycle_length, len(core)))
    nx.add_path(graph, [0, *tail])
    # Walk around the exterior face of the cycle with its pendant path.
    walk = list(range(cycle_length))
    if tail:
        walk[1:1] = [*tail, *reversed(tail[:-1]), 0]
    rim = []
    for i, t in enumerate(walk):
        side = ("side", i)
        graph.add_edges_from([(side, t), (side, walk[(i + 1) % len(walk)])])
        rim.append(side)
    private = []
    for t in core:
        count = max(0, 5 - graph.degree(t))
        start = rim.index(("side", walk.index(t)))
        new = [("private", t, i) for i in range(count)]
        rim[start:start] = new
        graph.add_edges_from((z, t) for z in new)
        private.extend(new)
    nx.add_cycle(graph, rim)
    assert nx.check_planarity(graph)[0]
    graph.add_edge("u", "v")
    graph.add_edges_from(product(private, ("u", "v", "a", "b")))
    for t in core:
        if graph.degree(t) == 5:
            graph.add_edges_from([(t, "a"), (t, "b")])
    marks = [z for z in rim if z in private]
    return graph, set(core), rim, marks


def gap(rim, left, right):
    start = rim.index(left)
    order = rim[start:] + rim[:start]
    return order[1:order.index(right)]


def five_bags(core, rim, marks):
    x, y, p, q, r = marks[:5]
    return [
        {"a", x}, {"b", y}, {"u"}, {"v"},
        core | {p, *gap(rim, p, q)}, {q, *gap(rim, q, r)}, {r},
    ]


def four_bags(core, rim, marks, first, second):
    for i, p in enumerate(marks):
        q = marks[(i + 1) % len(marks)]
        arc = set(gap(rim, p, q))
        if arc.isdisjoint([first, second]):
            x, y = (z for z in marks if z not in (p, q))
            return [
                {"a", x}, {"b", y}, {"u"}, {"v"}, {p} | arc, {q},
                core | (set(rim) - set(marks) - arc),
            ]
    raise AssertionError("two vertices cannot hit four disjoint open arcs")


def low_bags(graph, core, rim, marks, t, low, partner):
    x, = set(graph[t]) & set(marks)
    index = marks.index(x)
    x, y, p, q = marks[index:] + marks[:index]
    return [
        {"a", t}, {"b"}, {low}, {partner, x}, (core - {t}) | {y},
        {p, *gap(rim, p, q)}, {q},
    ]


def triangle_bags(graph):
    # The flank opposite i is the side between the other two triangle vertices.
    flanks = [("side", (i + 1) % 3) for i in range(3)]
    count = 0
    for labels in product(("u", "v", "uv"), repeat=3):
        if not all(any(root in label for label in labels) for root in ("u", "v")):
            continue
        test = graph.copy()
        for flank, label in zip(flanks, labels):
            test.add_edges_from((flank, root) for root in label)
        i, j = next((i, j) for i, j in product(range(3), repeat=2)
                    if i != j and "u" in labels[i] and "v" in labels[j])
        k = 3 - i - j
        check(test, [
            {0}, {1}, {2}, {"u", flanks[i], ("private", i, 0)},
            {"v", flanks[j], ("private", j, 0)}, {"a", ("private", k, 0)}, {"b"},
        ])
        count += 1
    return count


def main():
    totals = [0, 0, 0, 0]
    for r, tail in product(range(3, 9), range(4)):
        graph, core, rim, marks = disk(r, tail)
        if len(marks) >= 5:
            check(graph, five_bags(core, rim, marks))
            totals[0] += 1
        elif len(marks) == 4:
            other = [z for z in rim if z not in marks]
            for first, second in product(other, repeat=2):
                test = graph.copy()
                test.add_edges_from([("u", first), ("v", second)])
                check(test, four_bags(core, rim, marks, first, second))
                totals[1] += 1
            for t in range(r):
                if len(set(graph[t]) & set(marks)) != 1:
                    continue
                for low, partner in (("u", "v"), ("v", "u")):
                    test = graph.copy()
                    test.add_edges_from([(low, "a"), (low, "b")])
                    check(test, low_bags(test, core, rim, marks, t, low, partner))
                    totals[2] += 1
        else:
            assert (r, tail, len(marks)) == (3, 0, 3)
            totals[3] += triangle_bags(graph)
    print(f"PASS: {totals[0]} five-mark, {totals[1]} four-mark, "
          f"{totals[2]} low-endpoint, {totals[3]} triangle models")


if __name__ == "__main__":
    main()
