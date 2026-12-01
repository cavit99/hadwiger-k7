"""Check the explicit 40-vertex graph in barriers/hc7_dense_singleton_core.md.

Run with uv run python3 active/experiments/hc7_dense_singleton_core_verify.py.
The two-apex minor exclusion and the complement claim are proved in the source.
"""

from functools import cache
from itertools import combinations


def connected(vertices, neighbours):
    if not vertices:
        return False
    seen = {min(vertices)}
    stack = list(seen)
    while stack:
        fresh = (neighbours[stack.pop()] & vertices) - seen
        seen.update(fresh)
        stack.extend(fresh)
    return seen == vertices


def check_model(bags, neighbours):
    assert len(bags) == 7
    assert len(set.union(*bags)) == sum(map(len, bags))
    for i, bag in enumerate(bags):
        assert connected(bag, neighbours)
        contacts = set.union(*(neighbours[v] for v in bag))
        for j in range(i):
            assert bool(contacts & bags[j]) == ((j, i) != (0, 1))


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks.")
    lower = tuple(range(12))
    outer = tuple(range(12, 24))
    middle = tuple(range(24, 30))
    upper = tuple(range(30, 36))
    c, d, s, t = range(36, 40)
    planar = set(range(38))
    graph = [set() for _ in range(40)]

    def edge(a, b):
        graph[a].add(b)
        graph[b].add(a)

    for cycle in (lower, outer, middle, upper):
        for i, v in enumerate(cycle):
            edge(v, cycle[i - 1])
    for i, v in enumerate(outer):
        edge(v, lower[i - 1])
        edge(v, lower[i])
        edge(c, lower[i])
    for i, v in enumerate(middle):
        for offset in range(3):
            edge(v, outer[(2 * i + offset) % 12])
        edge(upper[i], middle[i - 1])
        edge(upper[i], v)
        edge(d, upper[i])
    for v in planar - set(middle[:3]):
        edge(s, v)
    for v in planar - set(middle[3:]):
        edge(t, v)
    edge(s, t)

    # Every link in the triangle complex is a cycle, and its Euler characteristic is two.
    degrees = []
    for v in planar:
        link = graph[v] & planar
        assert connected(link, graph) and all(len(graph[w] & link) == 2 for w in link)
        degrees.append(len(link))
    assert sum(degrees) == 216 and len(planar) - sum(degrees) // 2 + sum(degrees) // 3 == 2
    for removed in combinations(planar, 4):
        assert connected(planar - set(removed), graph)

    colours = {}
    for cycle, first in ((lower, 0), (middle, 0), (outer, 2), (upper, 2)):
        colours.update((v, first + i % 2) for i, v in enumerate(cycle))
    colours.update({c: 2, d: 0, s: 4, t: 5})
    assert all(colours[v] != colours[w] for v in colours for w in graph[v])

    @cache
    def independence(subset):
        if not subset:
            return 0
        v = max(subset, key=lambda w: len(graph[w] & subset))
        rest = subset - {v}
        return max(independence(rest), 1 + independence(rest - graph[v]))

    assert min(map(len, graph)) == 7
    assert all(independence(frozenset(ns)) <= len(ns) - 5 for ns in graph)
    core = set(range(40)) - {lower[0], lower[2]}
    assert sum(map(len, graph)) // 2 == 179
    assert sum(len(graph[v] & core) for v in core) // 2 == 165
    cut = graph[lower[1]] & core
    assert cut == {c, outer[1], outer[2], s, t}
    assert sum(len(graph[v] & cut) for v in cut) // 2 == 8
    assert connected(core - cut - {lower[1]}, graph)
    rim = (c, lower[6], outer[7], outer[8], lower[8])
    assert set(rim) <= core & graph[lower[7]] & graph[s] & graph[t]
    assert {s, t} <= graph[lower[7]] and all(rim[i - 1] in graph[v] for i, v in enumerate(rim))

    check_model([{lower[0]}, {lower[2]}, {c, lower[11], outer[0]}, {outer[1], outer[2]},
                 {lower[1]}, {s}, {t}], graph)
    core_bags = [{lower[7]}, {lower[9], outer[9]}, {c, lower[6], outer[7]},
                 {outer[8]}, {lower[8]}, {s}, {t}]
    assert set.union(*core_bags) <= core
    check_model(core_bags, graph)
    print("PASS: 40 vertices, 179 edges, 165 core edges, eight-edge five-cut and two minor models")


if __name__ == "__main__":
    main()
