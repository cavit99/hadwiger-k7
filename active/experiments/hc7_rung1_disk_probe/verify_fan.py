"""Independent four-perimeter strip certificate, with no SAT dependency."""

from itertools import combinations, product

import networkx as nx

from families import fan


def extends(graph, lists, pinned):
    choices = {v: set(lists[v]) for v in graph}
    for v, c in pinned.items():
        choices[v] &= {c}

    def search(domains):
        domains = {v: cs.copy() for v, cs in domains.items()}
        while True:
            if any(not cs for cs in domains.values()):
                return False
            fixed = [v for v, cs in domains.items() if len(cs) == 1]
            if not fixed:
                break
            for v in fixed:
                if v not in domains:
                    continue
                if not domains[v]:
                    return False
                colour, = domains.pop(v)
                for u in graph[v]:
                    if u in domains:
                        domains[u].discard(colour)
        if not domains:
            return True
        v = min(domains, key=lambda v: (len(domains[v]), -graph.degree(v), v))
        return any(search(domains | {v: {c}}) for c in sorted(domains[v]))

    return search(choices)


def instance(length):
    masks, edges, boundary = fan(length)
    graph = nx.Graph(edges)
    lists = {v: tuple(c + 1 for c in range(6) if mask & (1 << c))
             for v, mask in enumerate(masks)}
    return graph, lists, boundary


def exact_piece():
    graph, lists, _ = instance(1)
    total = 0
    for p, q, x, y in product(range(1, 7), range(1, 7), range(1, 5), range(1, 5)):
        if any(c in (p, q) for c in (x, y)):
            continue
        result = extends(graph, lists, {0: p, 1: q, 2: x, 4: y})
        assert result == bool(set(range(1, 5)) - {p, q, x, y})
        total += result
    assert total == 268


def verify(length):
    graph, lists, boundary = instance(length)
    assert len(graph) == 2 * length + 3 and len(boundary) == 4
    d = set(graph) - set(boundary)
    cycle = {tuple(sorted((u, v))) for u, v in zip(boundary, (*boundary[1:], boundary[0]))}
    assert {tuple(sorted(e)) for e in graph.subgraph(boundary).edges} == cycle
    cone = graph.copy()
    cone.add_edges_from((len(graph), v) for v in boundary)
    assert nx.check_planarity(cone)[0]
    assert max(dict(graph.subgraph(d).degree()).values()) <= 3
    assert max(map(len, nx.find_cliques(graph.subgraph(d)))) <= 3
    assert all(graph.degree(v) == 4 for v in d)
    pinned = dict(zip(boundary, (1, 3, 2, 4)))
    assert not extends(graph, lists, pinned)
    assert extends(graph, lists, pinned | {boundary[-1]: 3})
    for v in sorted(d):
        smaller = graph.copy()
        smaller.remove_node(v)
        assert extends(smaller, lists, pinned), (length, v)
    for e in graph.edges:
        if tuple(sorted(e)) in cycle:
            continue
        smaller = graph.copy()
        smaller.remove_edge(*e)
        assert extends(smaller, lists, pinned), (length, e)

    # Verify the five-vertex wheel in the planar remainder. This prevents
    # embedding the same marked disk with the two prescribed apex vertices.
    wheel = graph.subgraph({0, 1, 2, 3, 4})
    assert len(wheel) == 5 and wheel.degree(3) == 4
    assert list(dict(wheel.subgraph(set(wheel) - {3}).degree()).values()) == [2] * 4

    # The natural two-apex join cannot be embedded with a different
    # planarising pair either. Every two-vertex deletion leaves a wheel.
    a, b = len(graph), len(graph) + 1
    augmented = graph.copy()
    augmented.add_edge(a, b)
    augmented.add_edges_from((hub, v) for hub in (a, b) for v in graph)
    for deletion in combinations(augmented, 2):
        hubs = {0, 1, a, b} - set(deletion)
        path = sorted(set(graph) - {0, 1} - set(deletion))
        if len(hubs) == 2:
            p, q = sorted(hubs)
            centre, rim = path[1], (p, path[0], q, path[2])
        elif len(hubs) == 3:
            centre = min(hubs & {a, b})
            p, q = sorted(hubs - {centre})
            rim = (p, path[0], q, path[1])
        else:
            centre, rim = path[0], (0, a, 1, b)
        assert centre not in deletion and not set(rim).intersection(deletion)
        assert all(augmented.has_edge(centre, v) for v in rim)
        assert all(augmented.has_edge(u, v) for u, v in zip(rim, (*rim[1:], rim[0])))

    for u, v in graph.edges:
        if u not in d or v not in d:
            continue
        smaller = nx.contracted_edge(graph, (u, v), self_loops=False)
        assert extends(smaller, lists, pinned)
    return len(d), graph.number_of_edges() - len(cycle)


def main():
    exact_piece()
    totals = [verify(k) for k in range(1, 21)]
    print("Exact tile relation: 268 extending pairs")
    print(f"Fan: {len(totals)} non-extending disks, "
          f"{sum(x for x, _ in totals)} vertex and {sum(y for _, y in totals)} edge deletions extend")
    print("Every two-vertex deletion of each natural apex join retains a 4-wheel")


if __name__ == "__main__":
    main()
