"""Check the explicit seven bags on two rings and an exterior cross.

Run with uv run python3 active/experiments/hc7_concentrated_probe/verify_collar.py.
The tests include every four-root set at ring lengths 4 through 10.
"""

from itertools import combinations, product

import networkx as nx


def collar_model(size, roots, adjacent, lengths):
    outer = [("outer", i) for i in range(size)]
    inner = [("inner", i) for i in range(size)]
    graph = nx.Graph()
    nx.add_cycle(graph, inner)
    nx.add_cycle(graph, outer)
    graph.add_edges_from(zip(outer, inner))
    for apex in ("a", "b"):
        graph.add_edges_from((apex, v) for v in inner + outer)
    if adjacent:
        graph.add_edge("a", "b")

    # The cyclic interval from each root up to (but excluding) the next.
    rim_bags = []
    for i, root in enumerate(roots):
        width = (roots[(i + 1) % 4] - root) % size
        rim_bags.append({outer[(root + step) % size] for step in range(width)})
    for i, length in enumerate(lengths):
        interior = [("cross", i, j) for j in range(length - 1)]
        nx.add_path(graph, [outer[roots[i]], *interior, outer[roots[i + 2]]])
        rim_bags[i].update(interior)
    centre = set(inner)
    apex_bag = {"a"}
    if not adjacent:
        spare = next(inner[j] for j in range(size) if j not in roots)
        centre.remove(spare)
        apex_bag.add(spare)
    return graph, [*rim_bags, centre, apex_bag, {"b"}]


def is_clique_model(graph, bags):
    if len(bags) != 7 or any(not bag or not bag <= graph.nodes for bag in bags):
        return False
    if any(not nx.is_connected(graph.subgraph(bag)) for bag in bags):
        return False
    for left, right in combinations(bags, 2):
        if not left.isdisjoint(right):
            return False
        if not any(v in right for u in left for v in graph[u]):
            return False
    return True


def main():
    # Plain K7 and K7 minus an edge calibrate the independent bag checker.
    clique = nx.complete_graph(7)
    singletons = [{v} for v in clique]
    assert is_clique_model(clique, singletons)
    clique.remove_edge(0, 1)
    assert not is_clique_model(clique, singletons)
    cases = 0
    for size in range(4, 11):
        for roots in combinations(range(size), 4):
            for adjacent in (False, True):
                if size == 4 and not adjacent:
                    continue  # The construction needs a spare inner vertex.
                for lengths in product((1, 3), repeat=2):
                    graph, bags = collar_model(size, roots, adjacent, lengths)
                    assert is_clique_model(graph, bags)
                    cases += 1
    print(f"PASS: {cases} collar models at ring lengths 4 through 10")


if __name__ == "__main__":
    main()
