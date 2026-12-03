"""Check the facial boundary and the split criterion on explicit polyhedral disks."""

from itertools import combinations, product

import networkx as nx


def faces(graph):
    planar, embedding = nx.check_planarity(graph)
    assert planar
    visited = set()
    return [embedding.traverse_face(x, y, visited) for x, y in embedding.edges
            if (x, y) not in visited]


def incomplete_neighbourhood():
    # Three concentric hexagons, two end caps, and one deleted middle edge.
    graph = nx.Graph()
    for level, i in product(range(3), range(6)):
        z = 6 * level + i
        graph.add_edge(z, 6 * level + (i + 1) % 6)
        if level < 2:
            graph.add_edges_from([(z, z + 6), (z, 6 * (level + 1) + (i - 1) % 6)])
        if level == 0:
            graph.add_edge(z, 18)
        if level == 2:
            graph.add_edge(z, 19)
    graph.remove_edge(6, 7)
    assert nx.node_connectivity(graph) == 5 and nx.check_planarity(graph)[0]
    quotient = nx.contracted_nodes(graph, 0, 1, self_loops=False)
    core = quotient.subgraph(set(quotient) - {0})
    boundary, = [face for face in faces(core) if set(quotient[0]) <= set(face)]
    assert set(boundary) - set(quotient[0]) == {12}
    host = graph.copy()
    host.add_edge(20, 21)
    host.add_edges_from(product(graph, (20, 21)))
    assert nx.node_connectivity(host) == 7
    return len(boundary), len(quotient[0])


def split_at_both_caps():
    # Two hexagons triangulate an annulus. Each cap is an adjacent pair of twins.
    graph = nx.Graph()
    for i in range(6):
        j = (i + 1) % 6
        graph.add_edges_from([(i, j), (6 + i, 6 + j), (i, 6 + i), (j, 6 + i)])
    graph.add_edges_from(product(range(6), ("u", "v")))
    graph.add_edges_from(product(range(6, 12), ("t", "b")))
    graph.add_edges_from([("u", "v"), ("t", "b")])
    graph.add_edges_from([("a", z) for z in graph])
    assert nx.node_connectivity(graph) == 7
    split = graph.subgraph(set(graph) - {"a", "b"})
    assert not nx.check_planarity(split)[0]
    assert nx.check_planarity(nx.contracted_nodes(split, "u", "v", self_loops=False))[0]
    assert set(graph["b"]).isdisjoint({"u", "v", *range(6)})
    # The four cap vertices separately complete the first four longitudinal bags.
    bags = [{i, i + 6} for i in range(6)]
    for bag, special in zip(bags, ("u", "v", "t", "b")):
        bag.add(special)
    bags.append({"a"})
    assert all(nx.is_connected(graph.subgraph(bag)) for bag in bags)
    for left, right in combinations(bags, 2):
        assert left.isdisjoint(right) and any(graph.has_edge(v, w) for v in left for w in right)
    return len(graph)


def witness_sets(rim, arms):
    witnesses = {frozenset(t) for t in combinations(arms[0] & arms[1], 3)}
    for four in combinations(rim, 4):
        if any(all(vertex in arms[(i + parity) % 2] for i, vertex in enumerate(four))
               for parity in (0, 1)):
            witnesses.add(frozenset(four))
    return witnesses


def unavoidable_feet():
    counts = [0, 0, 0]
    for length in range(5, 9):
        rim = range(length)
        for word in product(("u", "v", "uv"), repeat=length):
            arms = [{i for i in rim if root in word[i]} for root in ("u", "v")]
            if min(map(len, arms)) < 4:
                continue
            witnesses = witness_sets(rim, arms)
            if witnesses:
                forced = frozenset.intersection(*witnesses)
                assert len(forced) <= 2
                counts[len(forced)] += 1
    assert all(counts)
    return counts


def split_word_checks():
    counts = {True: 0, False: 0}
    # The icosahedron with one vertex removed supplies a pentagonal disk.
    graph = nx.icosahedral_graph()
    contacts = set(graph[0])
    graph.remove_node(0)
    rim, = [face for face in faces(graph) if set(face) == contacts]
    for word in product(("u", "v", "uv", ""), repeat=5):
        arms = [set(z for z, label in zip(rim, word) if root in label)
                for root in ("u", "v")]
        # Three pins on each star force it into the outside face.
        if min(map(len, arms)) < 3:
            continue
        candidate = graph.copy()
        candidate.add_edge("u", "v")
        for root, arm in zip(("u", "v"), arms):
            candidate.add_edges_from((root, z) for z in arm)
        predicted = not witness_sets(rim, arms)
        assert nx.check_planarity(candidate)[0] == predicted
        counts[predicted] += 1
    return counts


if __name__ == "__main__":
    boundary, neighbours = incomplete_neighbourhood()
    print(f"Seven-connected two-apex example: boundary {boundary}, split contacts {neighbours}")
    print(f"Separated caps: {split_at_both_caps()} vertices, verified K7 model")
    counts = split_word_checks()
    print(f"Split words: {counts[True]} planar and {counts[False]} nonplanar")
    print(f"Conflicting words with zero, one or two unavoidable feet: {unavoidable_feet()}")
