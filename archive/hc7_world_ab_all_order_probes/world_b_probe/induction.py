"""Check both lift obstructions and the contractions preserving a split witness."""

from itertools import combinations

import networkx as nx


def join_pair(graph):
    result = graph.copy()
    result.add_edge("a", "b")
    for root in ("a", "b"):
        result.add_edges_from((root, x) for x in graph)
    return result


def contract(graph, x, y):
    return nx.contracted_nodes(graph, x, y, self_loops=False)


def planar(graph):
    return nx.check_planarity(graph)[0]


def planarising_pairs(graph):
    return [
        pair for pair in combinations(graph, 2)
        if planar(graph.subgraph(set(graph) - set(pair)))
    ]


def locked_icosahedron():
    ico = nx.icosahedral_graph()
    base = join_pair(ico)
    assert nx.node_connectivity(base) == 7 and planar(ico)
    # For every edge in the icosahedron a common neighbour drops below 7.
    assert all(any(base.degree(z) == 7 for z in nx.common_neighbors(base, x, y))
               for x, y in ico.edges)

    u, v = 0, 12
    split = ico.copy()
    split.add_edges_from((v, z) for z in {*ico[u], u})
    host = join_pair(split)
    assert nx.node_connectivity(host) == 7
    assert not planar(split) and planar(contract(split, u, v))
    core = split.subgraph(set(split) - {u, v})
    for x, y in core.edges:
        assert any(host.degree(z) == 7 for z in nx.common_neighbors(host, x, y))
    return ico.number_of_edges(), core.number_of_edges()


def protected_contractions(host, witness):
    special = {"a", "b", "u", "v"}
    retained = special | set(witness)
    counts = {kind: [0, 0] for kind in ("core", "apex", "split")}
    for x, y in host.edges:
        if x in retained and y in retained:
            continue
        if y in retained:
            x, y = y, x
        kind = "core"
        if x in {"a", "b"}:
            kind = "apex"
        elif x in {"u", "v"}:
            kind = "split"
        smaller = contract(host, x, y)
        split = smaller.subgraph(set(smaller) - {"a", "b"})
        quotient = contract(split, "u", "v")
        assert nx.node_connectivity(split) >= 4 and not planar(split)
        is_planar, embedding = nx.check_planarity(quotient)
        assert is_planar and nx.node_connectivity(quotient) >= 3
        if len(witness) == 3:
            assert all(split.has_edge(z, t) for z in witness for t in ("u", "v"))
        else:
            rotation = [z for z in embedding.neighbors_cw_order("u") if z in witness]
            assert len(rotation) == 4
            parity = [witness.index(z) % 2 for z in rotation]
            assert all(parity[i] != parity[(i + 1) % 4] for i in range(4))
            assert all(split.has_edge(z, ("v", "u")[i % 2]) for i, z in enumerate(witness))
        counts[kind][0] += 1
        counts[kind][1] += nx.node_connectivity(smaller) >= 7
    return counts


def two_planar_contractions():
    # A_i = i, B_i = 7+i. Two triangulated caps share the B-cycle.
    graph = nx.Graph()
    u, v, p, q = "u", "v", "p", "q"
    graph.add_edges_from([(u, v), (p, q)])
    for i, upper in enumerate("BVVUVUU"):
        graph.add_edges_from([
            (i, (i + 1) % 7), (7 + i, 7 + (i + 1) % 7),
            (i, 7 + i), (i, 7 + (i - 1) % 7),
        ])
        if upper in "BU":
            graph.add_edge(i, u)
        if upper in "BV":
            graph.add_edge(i, v)
        if i in (0, 1, 2, 3, 6):
            graph.add_edge(7 + i, p)
        if i in (3, 4, 5, 6):
            graph.add_edge(7 + i, q)

    assert nx.node_connectivity(graph) == 5 and not planar(graph)
    assert planar(contract(graph, u, v)) and planar(contract(graph, 3, 4))
    host = join_pair(graph)
    smaller = contract(host, 3, 4)
    assert nx.node_connectivity(host) == nx.node_connectivity(smaller) == 7
    assert planarising_pairs(smaller) == [("a", "b")]
    assert planarising_pairs(host) == []
    # A K7 model shows exactly which hypothesis the lift obstruction lacks.
    bags = [{3, u}, {4, v}, {5, 6}, {0, 1, 2}, set(range(7, 14)), {"a"}, {"b"}]
    assert all(nx.is_connected(host.subgraph(bag)) for bag in bags)
    for left, right in combinations(bags, 2):
        assert left.isdisjoint(right)
        assert any(host.has_edge(x, y) for x in left for y in right)
    return len(host), protected_contractions(host, (0, 3, 4, 5))


def three_common_feet():
    length = 7
    graph = nx.Graph()
    for i in range(length):
        j = (i + 1) % length
        graph.add_edges_from([("u", i), ("v", i), ("cap", 2 * length + i)])
        for level in range(3):
            x, y = level * length + i, level * length + j
            graph.add_edge(x, y)
            if level < 2:
                graph.add_edges_from([(x, length + x), (y, length + x)])
    graph.add_edge("u", "v")
    host = join_pair(graph)
    assert nx.node_connectivity(host) == 7
    counts = protected_contractions(host, (0, 2, 4))
    assert all(seven_connected for _, seven_connected in counts.values())
    return counts


if __name__ == "__main__":
    unsplit, split = locked_icosahedron()
    order, alternating = two_planar_contractions()
    print(f"Icosahedral degree witnesses: {unsplit} original and {split} split-core edges")
    print(f"Nonlifting example: {order} vertices, two planar contractions, verified K7 model")
    common = three_common_feet()
    print(f"Protected contractions, [tested, seven-connected]: {alternating=} {common=}")
