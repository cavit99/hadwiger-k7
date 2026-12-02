"""Classify the marked neighbourhood of a degree-seven vertex seeing two apices."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

import networkx as nx

# 0,...,4 are disk neighbours and 5,6 are the apices.
NAMES = ("A0", "A2", "A1", "D")
PAIRS = tuple(combinations(range(5), 2))
RIM = frozenset({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)})


def edge_set(graph):
    return frozenset(tuple(sorted(pair)) for pair in graph.edges)


def inflation(sizes):
    parts = []
    for size in sizes:
        start = sum(map(len, parts))
        parts.append(tuple(range(start, start + size)))
    edges = [e for p in parts for e in combinations(p, 2)]
    edges += [(x, y) for i, p in enumerate(parts) for x in p for y in parts[(i + 1) % 5]]
    return frozenset(tuple(sorted(e)) for e in edges)


MINIMAL = {
    "H1": frozenset((*combinations(range(3), 2), *combinations(range(3, 7), 2))),
    "H2": inflation((3, 1, 1, 1, 1)),
    "H3": inflation((2, 2, 1, 1, 1)),
    "H0": inflation((2, 1, 2, 1, 1)),
}
H2_EXACT = frozenset({(0, 1), (0, 2), (1, 2), (0, 3), (1, 3),
                                  (2, 3), (0, 4), (1, 4), (2, 4), (3, 5),
                                  (5, 6), (4, 6)})
H3_EXACT = frozenset({*combinations(range(4), 2), (0, 4), (1, 4), (2, 5),
                      (3, 5), (4, 6), (5, 6)})


def cliques(edges, k, order=7):
    return [vs for vs in combinations(range(order), k)
            if all(pair in edges for pair in combinations(vs, 2))]


def neighbour_edges(rim, types):
    return rim | {(5, 6)} | {(v, 5 + bit) for v, t in enumerate(types)
                            for bit in range(2) if t & (1 << bit)}


@cache
def reject(edges):
    if any(not any(e in edges for e in combinations(vs, 2))
           for vs in combinations(range(7), 3)):
        return "independent triple"
    if cliques(edges, 5):
        return "literal K6"
    # With the centre as one common neighbour, three more already violate Prop. 4.
    for triangle in cliques(edges, 3):
        if sum(all(tuple(sorted((v, u))) in edges for u in triangle)
               for v in set(range(7)) - set(triangle)) >= 3:
            return "triangle codegree"
    h = nx.Graph()
    h.add_nodes_from(range(7))
    h.add_edges_from(edges)
    f = nx.complement(h)
    if not nx.is_biconnected(f.subgraph([v for v in f if f.degree(v)])):
        return "complement"
    if len(nx.max_weight_matching(f, maxcardinality=True)) < 3:
        return "complement matching"
    if any(h.degree(v) == 6 and nx.is_bipartite(f.subgraph(set(f) - {v})) for v in h):
        return "universal vertex and two triangles"
    # Contract the connected exterior to 8, with the centre at 7.
    join = h.copy()
    join.add_edges_from((x, u) for x in (7, 8) for u in h)
    if contains_k7(join):
        return "exterior contraction"
    return None


def contains_k7(graph):
    """Exact for graphs on at most nine vertices."""
    if graph.number_of_nodes() >= 7 and graph.number_of_edges() >= 21:
        if any(len(c) >= 7 for c in nx.find_cliques(graph)):
            return True
        if graph.number_of_nodes() > 7:
            return any(contains_k7(nx.contracted_edge(graph, e, self_loops=False,
                                                     store_contraction_as=None))
                       for e in graph.edges)
    return False


def image(edges, order):
    return frozenset(tuple(sorted((order[u], order[v]))) for u, v in edges)


def template_images():
    return {name: {image(edges, order) for order in permutations(range(7))}
            for name, edges in MINIMAL.items()}


def enumerate_rows():
    counts = Counter()
    rows = set()
    for bits in range(1 << len(PAIRS)):
        rim = frozenset(e for i, e in enumerate(PAIRS) if bits & (1 << i))
        orders = tuple(permutations(range(5)))
        if any(tuple(sorted(image(rim, order))) < tuple(sorted(rim)) for order in orders):
            continue
        automorphisms = tuple(order for order in orders if image(rim, order) == rim)
        cone = nx.Graph()
        cone.add_edges_from(rim)
        cone.add_edges_from((v, 5) for v in range(5))
        if not nx.check_planarity(cone)[0]:
            continue
        for types in product(range(4), repeat=5):
            if types.count(3) > 3:
                continue
            # Short-circuit marked copies before performing the host screens.
            if any(tuple(types[u] ^ swap if types[u] in (1, 2) else types[u]
                         for u in order) < types
                   for order in automorphisms for swap in (0, 3)):
                continue
            failure = reject(neighbour_edges(rim, types))
            counts[failure or "survives"] += 1
            if failure is None:
                rows.add((tuple(sorted(rim)), types))
    return sorted(rows, key=lambda row: (len(row[0]), row)), counts


@cache
def degree_clauses(edges):
    """(vertex set, threshold host degree, required number), exact types only."""
    if len(edges) != 12:
        return ()
    for order in permutations(range(7)):
        if image(H2_EXACT, order) == edges:
            a, b, c, s, t, p, q = order
            return (((a, b, c), 9, 3), ((s, t), 8, 2), ((p, q), 8, 1))
        if image(H3_EXACT, order) == edges:
            clique = tuple(sorted(order[:4]))
            return ((clique, 8, 4), (clique, 9, 2))
    return ()


def cycle_word(types):
    return min(tuple(types[(shift + sign * i) % 5] ^ swap
                     if types[(shift + sign * i) % 5] in (1, 2)
                     else types[(shift + sign * i) % 5] for i in range(5))
               for shift in range(5) for sign in (-1, 1) for swap in (0, 3))


def main():
    # Templates are exactly the edge-minimal seven-vertex alpha <= 2 graphs.
    atlas = [g for g in nx.graph_atlas_g() if len(g) == 7]
    templates = template_images()
    assert templates["H2"] == {image(H2_EXACT, p) for p in permutations(range(7))}
    assert templates["H3"] == {image(H3_EXACT, p) for p in permutations(range(7))}
    assert {edge_set(g) for g in atlas
            if not cliques(edge_set(nx.complement(g)), 3) and not cliques(edge_set(g), 5)
            and all(cliques(edge_set(nx.complement(g)) | {e}, 3) for e in g.edges)
            } <= set().union(*templates.values())
    assert all(not cliques(frozenset(combinations(range(7), 2)) - e, 3)
               for e in MINIMAL.values())
    rows, counts = enumerate_rows()
    print("# Marked degree-seven neighbourhoods")
    print()
    print("The types follow the order 0–4. The apex edge is included in the edge count.")
    print("A tick marks a planar link that embeds as a spanning subgraph of a five-cycle.")
    print("Every neighbour has host degree at least seven, with the extra clauses shown.")
    print()
    print("Screen counts (first failure per marked orbit)")
    print()
    print("| Result | Count |")
    print("|---|---:|")
    for reason, count in sorted(counts.items()):
        print(f"| {reason} | {count} |")
    print()
    print("| Planar link edges | Types 0–4 | Edges in the neighbourhood | "
          "Spanning templates | Extra host degree clauses | Five-cycle subgraph |")
    print("|---|---|---:|---|---|:---:|")
    for rim, types in rows:
        edges = neighbour_edges(frozenset(rim), types)
        contains = [name for name, imgs in templates.items() if any(h <= edges for h in imgs)]
        clauses = degree_clauses(edges)
        display = ", ".join(f"{k} of {','.join('ab'[v-5] if v >= 5 else str(v) for v in vs)} ≥{d}"
                            for vs, d, k in clauses)
        cycle_link = any(image(rim, order) <= RIM for order in permutations(range(5)))
        print(f"| {' '.join(str(u)+str(v) for u,v in rim)} | "
              f"{' '.join(NAMES[t] for t in types)} | {len(edges)} | "
              f"{', '.join(contains)} | {display or '—'} | {'✓' if cycle_link else '—'} |")
    cycle_rows = sum(any(image(rim, order) <= RIM for order in permutations(range(5)))
                     for rim, _ in rows)
    print()
    print(f"Of the {len(rows)} rows, {cycle_rows} have a planar link that embeds in a five-cycle "
          "(potentially the full cycle).")
    print()
    print("Full five-cycle attachment words, from the same enumeration")
    print()
    for p in sorted({cycle_word(types) for types in product(range(4), repeat=5)
                     if types.count(3) <= 3 and reject(neighbour_edges(RIM, types)) is None}):
        print(f"- `{' '.join(NAMES[t] for t in p)}`")


if __name__ == "__main__":
    main()
