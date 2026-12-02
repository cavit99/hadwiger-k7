"""Deterministic algebraic and named graph inputs for the native census."""

import argparse
from heapq import heapify, heappop, heappush
from itertools import combinations, product
from random import Random

import networkx as nx

from verify import word


def emit(group, name, graph):
    assert list(graph) == list(range(len(graph))), name
    print(group, name, word(graph))


def labelled(graph):
    return nx.convert_node_labels_to_integers(graph)


def pair_graph(vertices, adjacent):
    graph = nx.empty_graph(len(vertices))
    graph.add_edges_from((i, j) for i, j in combinations(range(len(vertices)), 2)
                         if adjacent(vertices[i], vertices[j]))
    return graph


def circulants():
    for n in range(10, 37):
        for degree in (7, 8, 9):
            if n % 2 and degree % 2:
                continue
            for distances in combinations(range(1, (n + 1) // 2), degree // 2):
                steps = (*distances, n // 2) if degree % 2 else distances
                graph = nx.circulant_graph(n, steps)
                assert set(dict(graph.degree()).values()) == {degree}
                emit(f"C{n}_d{degree}", "_".join(map(str, steps)), graph)


def cayley_samples(samples):
    rng = Random(4603)
    groups = []
    for m in range(5, 23):
        elements = list(product(range(m), range(2)))

        def multiply(a, b, m=m):
            return (a[0] + (-1 if a[1] else 1) * b[0]) % m, a[1] ^ b[1]

        def inverse(a, m=m):
            return (a[0] if a[1] else -a[0]) % m, a[1]

        groups.append((f"D{2*m}", elements, multiply, inverse))
    for a, b in [(2, 6), (2, 8), (2, 10), (3, 6), (3, 9), (4, 4), (4, 6), (5, 5), (6, 6)]:
        elements = list(product(range(a), range(b)))
        groups.append((f"Z{a}xZ{b}", elements,
                       lambda x, y, a=a, b=b: ((x[0] + y[0]) % a, (x[1] + y[1]) % b),
                       lambda x, a=a, b=b: (-x[0] % a, -x[1] % b)))
    for k in (4, 5):
        groups.append((f"F2^{k}", list(range(1 << k)), int.__xor__, lambda x: x))

    for name, elements, multiply, inverse in groups:
        n = len(elements)
        ids = dict(zip(elements, range(n)))
        singles, pairs = [], []
        for x in elements[1:]:
            y = inverse(x)
            if y == x:
                singles.append(x)
            elif ids[x] < ids[y]:
                pairs.append((x, y))
        for degree in (7, 8, 9):
            for take in range(degree // 2 + 1):
                if take > len(pairs) or degree - 2 * take > len(singles):
                    continue
                if n <= 20:
                    choices = product(combinations(singles, degree - 2 * take),
                                      combinations(pairs, take))
                else:
                    choices = ((rng.sample(singles, degree - 2 * take), rng.sample(pairs, take))
                               for _ in range(samples))
                seen = set()
                for attempt, (fixed, both) in enumerate(choices):
                    generators = [*fixed, *(g for pair in both for g in pair)]
                    key = tuple(sorted(ids[g] for g in generators))
                    if key in seen:
                        continue
                    seen.add(key)
                    graph = nx.empty_graph(n)
                    graph.add_edges_from((ids[x], ids[multiply(x, g)])
                                         for x in elements for g in generators)
                    assert set(dict(graph.degree()).values()) == {degree}
                    emit(f"cayley_{name}_d{degree}", f"{take}_{attempt}", graph)


def coxeter():
    graph = nx.cycle_graph(24)
    graph.add_nodes_from(range(24, 28))
    for v, neighbours in enumerate([(0, 7, 18), (2, 8, 15), (10, 16, 23), (6, 14, 22)], 24):
        graph.add_edges_from((v, u) for u in neighbours)
    graph.add_edges_from([(5, 11), (9, 20), (1, 12), (13, 19), (4, 17), (3, 21)])
    assert set(dict(graph.degree()).values()) == {3} and nx.girth(graph) == 7
    return graph


def schlafli():
    lines = list(product(range(2), range(6))) + [(2, pair) for pair in combinations(range(6), 2)]

    def skew(x, y):
        kind, i = x
        other, j = y
        if kind == other == 2:
            return len(set(i) & set(j)) == 1
        if other == 2:
            return i not in j
        return kind == other or i == j

    graph = pair_graph(lines, skew)
    assert len(graph) == 27 and set(dict(graph.degree()).values()) == {16}
    return graph


def gq33():
    points = [x for x in product(range(3), repeat=4)
              if next((a for a in x if a), 0) == 1]
    graph = pair_graph(points, lambda x, y:
                       (x[0] * y[1] - x[1] * y[0] + x[2] * y[3] - x[3] * y[2]) % 3 == 0)
    assert len(graph) == 40 and set(dict(graph.degree()).values()) == {12}
    return graph


def double(graph):
    n = len(graph)
    cover = nx.empty_graph(2 * n)
    for u, v in graph.edges:
        cover.add_edges_from([(u, v+n), (v, u+n)])
    return cover


def join(graph, count, adjacent):
    result = graph.copy()
    n = len(graph)
    result.add_nodes_from(range(n, n + count))
    result.add_edges_from(product(range(n), range(n, n + count)))
    if adjacent:
        result.add_edge(n, n+1)
    return result


def named_seeds():
    named = {
        "petersen": nx.petersen_graph(), "icosahedron": nx.icosahedral_graph(),
        "dodecahedron": nx.dodecahedral_graph(), "moebius_kantor": nx.moebius_kantor_graph(),
        "coxeter": coxeter(), "heawood": nx.heawood_graph(), "pappus": nx.pappus_graph(),
        "desargues": nx.desargues_graph(), "tutte": nx.tutte_graph(),
        "hoffman_singleton": nx.hoffman_singleton_graph(), "schlafli": schlafli(),
        "gq33": gq33(), "clebsch": pair_graph(list(range(16)), lambda a, b: a ^ b in {1, 2, 4, 8, 15}),
        # Sparse6 data for the 7-valent Klein graph from the Sage graph catalogue.
        "klein7": nx.from_sparse6_bytes(
            b":W__@~AaBbC_CDbDcE~F_AG_@DEH_IgHIJbFGIKaFHILeFGHMdFKN_EKOPaCNP"
            b"Q~HOQRcGLRS~BKMSTdJKLPTU".replace(b"~", bytes([96]))),
        "shrikhande": pair_graph(list(product(range(4), repeat=2)), lambda a, b:
                                 ((a[0]-b[0]) % 4, (a[1]-b[1]) % 4)
                                 in {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}),
        "rook4": labelled(nx.line_graph(nx.complete_bipartite_graph(4, 4))),
    }
    assert set(dict(named["klein7"].degree()).values()) == {7}
    for q in (5, 13, 17, 29, 37, 41):
        named[f"paley{q}"] = nx.Graph(nx.paley_graph(q))
    for q, d in [(2, 4), (2, 5), (3, 2), (3, 3), (4, 2), (5, 2), (6, 2)]:
        named[f"hamming{q}_{d}"] = pair_graph(list(product(range(q), repeat=d)), lambda a, b:
                                              sum(x != y for x, y in zip(a, b)) == 1)
    for n, k in [(n, 2) for n in range(5, 11)] + [(6, 3), (7, 3)]:
        sets = [set(x) for x in combinations(range(n), k)]
        named[f"kneser{n}_{k}"] = pair_graph(sets, lambda a, b: not a & b)
        named[f"johnson{n}_{k}"] = pair_graph(sets, lambda a, b: len(a & b) == k-1)
    return {name: labelled(g) for name, g in named.items()}


def trim(graph, degree, rng):
    result = graph.copy()
    degrees = dict(result.degree())
    limit = 5 * len(result) - 15
    queue = [(-degrees[u]-degrees[v], rng.random(), u, v) for u, v in result.edges
             if min(degrees[u], degrees[v]) > degree]
    heapify(queue)
    while result.number_of_edges() > limit:
        if not queue:
            return None
        old, tie, u, v = heappop(queue)
        if min(degrees[u], degrees[v]) <= degree:
            continue
        priority = -degrees[u] - degrees[v]
        if old != priority:
            heappush(queue, (priority, tie, u, v))
            continue
        result.remove_edge(u, v)
        degrees[u] -= 1
        degrees[v] -= 1
    return result


def named_campaign(edits):
    rng = Random(29359)
    for seed, g in named_seeds().items():
        maximum = 52 if seed == "hoffman_singleton" else 45
        variants = {"base": g, "complement": nx.complement(g), "square": nx.power(g, 2),
                    "double": double(g)}
        if g.number_of_edges() <= maximum:
            variants["line"] = labelled(nx.line_graph(g))
        for variant, base in variants.items():
            if len(base) > maximum:
                continue
            hosts = [base, join(base, 1, False), join(base, 2, False), join(base, 2, True)]
            for j, host in enumerate(hosts):
                if not 10 <= len(host) <= maximum:
                    continue
                name = f"{seed}_{variant}_{j}"
                group = "named" if len(host) <= 45 else "hoffman_extended"
                emit(group, name, host)
                m = host.number_of_edges()
                limit = 5 * len(host) - 15
                degrees = dict(host.degree())
                delta = min(degrees.values())
                if m <= limit + 1 and delta >= 7:
                    for i, (u, v) in enumerate(host.edges):
                        if min(degrees[u], degrees[v]) >= 8:
                            changed = host.copy()
                            changed.remove_edge(u, v)
                            emit(f"{group}_delete", f"{name}_{i}", changed)
                if m < limit and delta >= 6:
                    low = {v for v in host if degrees[v] < 7}
                    for i, (u, v) in enumerate(nx.non_edges(host)):
                        if low <= {u, v}:
                            changed = host.copy()
                            changed.add_edge(u, v)
                            emit(f"{group}_add", f"{name}_{i}", changed)
                if m > limit and delta >= 7:
                    seen = set()
                    for floor in range(7, min(9, delta) + 1):
                        for i in range(edits):
                            if floor * len(host) > 2 * limit:
                                continue
                            changed = trim(host, floor, rng)
                            if changed is None:
                                continue
                            key = word(changed)
                            if key not in seen:
                                seen.add(key)
                                emit(f"{group}_trim", f"{name}_{floor}_{i}", changed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("campaign", choices=["cyclic", "cayley", "named"])
    parser.add_argument("--samples", type=int, default=64)
    parser.add_argument("--edits", type=int, default=6)
    args = parser.parse_args()
    if args.campaign == "cyclic":
        circulants()
    elif args.campaign == "cayley":
        cayley_samples(args.samples)
    else:
        named_campaign(args.edits)


if __name__ == "__main__":
    main()
