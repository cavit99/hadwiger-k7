"""Check the three explicit 27-vertex constructions using only the standard library."""

from itertools import combinations


CASES = {
    "H2": {
        "rim": (2, 3, 5, 6, 4),
        "gaps": (1, 1, 3, 3, 1),
        "apex_omissions": {0: (5, 6, 13), 1: (5, 6, 10, 16)},
        "missing": ((0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6),
                    (3, 4), (3, 6), (4, 5)),
        "pair": (3, 4),
        "colours": "0123345x4513202315242454523",
        "other_colours": {(2, 5): "4501203x1231241253010313012",
                          (2, 6): "4501230x1251241230303030312"},
        "paths": ((0, 23, 13, 5), (0, 22, 13, 6), (1, 19, 10, 5),
                  (1, 17, 16, 6), (2, 8, 18, 19, 20, 21, 12, 5),
                  (2, 9, 18, 17, 25, 24, 14, 6)),
        "bags": {0: (0, 13, 22, 23), 1: (1,), 2: (2, 8, 9, 18),
                 5: (5, 10, 12, 19, 20, 21), 6: (6, 14, 16, 17, 24, 25)},
    },
    "H3": {
        "rim": (4, 1, 3, 5, 6),
        "gaps": (2, 1, 1, 2, 3),
        "apex_omissions": {0: (5, 6, 14), 2: (4, 6, 8)},
        "missing": ((0, 5), (0, 6), (1, 5), (1, 6), (2, 4), (2, 6),
                    (3, 4), (3, 6), (4, 5)),
        "pair": (4, 5),
        "colours": "4152330x5103024121021210203",
        "other_colours": {(1, 5): "4051203x5013214123232032301",
                          (1, 6): "4051230x5313214320202102013",
                          (3, 4): "4150023x5123104213230232301",
                          (3, 6): "4150230x5132124320301303012"},
        "paths": ((6, 14, 23, 0), (6, 15, 25, 17, 18, 9, 10, 1),
                  (6, 8, 18, 2), (6, 16, 25, 24, 23, 13, 12, 3)),
        "bags": {0: (0,), 1: (1,), 2: (2,), 3: (3,),
                 6: (6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 23, 24, 25)},
    },
    "H4": {
        "rim": (0, 2, 5, 6, 4),
        "gaps": (1, 2, 2, 2, 2),
        "apex_omissions": {1: (3, 4, 6, 8, 13, 15), 3: (1, 2, 5, 9, 11)},
        "missing": ((0, 5), (0, 6), (1, 3), (1, 4), (1, 6), (2, 3),
                    (2, 4), (2, 6), (3, 5), (4, 5)),
        "pair": (0, 5),
        "colours": "0415203x4532340131210121203",
        "paths": ((1, 9, 8, 3), (1, 18, 8, 4), (1, 12, 13, 6), (2, 9, 19, 3),
                  (2, 11, 21, 22, 23, 24, 15, 4), (2, 10, 19, 26, 17, 16, 15, 6)),
        "bags": {1: (1, 16, 15), 2: (2, 8, 9, 10, 11, 12, 13),
                 3: (3,), 4: (4,), 6: (6,)},
    },
}


def graph(case):
    neighbours = [set() for _ in range(27)]

    def join(a, b):
        neighbours[a].add(b)
        neighbours[b].add(a)

    rim = case["rim"]
    inner = list(range(8, 17))
    outer = list(range(17, 26))
    for ring in (rim, inner, outer):
        for i, v in enumerate(ring):
            join(v, ring[i - 1])
    start = 0
    for v, gap in zip(rim, case["gaps"], strict=True):
        join(7, v)
        for j in range(start, start + gap + 1):
            join(v, inner[j % 9])
        start += gap
    assert start == 9
    for i in range(9):
        join(inner[i], outer[i])
        join(inner[i], outer[(i + 1) % 9])
        join(26, outer[i])
    for a, omitted in case["apex_omissions"].items():
        for v in range(27):
            if v != a and v not in omitted:
                join(a, v)
    return neighbours


def mask(vertices):
    return sum(1 << v for v in vertices)


def reachable(edges, allowed, root):
    reached = 1 << root
    frontier = reached
    while frontier:
        v = frontier & -frontier
        frontier ^= v
        new = edges[v.bit_length() - 1] & allowed & ~reached
        reached |= new
        frontier |= new
    return reached


def check_colour_scheme(neighbours, edges, pair, colours, missing):
    x, y = pair
    terminals = set(range(7)) - {x, y}
    assert pair in missing and len(colours) == 27 and colours[7] == "x"
    assert colours.count("x") == 1 and set(colours) == set("012345x")
    assert all(colours[a] != colours[b] for a in range(27) for b in neighbours[a])
    assert colours[x] == colours[y]
    assert {colours[v] for v in terminals} == set("012345") - {colours[x]}
    target = {edge for edge in missing if set(edge) <= terminals}
    for a, b in target:
        allowed = mask(v for v in range(27) if colours[v] in (colours[a], colours[b]))
        assert reachable(edges, allowed, a) & (1 << b)
    return target


def swap_component(colours, vertices, first, second):
    swapped = list(colours)
    for v in vertices:
        assert colours[v] in (first, second)
        swapped[v] = second if colours[v] == first else first
    return "".join(swapped)


def additional_words(case, edges):
    words = dict(case.get("other_colours", {}))
    if case["pair"] == (3, 4):
        original = case["colours"]
        for pair, vertices, to_colour in [((3, 6), (3, 9), "5"), ((4, 5), (4, 8), "4")]:
            allowed = mask(v for v in range(27) if original[v] in ("3", to_colour))
            assert reachable(edges, allowed, vertices[0]) == mask(vertices)
            words[pair] = swap_component(original, vertices, "3", to_colour)
        both = swap_component(words[3, 6], (4, 8), "3", "4")
        assert edges[8] & (1 << 9) and both[8] == both[9] == "3"
    return words


def check(case):
    neighbours = graph(case)
    edges = [mask(row) for row in neighbours]
    host = (1 << 27) - 1
    boundary = set(range(7))
    assert neighbours[7] == boundary
    missing = {(a, b) for a, b in combinations(range(7), 2) if b not in neighbours[a]}
    assert missing == set(case["missing"])
    cuts = 0
    for cut in combinations(range(27), 6):
        kept = host ^ mask(cut)
        root = (kept & -kept).bit_length() - 1
        assert reachable(edges, kept, root) == kept
        cuts += 1
    assert cuts == 296010

    x, y = case["pair"]
    assert (x, y) in missing
    terminals = boundary - {x, y}
    colours = case["colours"]
    target = check_colour_scheme(neighbours, edges, (x, y), colours, missing)
    found = set()
    for path in case["paths"]:
        a, b = path[0], path[-1]
        assert len(set(path)) == len(path) and set(path[1:-1]) <= set(range(8, 27))
        assert all(t in neighbours[s] for s, t in zip(path, path[1:]))
        assert {colours[v] for v in path} == {colours[a], colours[b]}
        found.add(tuple(sorted((a, b))))
    assert found == target and len(found) == len(case["paths"])

    bags = {t: set(row) for t, row in case["bags"].items()}
    assert set(bags) == terminals
    occupied = set.union(*bags.values())
    assert len(occupied) == sum(map(len, bags.values()))
    assert 7 not in occupied and all(colours[v] != colours[x] for v in occupied)
    for a, bag in bags.items():
        assert a in bag and reachable(edges, mask(bag), a) == mask(bag)
    for a, b in combinations(bags, 2):
        assert any(neighbours[v] & bags[b] for v in bags[a])
    remaining = host ^ mask(occupied | {7})
    assert not (reachable(edges, remaining, x) & (1 << y))
    words = additional_words(case, edges)
    if words:
        apices = set(case["apex_omissions"])
        assert set(words) | {(x, y)} == {e for e in missing if apices.isdisjoint(e)}
        for pair, word in words.items():
            check_colour_scheme(neighbours, edges, pair, word, missing)
    return cuts, len(found), len(words) + 1


if __name__ == "__main__":
    for family, data in CASES.items():
        cuts, paths, pairs = check(data)
        print(f"{family}: {cuts} six-sets, {paths} paths for designated pair, rooted K5, "
              f"separated pair, {pairs} certified pair colourings: PASS")
