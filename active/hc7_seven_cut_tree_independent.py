"""Independently verify the three-vertex path lemma on eleven vertices.

Run: uv run python3 active/hc7_seven_cut_tree_independent.py
Expected: 107 boundary classes and 58,422 cases, ending in PASS.
This standard-library checker enumerates every boundary class directly.
"""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations

BOUNDARY_PAIRS = tuple(combinations(range(7), 2))
EDGE_BIT = {edge: 1 << i for i, edge in enumerate(BOUNDARY_PAIRS)}
PAIR_MASKS = tuple((1 << a) | (1 << b) for a, b in BOUNDARY_PAIRS)
TRIANGLES = tuple(
    sum(EDGE_BIT[edge] for edge in combinations(triple, 2))
    for triple in combinations(range(7), 3)
)
ALL_VERTICES = (1 << 11) - 1


def vertices(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length() - 1
        mask ^= lowest


def all_boundaries():
    """Use masks for the *nonedges* of the boundary graph."""
    relabellings = [
        [EDGE_BIT[tuple(sorted((order[a], order[b])))] for a, b in BOUNDARY_PAIRS]
        for order in permutations(range(7))
    ]
    seen = set()
    representatives = []
    maximal_classes = maximal_labelled = 0
    for complement in range(1 << len(BOUNDARY_PAIRS)):
        if complement in seen or any(complement & t == t for t in TRIANGLES):
            continue
        edges = tuple(vertices(complement))
        orbit = {sum(row[i] for i in edges) for row in relabellings}
        seen.update(orbit)
        representatives.append(complement)
        addable = (edge for edge in EDGE_BIT.values() if not complement & edge)
        if all(any((complement | edge) & t == t for t in TRIANGLES) for edge in addable):
            maximal_classes += 1
            maximal_labelled += len(orbit)
    return representatives, len(seen), maximal_classes, maximal_labelled


def has_three_pairs(complement, missing):
    available = [PAIR_MASKS[i] for i in vertices(complement)]

    def choose(position, used):
        if position == 3:
            return True
        forbidden = missing[position] | used
        return any(
            choose(position + 1, used | pair)
            for pair in available if not pair & forbidden
        )

    return choose(0, 0)


def host(complement, missing):
    adjacency = [0] * 11

    def add(a, b):
        adjacency[a] |= 1 << b
        adjacency[b] |= 1 << a

    for i, (a, b) in enumerate(BOUNDARY_PAIRS):
        if not complement & (1 << i):
            add(a, b)
    for terminal in range(7):
        add(terminal, 10)
        for position, holes in enumerate(missing):
            if not holes & (1 << terminal):
                add(terminal, 7 + position)
    add(7, 8)
    add(8, 9)
    return adjacency


@cache
def partitions_without_singletons(mask, number):
    if number == 1:
        return ((mask,),) if mask.bit_count() >= 2 else ()
    first = mask & -mask
    others = mask ^ first
    largest = mask.bit_count() - 2 * (number - 1)
    partitions = []
    for size in range(2, largest + 1):
        for extra in combinations(vertices(others), size - 1):
            bag = first + sum(1 << i for i in extra)
            for remaining in partitions_without_singletons(mask ^ bag, number - 1):
                partitions.append((bag,) + remaining)
    return tuple(partitions)


def has_spanning_model(adjacency):
    # A spanning seven-bag model on eleven vertices has 3..6 singleton bags.
    # Choose those first. Enumerate every partition of the remaining vertices.
    @cache
    def neighbours(mask):
        result = 0
        for v in vertices(mask):
            result |= adjacency[v]
        return result

    @cache
    def connected(mask):
        reached = mask & -mask
        while True:
            expanded = reached | (mask & neighbours(reached))
            if expanded == reached:
                return reached == mask
            reached = expanded

    def singleton_cliques(free, number, chosen):
        if number == 0:
            yield chosen
            return
        while free.bit_count() >= number:
            first = free & -free
            free ^= first
            adjacent = free & adjacency[first.bit_length() - 1]
            yield from singleton_cliques(adjacent, number - 1, chosen | first)

    for number in (6, 5, 4, 3):
        for singles in singleton_cliques(ALL_VERTICES, number, 0):
            rest = ALL_VERTICES ^ singles
            for bags in partitions_without_singletons(rest, 7 - number):
                if not all(neighbours(b) & singles == singles and connected(b) for b in bags):
                    continue
                if all(neighbours(a) & b for a, b in combinations(bags, 2)):
                    return True
    return False


def controls():
    complete = [ALL_VERTICES ^ (1 << v) for v in range(11)]
    assert has_spanning_model(complete)

    # A K6 with a path hanging from one vertex has no K7 minor.
    clique_and_path = []
    for vertex in range(11):
        neighbours = [
            other for other in range(11) if other != vertex
            and (max(vertex, other) < 6 or abs(vertex - other) == 1)
        ]
        clique_and_path.append(sum(1 << other for other in neighbours))
    assert not has_spanning_model(clique_and_path)

    missing = (1 << 6, (1 << 2) | (1 << 3), 1 << 6)
    matching = EDGE_BIT[0, 1] | EDGE_BIT[2, 3] | EDGE_BIT[4, 5]
    assert has_three_pairs(matching, missing)
    assert not has_three_pairs(0, missing)


def main():
    if not __debug__:
        raise SystemExit("The known-answer controls require assertions; do not use -O.")
    controls()
    boundaries, labelled, maximal, labelled_maximal = all_boundaries()
    print(f"Triangle-free complements: {len(boundaries)} unlabelled, {labelled} labelled")
    print(f"Maximal triangle-free complements: {maximal} unlabelled, {labelled_maximal} labelled")
    cases = matches = models = 0
    for complement in boundaries:
        for left, right in combinations_with_replacement(range(7), 2):
            for middle in PAIR_MASKS:
                missing = (1 << left, middle, 1 << right)
                if missing[0] & missing[1] & missing[2]:
                    continue
                cases += 1
                if has_three_pairs(complement, missing):
                    matches += 1
                elif has_spanning_model(host(complement, missing)):
                    models += 1
                else:
                    raise ValueError(f"Uncovered case: {complement}, {missing}")
    print(f"Cases: {cases}, pair allocations: {matches}, clique models: {models}")
    print("PASS")


if __name__ == "__main__":
    main()
