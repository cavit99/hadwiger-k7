"""Verify the eleven-vertex lemma for a tree component behind a seven-cut.

Run with uv run python3 active/hc7_seven_cut_tree_verify.py. Standard library only.
Boundary vertices are 0..6, the three path vertices are 7..9, and 10 is
adjacent to exactly the boundary. A bit set in a boundary edge mask is an edge.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

PAIRS = tuple(combinations(range(7), 2))
EDGE = {pair: 1 << i for i, pair in enumerate(PAIRS)}
ALL_EDGES = (1 << len(PAIRS)) - 1
ALL_VERTICES = (1 << 11) - 1
PAIR_VERTICES = tuple((1 << x) | (1 << y) for x, y in PAIRS)


def minimal_boundaries():
    """All maximal triangle-free complements, with one representative per orbit."""
    found = set()
    neighbours = [0] * 7

    def generate(index, mask):
        if index == len(PAIRS):
            if all(mask & EDGE[x, y] or neighbours[x] & neighbours[y] for x, y in PAIRS):
                found.add(ALL_EDGES ^ mask)
            return
        x, y = PAIRS[index]
        generate(index + 1, mask)
        if not neighbours[x] & neighbours[y]:
            neighbours[x] |= 1 << y
            neighbours[y] |= 1 << x
            generate(index + 1, mask | EDGE[x, y])
            neighbours[x] ^= 1 << y
            neighbours[y] ^= 1 << x

    generate(0, 0)
    print(f"Labelled minimal boundaries: {len(found)}")
    representatives = []
    while found:
        graph = min(found)
        representatives.append(graph)
        edges = [pair for pair in PAIRS if graph & EDGE[pair]]
        for order in permutations(range(7)):
            image = sum(EDGE[tuple(sorted((order[x], order[y])))] for x, y in edges)
            found.discard(image)
    return representatives


def adjacency(boundary, missing):
    adj = [0] * 11

    def add(x, y):
        adj[x] |= 1 << y
        adj[y] |= 1 << x

    for x, y in PAIRS:
        if boundary & EDGE[x, y]:
            add(x, y)
    for x in range(7):
        add(x, 10)
        for i, mask in enumerate(missing, 7):
            if not mask & (1 << x):
                add(x, i)
    add(7, 8)
    add(8, 9)
    return adj


def model(adj):
    """Find explicit bags. Failure only triggers an attempt at a different proof."""
    neighbours = [0] * (ALL_VERTICES + 1)
    connected = [False] * (ALL_VERTICES + 1)
    candidates = []
    for mask in range(1, ALL_VERTICES + 1):
        first = mask & -mask
        rest = mask ^ first
        neighbours[mask] = adj[first.bit_length() - 1] | neighbours[rest]
        if mask.bit_count() > 5:
            continue
        connected[mask] = not rest or any(
            connected[mask ^ (1 << i)] and adj[i] & (mask ^ (1 << i))
            for i in range(11) if mask & (1 << i)
        )
        if connected[mask] and (neighbours[mask] & ~mask).bit_count() >= 6:
            candidates.append(mask)
    candidates.sort(key=lambda m: (m.bit_count(), m))

    def search(pool, need, free):
        if not need:
            return ()
        for i, bag in enumerate(pool):
            if len(pool) - i < need or bag.bit_count() * need > free:
                break
            after = [b for b in pool[i + 1:] if not b & bag and b & neighbours[bag]]
            tail = search(after, need - 1, free - bag.bit_count())
            if tail is not None:
                return (bag,) + tail
        return None

    return search(candidates, 7, 11)


def verify_model(adj, bags):
    """Check connectivity by reachability and all 21 contacts directly."""
    assert len(bags) == 7
    used = 0
    for i, bag in enumerate(bags):
        assert 0 < bag <= ALL_VERTICES and not bag & used
        used |= bag
        reached = bag & -bag
        while True:
            expanded = reached
            for v in range(11):
                if reached & (1 << v):
                    expanded |= adj[v] & bag
            if expanded == reached:
                break
            reached = expanded
        assert reached == bag
        for other in bags[:i]:
            assert any(adj[v] & other for v in range(11) if bag & (1 << v))


def three_pairs(boundary, missing):
    options = [
        [i for i, pair in enumerate(PAIR_VERTICES)
         if not (boundary & (1 << i) or mask & pair)]
        for mask in missing
    ]
    for i in options[0]:
        for j in options[1]:
            if PAIR_VERTICES[i] & PAIR_VERTICES[j]:
                continue
            used = PAIR_VERTICES[i] | PAIR_VERTICES[j]
            for k in options[2]:
                if not used & PAIR_VERTICES[k]:
                    return i, j, k
    return None


def cover(base, missing, counts):
    visited = set()

    def visit(boundary):
        if boundary in visited:
            return
        visited.add(boundary)
        adj = adjacency(boundary, missing)
        bags = model(adj)
        if bags is not None:
            verify_model(adj, bags)
            counts["model"] += 1
            return
        choices = three_pairs(boundary, missing)
        if choices is None:
            raise ValueError(f"uncovered boundary {boundary}, missing masks {missing}")
        used = 0
        for i, edge in enumerate(choices):
            x, y = PAIRS[edge]
            pair = (1 << x) | (1 << y)
            assert not used & pair and not adj[x] & (1 << y)
            assert adj[7 + i] & pair == pair
            used |= pair
        counts["pairs"] += 1
        # Any supergraph which destroys this certificate contains a child.
        for edge in choices:
            visit(boundary | (1 << edge))

    visit(base)


def main():
    if not __debug__:
        raise SystemExit("Checks require assertions; do not run with -O.")
    bases = minimal_boundaries()
    counts = Counter()
    for base in bases:
        for left, right in combinations_with_replacement(range(7), 2):
            for middle in PAIR_VERTICES:
                if left == right and middle & (1 << left):
                    continue
                counts["base cases"] += 1
                cover(base, (1 << left, middle, 1 << right), counts)
    print(f"Unlabelled minimal boundaries: {len(bases)}")
    print(f"Initial boundary and attachment cases: {counts['base cases']}")
    print(f"Verified clique models: {counts['model']}")
    print(f"Verified pair allocations with all three children covered: {counts['pairs']}")
    print("PASS")


if __name__ == "__main__":
    main()
