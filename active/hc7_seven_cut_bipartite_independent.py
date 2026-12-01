"""Independent check of the exceptional four-cycle behind a seven-cut.

Run uv run python3 active/hc7_seven_cut_bipartite_independent.py.
Every bit in a boundary family represents one of the 2^21 labelled graphs.
"""
from itertools import combinations, product

TERMINALS = 127
PAIRS = tuple(combinations(range(7), 2))
EDGE = {pair: 1 << index for index, pair in enumerate(PAIRS)}
BOUNDARIES = 1 << len(PAIRS)
BYTE_COUNT = BOUNDARIES // 8
EVERY_GRAPH = (1 << BOUNDARIES) - 1


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def subset(values):
    return sum(1 << v for v in values)


def clique_edges(vertices):
    return sum(EDGE[p] for p in combinations(bits(vertices), 2))


def boundary_families():
    present = []
    for i in range(len(PAIRS)):
        if i < 3:
            byte = sum(1 << j for j in range(8) if j & (1 << i))
            data = bytes([byte]) * BYTE_COUNT
        else:
            run = (1 << i) // 8
            data = (bytes(run) + b'\xff' * run) * (BYTE_COUNT // (2 * run))
        present.append(int.from_bytes(data, 'little'))
    return present


PRESENT = boundary_families()


def have_edges(edges):
    result = EVERY_GRAPH
    for edge in bits(edges):
        result &= PRESENT[edge]
    return result


def lack_edges(edges):
    result = EVERY_GRAPH
    for edge in bits(edges):
        result &= EVERY_GRAPH ^ PRESENT[edge]
    return result


def low_density():
    # e(T) - minimum degree equals the largest edge count on six terminals.
    six = [clique_edges(TERMINALS ^ (1 << v)) for v in range(7)]
    allowed = bytearray(BYTE_COUNT)
    for graph in range(BOUNDARIES):
        if all((graph & mask).bit_count() <= 10 for mask in six):
            allowed[graph >> 3] |= 1 << (graph % 8)
    return int.from_bytes(allowed, 'little')


def row_types():
    # Start with four actual two-element missing sets, and canonicalize only
    # by permuting the seven terminals according to their incidences.
    masks = [subset(p) for p in PAIRS]
    opposite = [(p, q) for p in masks for q in masks if not p & q]
    patterns = set()
    for (a, c), (b, d) in product(opposite, repeat=2):
        rows = (a, b, c, d)
        columns = tuple(sorted(subset(i for i in range(4) if rows[i] & (1 << j))
                               for j in range(7)))
        patterns.add(columns)
    for columns in sorted(patterns):
        yield tuple(subset(j for j, val in enumerate(columns) if val & (1 << i))
                    for i in range(4))


def four_blocks():
    # Omit singleton blocks. These are precisely the three possible sizes
    # of nonsingleton blocks when seven vertices are split into four classes.
    pairs = [subset(p) for p in PAIRS]
    for four in combinations(range(7), 4):
        yield (subset(four),)
    for triple in combinations(range(7), 3):
        three = subset(triple)
        for pair in pairs:
            if not pair & three:
                yield three, pair
    for matching in combinations(pairs, 3):
        if (matching[0] | matching[1] | matching[2]).bit_count() == 6:
            yield matching


def realizable(groups, missing):
    choices = []
    for group in groups:
        donors = []
        for mask in range(1, 16):
            if mask in (5, 10):  # the two disconnected diagonals
                continue
            absent = TERMINALS
            for i in bits(mask):
                absent &= missing[i]
            if not absent & group:
                donors.append(mask)
        choices.append(donors)

    def disjoint(i, occupied):
        if i == len(choices):
            return True
        return any(not occupied & d and disjoint(i + 1, occupied | d) for d in choices[i])

    return disjoint(0, 0)


def host(graph, missing):
    adj = [0] * 12

    def edge(x, y):
        adj[x] |= 1 << y
        adj[y] |= 1 << x

    for i in bits(graph):
        edge(*PAIRS[i])
    for x in range(7):
        edge(x, 11)
    for i in range(4):
        edge(7 + i, 7 + (i + 1) % 4)
        for x in bits(TERMINALS ^ missing[i]):
            edge(7 + i, x)
    return adj


def model_and_support(adj):
    n = len(adj)
    limit = 1 << n
    neighbours = [0] * limit
    connected = [False] * limit
    for s in range(1, limit):
        first = s & -s
        neighbours[s] = neighbours[s ^ first] | adj[first.bit_length() - 1]
        connected[s] = s == first or any(
            connected[s ^ (1 << v)] and adj[v] & (s ^ (1 << v)) for v in bits(s))
    candidates = [s for s in range(1, limit) if connected[s] and
                  (neighbours[s] & ~s).bit_count() >= 6 and s.bit_count() <= n - 6]
    candidates.sort(key=lambda s: (s.bit_count(), s))

    def find(remaining, count, available):
        if count == 0:
            return []
        for j, s in enumerate(remaining):
            if count * s.bit_count() > available.bit_count():
                break
            next_choices = [t for t in remaining[j + 1:] if not t & s and neighbours[s] & t]
            tail = find(next_choices, count - 1, available ^ s)
            if tail is not None:
                return [s] + tail
        return None

    model = find(candidates, 7, limit - 1)
    if model is None:
        return None
    assert sum(s.bit_count() for s in model) == sum(model).bit_count()
    assert all(connected[s] for s in model)
    assert all(neighbours[x] & y for x, y in combinations(model, 2))

    # Only suppress supergraphs that preserve the chosen spanning trees and
    # all 21 selected contacts. Other labelled boundary edges are dispensable.
    needed = set()

    def record(a, b):
        if max(a, b) < 7:
            needed.add(EDGE[tuple(sorted((a, b)))])

    for s in model:
        reached = s & -s
        while reached != s:
            _, a, b = min((max(a, b) < 7, a, b) for a in bits(reached)
                          for b in bits(adj[a] & s & ~reached))
            record(a, b)
            reached |= 1 << b
    for x, y in combinations(model, 2):
        _, a, b = min((max(a, b) < 7, a, b) for a in bits(x) for b in bits(adj[a] & y))
        record(a, b)
    return sum(needed)


def main():
    assert model_and_support([127 ^ (1 << i) for i in range(7)]) == (1 << 21) - 1
    assert model_and_support([0] * 7) is None
    groups = list(four_blocks())
    assert len(groups) == 350
    possible = low_density()
    cases = residuals = models = 0
    for missing in row_types():
        cases += 1
        family = possible
        # Remove an independent triple in a corner's actual degree-seven
        # neighbourhood. Two neighbouring cycle vertices have disjoint misses.
        for i in range(4):
            touched = TERMINALS ^ missing[i]
            for tri in combinations(bits(touched), 3):
                family &= ~lack_edges(clique_edges(subset(tri)))
            for j in ((i + 1) % 4, (i - 1) % 4):
                for pair in combinations(bits(touched & missing[j]), 2):
                    family &= PRESENT[PAIRS.index(pair)]
        for blocks in groups:
            if realizable(blocks, missing):
                forbidden = sum(clique_edges(s) for s in blocks)
                family &= ~lack_edges(forbidden)
        residuals += family.bit_count()
        while family:
            graph = (family & -family).bit_length() - 1
            support = model_and_support(host(graph, missing))
            assert support is not None and graph & support == support
            family &= ~have_edges(support)
            models += 1
    print(f'PASS: {cases} column multisets, {residuals} residual labelled boundaries, '
          f'{models} checked models')


if __name__ == '__main__':
    main()
