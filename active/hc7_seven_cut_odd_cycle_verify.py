"""Check the 13-vertex odd-cycle attachment certificates.

Run: uv run python3 active/hc7_seven_cut_odd_cycle_verify.py
The four cases cover 13,613,670 attachments with 279 models before symmetry.
Only the standard library is required. Pass a certificate path to override
the default in active/experiments.
"""

import argparse
import json
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path

TERMINALS = range(7)
CYCLE_LENGTH = 5
ORDER = 13
BOUNDARIES = {
    "clique": tuple(combinations(range(4), 2)),
    "triangle_edge": ((0, 4), (1, 2), (1, 3), (2, 3)),
    "cycle": ((0, 3), (0, 4), (1, 2), (1, 4), (2, 3)),
    "matching": ((0, 5), (1, 4), (2, 3)),
}
PAIR_MASKS = tuple((1 << x) | (1 << y) for x, y in combinations(TERMINALS, 2))
SINGLETON_MASKS = tuple(1 << x for x in TERMINALS)


def vertices(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask ^= first


def adjacency(edges, support):
    """Use exactly the claimed support, with no other cycle-to-terminal edges."""
    graph = [0] * ORDER

    def add(a, b):
        graph[a] |= 1 << b
        graph[b] |= 1 << a

    for a, b in edges:
        add(a, b)
    for terminal in TERMINALS:
        add(terminal, 12)
    for i, required in enumerate(support):
        add(7 + i, 7 + (i + 1) % CYCLE_LENGTH)
        for terminal in vertices(required):
            add(7 + i, terminal)
    return graph


def valid_model(graph, bags):
    if len(bags) != 7:
        return False
    used = 0
    for index, bag in enumerate(bags):
        if type(bag) is not int or not 0 < bag < 1 << ORDER or used & bag:
            return False
        used |= bag
        reached = bag & -bag
        while True:
            neighbours = 0
            for v in vertices(reached):
                neighbours |= graph[v]
            expanded = reached | (neighbours & bag)
            if expanded == reached:
                break
            reached = expanded
        if reached != bag or any(not neighbours & other for other in bags[:index]):
            return False
    return True


def boundary_relabellings(edges):
    edge_set = set(edges)
    for order in permutations(TERMINALS):
        if {tuple(sorted((order[a], order[b]))) for a, b in edges} == edge_set:
            yield tuple(sum(1 << order[v] for v in vertices(mask)) for mask in range(128))


def copies(support, relabellings, cycle_maps):
    result = set()
    for mapping in relabellings:
        relabelled = tuple(mapping[mask] for mask in support)
        for order in cycle_maps:
            result.add(tuple(relabelled[i] for i in order))
    return result


def repeat_block(block, width, count):
    """Concatenate count equal bit strings, treating leading zeros as part of each."""
    result = offset = 0
    while count:
        if count & 1:
            result |= block << offset
            offset += width
        count //= 2
        if count:
            block |= block << width
            width *= 2
    return result


def incidence_bits(choices):
    """Bit j is set when attachment j has the given cycle-to-terminal edge.

    At position i the digit is the index of its missing set in choices[i].
    Position zero is the least significant digit in this mixed-radix order.
    """
    count = prod(len(options) for options in choices)
    stride = 1
    rows = []
    for options in choices:
        group_width = stride * len(options)
        ones = (1 << stride) - 1
        row = []
        for terminal in TERMINALS:
            period = sum(
                ones << (i * stride) for i, missing in enumerate(options)
                if not missing & (1 << terminal)
            )
            row.append(repeat_block(period, group_width, count // group_width))
        rows.append(row)
        stride = group_width
    return count, rows


def verify_case(name, records):
    edges = BOUNDARIES[name]
    choices = [PAIR_MASKS] * CYCLE_LENGTH
    if name == "matching":
        choices[0] = SINGLETON_MASKS
    count, incidences = incidence_bits(choices)
    uncovered = (1 << count) - 1
    boundary_maps = tuple(boundary_relabellings(edges))
    cycle_maps = []
    for direction in (-1, 1):
        for shift in range(CYCLE_LENGTH):
            order = tuple((shift + direction * i) % CYCLE_LENGTH for i in range(CYCLE_LENGTH))
            if all(choices[i] == choices[j] for i, j in enumerate(order)):
                cycle_maps.append(order)

    for support, bags in records:
        if len(support) != CYCLE_LENGTH or any(type(m) is not int or not 0 <= m < 128 for m in support):
            raise ValueError(f"Incorrect support in {name}")
        if not valid_model(adjacency(edges, support), bags):
            raise ValueError(f"Incorrect clique model in {name}")
        for image in copies(support, boundary_maps, cycle_maps):
            covered = uncovered
            for i, required in enumerate(image):
                for terminal in vertices(required):
                    covered &= incidences[i][terminal]
            uncovered ^= covered
    if uncovered:
        raise ValueError(f"{uncovered.bit_count()} attachments still uncovered in {name}")
    return count


def controls():
    complete_edges = tuple(combinations(TERMINALS, 2))
    bags = tuple(1 << v for v in TERMINALS)
    assert valid_model(adjacency(complete_edges, [0] * 5), bags)
    assert not valid_model(adjacency(complete_edges[1:], [0] * 5), bags)
    assert not valid_model(adjacency(complete_edges, [0] * 5), bags[:-1] + (bags[0],))
    assert not valid_model(adjacency(complete_edges, [0] * 5), bags[:-1] + (bags[-1] | (1 << 7),))

    # Direct indexing for unequal radix lengths catches order and presence/absence errors.
    choices = ((1, 2), (2, 4, 8), (1, 4))
    count, table = incidence_bits(choices)
    for index, reversed_digits in enumerate(product(*reversed(choices))):
        for row, holes in zip(table, reversed(reversed_digits)):
            for terminal in TERMINALS:
                recorded = bool(row[terminal] & (1 << index))
                assert recorded == (not holes & (1 << terminal))
    assert index + 1 == count


def main():
    if not __debug__:
        raise SystemExit("Controls require assertions; do not use -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).parent / "experiments" / "hc7_seven_cut_odd_cycle_models.json"
    parser.add_argument("certificates", nargs="?", type=Path, default=default)
    records = json.loads(parser.parse_args().certificates.read_text())
    if records.keys() != BOUNDARIES.keys():
        raise ValueError("Missing or unexpected boundary case")
    controls()
    total = models = 0
    for name, certificates in records.items():
        count = verify_case(name, certificates)
        total += count
        models += len(certificates)
        print(f"{name}: {count} attachments, {len(certificates)} models")
    print(f"{total} attachments, {models} models, PASS")


if __name__ == "__main__":
    main()
