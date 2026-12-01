"""Regenerate the odd-cycle certificate JSON at a supplied output path.

Run: uv run python3 active/hc7_seven_cut_odd_cycle_generate.py output.json
The accompanying verifier rechecks the saved data without running this search.
"""

import argparse
import json
from pathlib import Path

from hc7_seven_cut_odd_cycle_verify import (
    BOUNDARIES, CYCLE_LENGTH, ORDER, PAIR_MASKS, SINGLETON_MASKS, TERMINALS,
    adjacency, boundary_relabellings, copies, incidence_bits, valid_model, vertices,
)


def find_model(graph):
    full = (1 << ORDER) - 1
    neighbours = [0] * (full + 1)
    connected = [False] * (full + 1)
    candidates = []
    for bag in range(1, full + 1):
        first = bag & -bag
        rest = bag ^ first
        neighbours[bag] = neighbours[rest] | graph[first.bit_length() - 1]
        if bag.bit_count() > ORDER - 6:
            continue
        connected[bag] = not rest or any(
            connected[bag ^ (1 << v)] and graph[v] & (bag ^ (1 << v))
            for v in vertices(bag)
        )
        if connected[bag] and (neighbours[bag] & ~bag).bit_count() >= 6:
            candidates.append(bag)
    candidates.sort(key=lambda bag: (bag.bit_count(), bag))

    def search(pool, need, free):
        if not need:
            return []
        for i, bag in enumerate(pool):
            if len(pool) - i < need or need * bag.bit_count() > free:
                break
            rest = [other for other in pool[i + 1:] if not bag & other and neighbours[bag] & other]
            suffix = search(rest, need - 1, free - bag.bit_count())
            if suffix is not None:
                return [bag] + suffix
        return None

    return search(candidates, 7, ORDER)


def generate(name):
    edges = BOUNDARIES[name]
    choices = [PAIR_MASKS] * CYCLE_LENGTH
    if name == "matching":
        choices[0] = SINGLETON_MASKS
    count, incidences = incidence_bits(choices)
    remaining = (1 << count) - 1
    mappings = tuple(boundary_relabellings(edges))
    cycle_orders = []
    for direction in (-1, 1):
        for start in range(CYCLE_LENGTH):
            order = tuple((start + direction * i) % CYCLE_LENGTH for i in range(CYCLE_LENGTH))
            if all(choices[i] == choices[j] for i, j in enumerate(order)):
                cycle_orders.append(order)
    records = []
    while remaining:
        index = (remaining & -remaining).bit_length() - 1
        support = []
        for options in choices:
            index, digit = divmod(index, len(options))
            support.append(127 ^ options[digit])
        bags = find_model(adjacency(edges, support))
        if bags is None:
            raise ValueError(f"No model for {name}, {support}")

        # Delete an incidence whenever the same seven bags still suffice.
        for i in range(CYCLE_LENGTH):
            for terminal in TERMINALS:
                edge = 1 << terminal
                if support[i] & edge:
                    support[i] ^= edge
                    if not valid_model(adjacency(edges, support), bags):
                        support[i] |= edge
        if not valid_model(adjacency(edges, support), bags):
            raise ValueError(f"Invalid support for {name}, {support}")
        records.append([support, bags])
        for image in copies(support, mappings, cycle_orders):
            covered = remaining
            for i, required in enumerate(image):
                for terminal in vertices(required):
                    covered &= incidences[i][terminal]
            remaining ^= covered
    print(f"{name}: {len(records)} models")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    destination = parser.parse_args().output
    cases = []
    for name in BOUNDARIES:
        records = generate(name)
        lines = ["    " + json.dumps(record, separators=(",", ":")) for record in records]
        cases.append('  "' + name + '": [\n' + ",\n".join(lines) + "\n  ]")
    destination.write_text("{\n" + ",\n".join(cases) + "\n}\n")


if __name__ == "__main__":
    main()
