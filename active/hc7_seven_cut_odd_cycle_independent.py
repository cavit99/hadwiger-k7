"""Independently check the seven-cut odd-cycle certificates and their coverage.

Run: uv run python3 active/hc7_seven_cut_odd_cycle_independent.py
The final line is PASS after all 13,613,670 normalized attachment patterns.
"""

from itertools import combinations, permutations
import json
from pathlib import Path
import sys


ORDER = 13
TERMINALS = tuple(range(7))
EDGES = tuple(combinations(TERMINALS, 2))
BOUNDARIES = {
    "clique": set(combinations(range(4), 2)),
    "triangle_edge": {(1, 2), (1, 3), (2, 3), (0, 4)},
    "cycle": {(0, 3), (2, 3), (1, 2), (1, 4), (0, 4)},
    "matching": {(0, 5), (1, 4), (2, 3)},
}


def vertices(mask):
    return {v for v in range(ORDER) if mask & (1 << v)}


def check_model(edges, bags):
    if len(bags) != 7 or any(b <= 0 or b >= (1 << ORDER) for b in bags):
        return False
    parts = [vertices(b) for b in bags]
    if len(set.union(*parts)) != sum(map(len, parts)):
        return False
    neighbours = [set() for _ in range(ORDER)]
    for a, b in edges:
        neighbours[a].add(b)
        neighbours[b].add(a)
    for i, part in enumerate(parts):
        todo = [min(part)]
        seen = set(todo)
        while todo:
            here = todo.pop()
            for v in (neighbours[here] & part) - seen:
                seen.add(v)
                todo.append(v)
        if seen != part:
            return False
        contact = set.union(*(neighbours[v] for v in part))
        if any(partner.isdisjoint(contact) for partner in parts[:i]):
            return False
    return True


def relabelings(boundary):
    for p in permutations(TERMINALS):
        if all(tuple(sorted((p[a], p[b]))) in boundary for a, b in boundary):
            yield [sum(1 << p[v] for v in TERMINALS if m & (1 << v)) for m in range(128)]


def supported_models(name, records):
    boundary = BOUNDARIES[name]
    backbone = boundary | {(v, 12) for v in TERMINALS}
    backbone.update((7 + i, 7 + (i + 1) % 5) for i in range(5))
    maps = list(relabelings(boundary))
    cycles = [tuple((shift + direction * i) % 5 for i in range(5))
              for shift in range(5) for direction in (-1, 1)
              if name != "matching" or shift == 0]
    supports = set()
    for required, bags in records:
        if len(required) != 5 or any(m < 0 or m >= 128 for m in required):
            raise ValueError("invalid attachment mask")
        edges = backbone | {(v, 7 + i) for i, m in enumerate(required) for v in vertices(m)}
        if not check_model(edges, bags):
            raise ValueError(f"invalid seven-bag certificate for {name}: {bags}")
        for relabel in maps:
            renamed = tuple(relabel[m] for m in required)
            for cycle in cycles:
                supports.add(tuple(renamed[i] for i in cycle))
    return sorted(supports)


def compatible_choices(supports, sizes):
    """Each bit represents a verified support, with one column per possible hole set."""
    width = (len(supports) + 7) // 8
    choices = []
    for pos, size in enumerate(sizes):
        rows = [bytearray(width) for _ in range(128)]
        for i, support in enumerate(supports):
            rows[support[pos]][i // 8] |= 1 << (i % 8)
        groups = [int.from_bytes(row, "little") for row in rows]
        column = []
        for labels in combinations(TERMINALS, size):
            holes = sum(1 << v for v in labels)
            column.append(sum(g for mask, g in enumerate(groups) if not mask & holes))
        choices.append(column)
    return choices


def covers_all(choices, possible, depth=0):
    if depth == len(choices):
        return bool(possible)
    if depth + 1 == len(choices):
        return all(possible & col for col in choices[depth])
    return all(covers_all(choices, possible & col, depth + 1) for col in choices[depth])


def main(path):
    singleton_bags = [1 << v for v in TERMINALS]
    assert check_model(set(EDGES), singleton_bags)
    assert not check_model(set(EDGES[1:]), singleton_bags)
    assert not check_model(set(EDGES), singleton_bags[:-1] + [1])
    assert not check_model(set(EDGES), [1 | (1 << 12)] + singleton_bags[1:])
    assert covers_all([[1, 2], [3]], 3)
    assert not covers_all([[1, 2], [1, 2]], 3)
    records = json.loads(path.read_text())
    if set(records) != set(BOUNDARIES):
        raise ValueError("expected all four boundary graphs")
    total = 0
    for name in BOUNDARIES:
        supports = supported_models(name, records[name])
        sizes = [1 if name == "matching" else 2, 2, 2, 2, 2]
        choices = compatible_choices(supports, sizes)
        if not covers_all(choices, (1 << len(supports)) - 1):
            raise ValueError(f"uncovered attachment for {name}")
        cases = 1
        for column in choices:
            cases *= len(column)
        print(f"{name}: {cases} assignments covered")
        total += cases
    assert total == 13_613_670
    print(f"Total assignments: {total}")
    print("PASS")


if __name__ == "__main__":
    default = Path(__file__).parent / "experiments" / "hc7_seven_cut_odd_cycle_models.json"
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else default)
