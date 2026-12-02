"""Independently check a finite local recolouring certificate for flat_witness."""

from collections import Counter
from itertools import combinations
import json
from math import prod
from pathlib import Path

# Role: mate, repeated A1 root, A2 root, centre, other A1 root, other A2 root.
PATCH = ((-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0))
CENTRE = (0, 0)
REPEATED = (-1, 0)
INITIAL = dict(zip(PATCH, (1, 5, 2, 0, 3, 4)))
COLOURS = (set(range(1, 7)), {1, 2, 3, 4, 6}, {1, 2, 3, 4, 5}, {1, 2, 3, 4})
EXTENSIONS = (
    "156423", "156432", "456134", "352134", "122354",
    "152436", "132453", "132451", "256134", "452134",
)


def local_graph():
    cert = json.loads(Path(__file__).with_name("flat_witness.json").read_text())
    assert cert["periods"] == [4, 4, 0]

    def index(v):
        x, y = v
        return x % 4 + 4 * (y % 4)

    edges = set()
    # Every unit square incident with PATCH has its base in this 4x4 box.
    for x in range(-2, 2):
        for y in range(-2, 2):
            square = ((x, y), (x+1, y), (x+1, y+1), (x, y+1))
            pairs = [(0, 1), (1, 2), (2, 3), (0, 3)]
            pairs.append((1, 3) if cert["diagonals"][index((x, y))] else (0, 2))
            for i, j in pairs:
                if square[i] in PATCH or square[j] in PATCH:
                    edges.add(tuple(sorted((square[i], square[j]))))
    vertices = {v for edge in edges for v in edge}
    types = {v: cert["types"][index(v)] for v in vertices}
    return edges, types


def check():
    edges, types = local_graph()
    assert types[CENTRE] == 3 and types[REPEATED] == 2
    assert {v for v in types if tuple(sorted((CENTRE, v))) in edges} == set(PATCH) - {CENTRE}
    inside = [edge for edge in edges if all(v in PATCH for v in edge)]
    boundary = sorted(set(types) - set(PATCH))
    assert len(boundary) == 13
    assert all(INITIAL[v] in COLOURS[types[v]] for v in PATCH if v != CENTRE)
    assert all(INITIAL[x] != INITIAL[y] for x, y in inside)

    options = []
    for word in EXTENSIONS:
        colours = dict(zip(PATCH, map(int, word)))
        assert all(colours[v] in COLOURS[types[v]] for v in PATCH)
        assert all(colours[x] != colours[y] for x, y in inside)
        options.append(colours)

    # A bit remains set if the corresponding extension works at every
    # boundary vertex seen so far. Count all choices, allowing all B-B edges
    # to be absent, since this only enlarges the set of required traces.
    counts = Counter({(1 << len(options)) - 1: 1})
    sizes = []
    for v in boundary:
        neighbours = [u for u in PATCH if tuple(sorted((u, v))) in edges]
        allowed = COLOURS[types[v]] - {INITIAL[u] for u in neighbours}
        sizes.append(len(allowed))
        next_counts = Counter()
        for colour in allowed:
            mask = sum(1 << i for i, c in enumerate(options)
                       if all(c[u] != colour for u in neighbours))
            for existing, count in counts.items():
                next_counts[existing & mask] += count
        counts = next_counts

    assert not counts[0] and sum(counts.values()) == prod(sizes)
    print(f"square witness recolouring: {len(options)} extensions cover "
          f"all {sum(counts.values()):,} normalised boundary assignments "
          f"on {len(boundary)} vertices")


if __name__ == "__main__":
    check()
