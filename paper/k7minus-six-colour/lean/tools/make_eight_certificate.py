"""Produce untrusted witnesses for the eight-vertex complement classification.

Run with `uv run python3 tools/make_eight_certificate.py` in the Lean project.
The kernel independently checks every relabelling, model and exceptional row.
"""

from itertools import combinations, permutations
from pathlib import Path


V = range(8)
EDGES = list(combinations(V, 2))
INDEX = {e: i for i, e in enumerate(EDGES)}
IDENTITY = tuple(V)


def bit(i, j):
    return 0 if i == j else 1 << INDEX[tuple(sorted((i, j)))]


def encode(perm):
    return sum(v << (3*i) for i, v in enumerate(perm))


def model(mask):
    def adjacent(i, j):
        return i != j and not (bit(i, j) & mask)

    deleted = [tuple((j,) for j in V if j != i) for i in V]
    merged = [((i, j),) + tuple((v,) for v in V if v not in (i, j))
              for i, j in EDGES if adjacent(i, j)]
    for bags in deleted + merged:
        missing = [(i, j) for i, j in combinations(range(7), 2)
                   if not any(adjacent(a, b) for a in bags[i] for b in bags[j])]
        if len(missing) <= 1:
            first = missing[0] if missing else ()
            order = first + tuple(i for i in range(7) if i not in first)
            return [set(bags[i]) for i in order]
    return []


def main():
    rows = [0]
    seen = {0: (0, IDENTITY)}
    transitions = []
    for parent in rows:
        if parent.bit_count() >= 4:
            continue
        for a in V:
            for b in V:
                child = parent | bit(a, b)
                if child not in seen:
                    row = len(rows)
                    rows.append(child)
                    edges = [e for i, e in enumerate(EDGES) if child & (1 << i)]
                    for perm in permutations(V):
                        mask = sum(bit(perm[i], perm[j]) for i, j in edges)
                        if mask not in seen:
                            inverse = tuple(perm.index(i) for i in V)
                            seen[mask] = row, inverse
                row, perm = seen[child]
                transitions.append(row | (encode(perm) << 5))

    def arr(name, typ, values, width=12):
        body = ",\n  ".join(", ".join(values[i:i+width]) for i in range(0, len(values), width))
        return f"def {name} : Array {typ} := #[\n  {body}\n]\n"

    models = [model(m) for m in rows]
    bags = ["#[" + ",".join(str(sum(1 << j for j in bag)) for bag in m) + "]" for m in models]
    content = ["import Std\n\nnamespace C21.EightData\n",
               arr("masks", "Nat", list(map(str, rows))),
               arr("weights", "Nat", [str(m.bit_count()) for m in rows]),
               arr("transitions", "Nat", list(map(str, transitions))),
               arr("models", "(Array Nat)", bags, 3), "end C21.EightData\n"]
    path = Path(__file__).resolve().parents[1] / "C21" / "EightData.lean"
    path.write_text("\n".join(content))
    print("class sizes", [sum(m.bit_count() == k for m in rows) for k in range(5)])
    print("exceptional rows", [(r, [e for i, e in enumerate(EDGES) if mask & (1 << i)])
                               for r, mask in enumerate(rows) if not models[r]])
    print("relabelled transitions", len(transitions))


if __name__ == "__main__":
    main()
