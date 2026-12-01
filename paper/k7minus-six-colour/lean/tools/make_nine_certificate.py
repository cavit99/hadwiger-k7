"""Generate the untrusted witness for the kernel-checked 21-edge case split.

Run with `uv run python3 tools/make_nine_certificate.py` from the Lean project.
Each of the 256 strings gives a prefix decision tree after eight edge decisions.
Two base64 digits encode each node, in preorder. Tokens 0..20 split on one
pair. The next 140 tokens certify a missing-edge star of size three. The
remaining tokens index a permutation of a profile from the paper.
"""

from itertools import combinations, permutations
from pathlib import Path
from string import ascii_uppercase, ascii_lowercase, digits


vertices = tuple(range(7))
pairs = tuple(combinations(vertices, 2))
all_bits = (1 << len(pairs)) - 1
alphabet = digits + ascii_uppercase + ascii_lowercase + "-_"


def mask(edges):
    return sum(1 << pairs.index(tuple(sorted(edge))) for edge in edges)


def cycle(vertices):
    return list(zip(vertices, vertices[1:] + vertices[:1]))


def permuted_profiles():
    c7 = cycle(list(range(7)))
    c43 = cycle([0, 1, 2, 3]) + cycle([4, 5, 6])
    c6 = cycle(list(range(6)))
    c33 = cycle([0, 1, 2]) + cycle([3, 4, 5])
    c52 = cycle(list(range(5))) + [(5, 6)]
    forms = [(c7, 0), (c43, 0), (c43, 4), (c6, 0), (c6, 6),
             (c33, 0), (c33, 6), (c52, 0), (c52, 5)]
    by_mask = {}
    for row, (edges, marked) in enumerate(forms):
        for perm in permutations(vertices):
            if perm[marked] == 0:
                missing = mask((perm[a], perm[b]) for a, b in edges)
                by_mask.setdefault(missing, (row, perm))
    return by_mask


profiles = permuted_profiles()
masks = tuple(profiles)
stars = [mask(edge for edge in pairs if v in edge) for v in vertices]
triples = [(v, ys, mask((v, y) for y in ys)) for v in vertices
           for ys in combinations([y for y in vertices if y != v], 3)]


def tree(missing, present, candidates):
    for star in stars:
        if (missing & star).bit_count() >= 3:
            idx = next(i for i, (_, _, m) in enumerate(triples) if missing & m == m)
            yield 21 + idx
            return
    possible = all_bits ^ present
    for i in candidates:
        if possible & ~masks[i] == 0:
            yield 21 + len(triples) + i
            return
    undecided = [j for j in range(len(pairs)) if not ((missing | present) >> j) & 1]

    def rank(j):
        count = sum((masks[i] >> j) & 1 for i in candidates)
        return -1 if count == 0 else abs(2 * count - len(candidates))

    edge = min(undecided, key=rank)
    bit = 1 << edge
    yield edge
    yield from tree(missing | bit, present, [i for i in candidates if masks[i] & bit])
    yield from tree(missing, present | bit, candidates)


def encode_fields(xs, width):
    return sum(x << (width * i) for i, x in enumerate(xs))


def array(name, elements, kind, group):
    chunks = [", ".join(elements[i:i+group]) for i in range(0, len(elements), group)]
    return f"def {name} : Array {kind} := #[\n  " + ",\n  ".join(chunks) + "\n]\n"


def main():
    data = ["import Std\n\nnamespace C21.CoverageData\n"]
    forms = [str((all_bits ^ m) | (row << 21) | (encode_fields(perm, 3) << 25))
             for m, (row, perm) in profiles.items()]
    bad = [str(m | (encode_fields((v, *ys), 3) << 21)) for v, ys, m in triples]
    data.append(array("profiles", forms, "Nat", 8))
    data.append(array("stars", bad, "Nat", 8))
    chunks = []
    node_count = 0
    for prefix in range(256):
        nodes = list(tree(prefix, 255 ^ prefix, [i for i,m in enumerate(masks) if prefix & ~m == 0]))
        node_count += len(nodes)
        encoded = "".join(alphabet[t//64] + alphabet[t%64] for t in nodes)
        chunks.append('"'+encoded+'"')
    data.append(array("trees", chunks, "String", 1))
    data.append("end C21.CoverageData\n")
    path = Path(__file__).resolve().parents[1] / "C21" / "CoverageData.lean"
    path.write_text("\n".join(data))
    print(f"{len(forms)} profiles, {len(bad)} forbidden stars, {node_count} decision-tree nodes")


if __name__ == "__main__":
    main()
