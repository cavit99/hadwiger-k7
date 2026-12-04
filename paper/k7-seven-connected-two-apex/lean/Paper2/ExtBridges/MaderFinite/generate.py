"""Generate Lean certificates for the small-neighbourhood checks in MaderDensity.

Run with uv run python3 Paper2/ExtBridges/MaderFinite/generate.py.
The only external program is dreadnaut (nauty). Its output is used to find
representatives and permutations. Lean checks every admissible extension,
every relabelling and every minor model.
"""

from functools import lru_cache
from itertools import combinations
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent


def vertices(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length() - 1
        mask ^= lowest


def matrix(code, order):
    rows = [0] * order
    for j in range(order):
        for i in range(j):
            if code >> (9 * j + i) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return tuple(rows)


def encode(rows):
    return sum(1 << (9 * j + i) for j, row in enumerate(rows)
               for i in vertices(row & ((1 << j) - 1)))


def relabel(rows, permutation):
    return tuple(sum(1 << j for j, y in enumerate(permutation) if rows[x] >> y & 1)
                 for x in permutation)


def pack(digits):
    return sum(value << (4 * i) for i, value in enumerate(digits))


def canonicalise(order, codes):
    commands = ["-a -m c", f"n={order}"]
    for code in codes:
        rows = matrix(code, order)
        commands.append("g")
        for i, row in enumerate(rows):
            commands.append(" ".join(str(j) for j in vertices(row) if i < j) + ";")
        commands.append("x b")
    commands.append("q")
    out = subprocess.run(["dreadnaut"], input="\n".join(commands) + "\n", text=True,
                         check=True, stdout=subprocess.PIPE).stdout.splitlines()
    result = []
    for i, line in enumerate(out):
        if not line.lstrip().startswith("0 :"):
            continue
        permutation = list(map(int, out[i - 1].split()))
        assert sorted(permutation) == list(range(order))
        inverse = [permutation.index(j) for j in range(order)]
        old = matrix(codes[len(result)], order)
        result.append((encode(relabel(old, permutation)), pack(inverse)))
    assert len(result) == len(codes), (order, len(result), len(codes))
    return result


def census():
    levels = [[0]]
    layers = []
    for n in range(9):
        counts = []
        extensions = []
        for parent in levels[-1]:
            spared = [i for i, row in enumerate(matrix(parent, n)) if row.bit_count() < 3]
            masks = sorted(sum(1 << i for i in choice) for size in range(4)
                           for choice in combinations(spared, size))
            counts.append(len(masks))
            extensions.extend(parent | (m << (9 * n)) for m in masks)
        children = canonicalise(n + 1, extensions)
        level = sorted({code for code, _ in children})
        index = {code: j for j, code in enumerate(level)}
        offset = 0
        rows = []
        for parent, count in zip(levels[-1], counts, strict=True):
            rows.append((parent, [(index[code], perm) for code, perm
                                  in children[offset:offset + count]]))
            offset += count
        layers.append(rows)
        levels.append(level)
        print(f"order {n + 1}: {len(extensions)} extensions, {len(level)} representatives", flush=True)
    return levels, layers


def remove(graph, u, into=None):
    adjacent_u = graph[u]
    low = (1 << u) - 1
    result = []
    for x, neighbours in enumerate(graph):
        if x == u:
            continue
        if into is not None:
            if x == into:
                neighbours = (neighbours | adjacent_u) & ~(1 << x)
            elif neighbours & (1 << u):
                neighbours |= 1 << into
        result.append((neighbours & low) | ((neighbours >> (u + 1)) << u))
    return tuple(result)


@lru_cache(maxsize=160_000)
def minor(graph, k):
    n = len(graph)
    if n < k or sum(m.bit_count() for m in graph) < k * (k - 1):
        return None
    if n == k:
        return tuple(1 << i for i in range(n))
    for u in range(n):
        bags = minor(remove(graph, u), k)
        if bags is not None:
            return tuple((m & ((1 << u) - 1)) | ((m >> u) << (u + 1)) for m in bags)
    for v in range(n):
        for u in vertices(graph[v] & ((1 << v) - 1)):
            bags = minor(remove(graph, v, into=u), k)
            if bags is not None:
                return tuple((m & ((1 << v) - 1)) | ((m >> v) << (v + 1)) |
                             ((1 << v) if m >> u & 1 else 0) for m in bags)
    return None


def model_word(bags, n):
    labels = [15] * n
    for label, bag in enumerate(bags):
        for vertex in vertices(bag):
            assert labels[vertex] == 15
            labels[vertex] = label
    return pack(labels)


def attachment(graph, subset):
    n = len(graph)
    return tuple(row | (1 << n) | (((subset >> i) & 1) << (n + 1))
                 for i, row in enumerate(graph)) + ((1 << n) - 1, subset)


def local_rows(order, codes):
    rows = []
    for code in codes:
        comp = matrix(code, order)
        if max(map(int.bit_count, comp)) > order - 6:
            rows.append((code, None, []))
            continue
        graph = tuple(((1 << order) - 1) ^ row ^ (1 << i) for i, row in enumerate(comp))
        model = minor(graph, 6)
        if model is not None:
            rows.append((code, model_word(model, order), []))
            continue
        heavy = sum(all((row & graph[j]).bit_count() >= 4 for j in vertices(row))
                    for row in graph)
        assert heavy <= 1
        certificates = []
        for s in range(1 << order):
            if s.bit_count() <= 5 and sum((comp[i] & s).bit_count() for i in vertices(s)) <= 6:
                continue
            model = minor(attachment(graph, s), 7)
            assert model is not None, (order, code, s)
            certificates.append(model_word(model, order + 2))
        rows.append((code, None, certificates))
    return rows


def lean_list(values):
    return "[" + ", ".join(values) + "]"


def module_header(f, dependency, *, expose=False):
    f.write("module\n\npublic import Paper2.ExtBridges.MaderFinite." + dependency + "\n")
    f.write("\n" + ("@[expose] " if expose else "") +
            "public section\n\nnamespace Paper2.ExtBridges.MaderFinite\n\n")


def coverage_data(levels, layers):
    with (HERE / "Representatives.lean").open("w") as f:
        module_header(f, "Coverage", expose=True)
        f.write("/-- The candidate representatives, ordered by their binary codes. -/\n")
        f.write("def representatives : ℕ → Array ℕ\n")
        for n, codes in enumerate(levels):
            f.write(f"  | {n} => #[\n")
            for i in range(0, len(codes), 8):
                f.write("    " + ", ".join(hex(code) for code in codes[i:i + 8]))
                f.write(",\n" if i + 8 < len(codes) else "]\n")
        f.write("  | _ => #[]\n\nend Paper2.ExtBridges.MaderFinite\n")
    for n, rows in enumerate(layers):
        with (HERE / f"Level{n}.lean").open("w") as f:
            module_header(f, "Representatives")
            f.write("set_option maxRecDepth 8192\n\n")
            blocks = [rows[i:i + 8] for i in range(0, len(rows), 8)]
            for j, chunk in enumerate(blocks):
                f.write(f"def level{n}Rows{j} : List ExtensionRow := [\n")
                for i, (code, relabels) in enumerate(chunk):
                    f.write(f"  ({code}, " + lean_list(f"({b}, {hex(w)})" for b, w in relabels) + ")")
                    f.write(",\n" if i + 1 < len(chunk) else "]\n")
                f.write(f"\nset_option maxHeartbeats 0 in\n")
                f.write(f"private theorem checked{j} : checkRows {n} (representatives {n + 1}) level{n}Rows{j} = true := by\n")
                f.write("  decide\n\n")
            f.write(f"def level{n} : List ExtensionRow :=\n  " + " ++ ".join(f"level{n}Rows{j}" for j in range(len(blocks))) + "\n\n")
            f.write(f"theorem level{n}_checked : checkRows {n} (representatives {n + 1}) level{n} = true := by\n")
            lemmas = ["checkRows_append"] if len(blocks) > 1 else []
            lemmas.extend(f"checked{j}" for j in range(len(blocks)))
            if len(blocks) > 1:
                lemmas.append("Bool.and_self")
            f.write(f"  simp only [level{n}, " + ", ".join(lemmas) + "]\n\n")
            f.write(f"theorem level{n}_parents : level{n}.map Prod.fst = (representatives {n}).toList := by\n")
            f.write("  rfl\n\nend Paper2.ExtBridges.MaderFinite\n")


def local_data(levels):
    for n in (7, 8, 9):
        rows = local_rows(n, levels[n])
        with (HERE / f"Local{n}.lean").open("w") as f:
            module_header(f, "LocalChecks")
            f.write("set_option maxRecDepth 8192\n\n")
            blocks = [rows[i:i + 12] for i in range(0, len(rows), 12)]
            for j, chunk in enumerate(blocks):
                f.write(f"def local{n}Rows{j} : List LocalRow := [\n")
                for i, (code, model, certs) in enumerate(chunk):
                    opt = "none" if model is None else f"some {hex(model)}"
                    f.write(f"  ({hex(code)}, {opt}, " + lean_list(map(hex, certs)) + ")")
                    f.write(",\n" if i + 1 < len(chunk) else "]\n")
                f.write(f"\nset_option maxHeartbeats 0 in\n")
                f.write(f"private theorem checked{j} : checkLocalRows {n} local{n}Rows{j} = true := by\n")
                f.write("  decide\n\n")
            f.write(f"def local{n} : List LocalRow :=\n  " + " ++ ".join(f"local{n}Rows{j}" for j in range(len(blocks))) + "\n\n")
            f.write(f"theorem local{n}_checked : checkLocalRows {n} local{n} = true := by\n")
            f.write(f"  simp only [local{n}, checkLocalRows_append, " + ", ".join(f"checked{j}" for j in range(len(blocks))) + ", Bool.and_self]\n\n")
            f.write(f"theorem local{n}_codes : local{n}.map Prod.fst = (representatives {n}).toList := by\n")
            f.write("  rfl\n\nend Paper2.ExtBridges.MaderFinite\n")


if __name__ == "__main__":
    levels, layers = census()
    coverage_data(levels, layers)
    local_data(levels)
