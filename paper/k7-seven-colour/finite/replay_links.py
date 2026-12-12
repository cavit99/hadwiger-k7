"""Standalone exhaustive replay. No generator, canonicaliser, graph package or Lean import."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json


def adjacency(rows):
    n = len(rows)
    assert all(0 <= r < 2**n for r in rows)
    return [{j for j in range(n) if row & 1 << j} for row in rows]


def valid(g):
    n = len(g)
    assert all(i not in a and all(i in g[j] for j in a) for i, a in enumerate(g))
    if any(len(a) > 4 for a in g):
        return False
    if any(len(a | g[j]) > 6 for a in g for j in a):
        return False
    return all(0 < sum(j in g[i] for i, j in combinations(q, 2)) < 6
               for q in combinations(range(n), 4))


def all_extensions(g):
    n = len(g)
    for m in range(1 << n):
        a = {i for i in range(n) if m & 1 << i}
        h = [row | ({n} if i in a else set()) for i, row in enumerate(g)] + [a]
        if all(len(row) <= len(a) for row in h) and valid(h):
            yield m, h


def check_sender(g, b):
    assert len(g[b]) == 2
    for v, c in permutations(g[b]):
        assert c in g[v]
        if len(g[v]) < 3:
            continue
        free = set(range(9)) - {b, v, c}
        assert any(i in g[v] and j not in g[v] and i not in g[j]
                   for i, j in permutations(free, 2))
        assert any(i not in g[j] for i, j in combinations(free - g[v] - g[c], 2))


def check_case(g, case):
    vertices = set(range(9))
    if case[0] == "send":
        _, picks = case
        assert min(map(len, g)) >= 2 and len(picks) == len(set(picks)) == 3
        assert set(picks) <= vertices
        for b in picks:
            check_sender(g, b)
        return "direct"
    action, triple, owners = case
    t = set(triple)
    assert action == "root" and len(triple) == len(owners) == len(t) == 3 and t <= vertices
    assert all(not g[i] & t for i in t)
    label = {v: v for v in vertices - t}
    for v, w in zip(triple, owners, strict=True):
        assert w in g[v] - t
        label[v] = w
    missing = {frozenset(p) for p in combinations(vertices - t, 2)}
    for v in vertices:
        for w in g[v]:
            missing.discard(frozenset((label[v], label[w])))
    # Delete one label. An isolated label may be given a pendant edge.
    assert any(sum(i in e for e in missing) <= 1 and
               sum(i not in e for e in missing) <= 6 for i in vertices - t)
    return "one-label"


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data = json.loads(Path(__file__).with_name("links44.json").read_text())
    levels = [[adjacency(g) for g in layer] for layer in data["levels"]]
    assert levels[0] == [[]] and len(levels) == 10 and len(data["moves"]) == 9
    for n, layer in enumerate(data["moves"]):
        children = levels[n+1]
        assert all(len(h) == n + 1 and valid(h) for h in children)
        records = {(i, m): (k, p) for i, m, k, p in layer}
        assert len(records) == len(layer)
        used = set()
        for i, g in enumerate(levels[n]):
            for m, h in all_extensions(g):
                k, p = records.pop((i, m))
                assert 0 <= k < len(children) and sorted(p) == list(range(n+1))
                assert all({p[v] for v in h[u]} == children[k][p[u]] for u in range(n+1))
                used.add(k)
        assert not records and used == set(range(len(children)))
    counts = Counter(check_case(g, c) for g, c in zip(levels[-1], data["cases"], strict=True))
    print("Representatives", list(map(len, levels)))
    print("Verified extensions", list(map(len, data["moves"])))
    print("Final certificates", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
