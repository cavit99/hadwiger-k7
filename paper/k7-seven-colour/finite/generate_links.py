"""Small untrusted certificate producer. Run replay_links.py to check the output."""
from itertools import combinations, product
import json


def mask_of(group):
    return sum(1 << v for v in group)


def canonical(graph):
    """Canonical relabeling by individualization and equitable refinement."""
    def search(cells):
        while True:
            masks = tuple(map(mask_of, cells))
            refined = []
            for cell in cells:
                groups = {}
                for v in cell:
                    signature = tuple((graph[v] & mask).bit_count() for mask in masks)
                    groups.setdefault(signature, []).append(v)
                refined.extend(groups[key] for key in sorted(groups))
            if len(cells) == len(refined):
                break
            cells = refined
        index = min((i for i, cell in enumerate(cells) if len(cell) > 1),
                    key=lambda i: len(cells[i]), default=None)
        if index is None:
            order = [cell[0] for cell in cells]
            return tuple(sum(1 << j for j, w in enumerate(order) if graph[v] >> w & 1)
                         for v in order)
        cell = cells[index]
        candidates = []
        earlier = []
        for v in cell:
            if any((graph[v] ^ graph[w]) & ~((1 << v) | (1 << w)) == 0 for w in earlier):
                continue  # transposing true or false twins is an automorphism
            earlier.append(v)
            split = [[v], [w for w in cell if w != v]]
            candidates.append(search(cells[:index] + split + cells[index + 1:]))
        return min(candidates)

    return search([list(range(len(graph)))])


def independent(graph, group):
    mask = mask_of(group)
    return all(graph[v] & mask == 0 for v in group)


def senders(graph):
    """Set version, using the two nonedge conditions in the proof."""
    n = [{j for j in range(9) if row >> j & 1} for row in graph]
    for b in range(9):
        if len(n[b]) != 2:
            continue
        x, y = n[b]
        if y not in n[x]:
            continue
        outside = set(range(9)) - {b} - n[b]
        for v in n[b]:
            if len(n[v]) < 3:
                continue
            c, = n[b] - {v}
            if c not in n[v]:
                break
            if not any(a not in n[d] for d in outside & n[v] for a in outside - n[v]):
                break
            if not any(j not in n[i] for i, j in combinations(outside - n[v] - n[c], 2)):
                break
        else:
            yield b


def add(g, m):
    return tuple(r | (((m >> i) & 1) << len(g)) for i, r in enumerate(g)) + (m,)


def extend(g):
    n = len(g)
    for m in range(1 << n):
        d = m.bit_count()
        if d > 4 or any(r.bit_count() + ((m >> i) & 1) > d for i, r in enumerate(g)):
            continue
        if any((not (m & mask_of(t)) and independent(g, t)) or
               (m & mask_of(t) == mask_of(t) and
                all(g[u] >> v & 1 for u, v in combinations(t, 2)))
               for t in combinations(range(n), 3)):
            continue
        h = add(g, m)
        if all((h[i] | h[j]).bit_count() <= 6 for i, j in combinations(range(n+1), 2)
               if h[i] >> j & 1):
            yield m, h


def perm(a, b):
    """Find the actual old-to-new vertex bijection, independently of canonical()."""
    p = []
    def search():
        i = len(p)
        if i == len(a):
            return tuple(p)
        for j in range(len(b)):
            if j in p or a[i].bit_count() != b[j].bit_count():
                continue
            if all((a[i] >> k & 1) == (b[j] >> z & 1) for k, z in enumerate(p)):
                p.append(j)
                if (result := search()) is not None:
                    return result
                p.pop()
        return None
    return search()


def core(edges):
    """Historical tie-break only, to reproduce the pinned Lean witnesses."""
    graph = {i: set() for i in range(6)}
    for x, y in edges:
        graph[x].add(y)
        graph[y].add(x)
    while (small := [i for i, a in graph.items() if len(a) < 2]):
        for i in small:
            for j in graph.pop(i):
                graph[j].remove(i)
    if not graph:
        return 0
    if len(graph) in (3, 4) and all(len(a) == 2 for a in graph.values()):
        return len(graph)
    if sorted(map(len, graph.values())) == [2, 2, 3, 3]:
        return 5
    if sorted(map(len, graph.values())) == [2, 2, 2, 3, 3] and all(
            len(a) != len(graph[j]) for a in graph.values() for j in a):
        return 6
    return 100


def certify(g):
    choices = list(senders(g))
    if len(choices) >= 3 and min(i.bit_count() for i in g) >= 2:
        return ["send", choices[:3]]
    tests = []
    for t in combinations(range(9), 3):
        if not independent(g, t):
            continue
        roots = sorted(set(range(9)) - set(t))
        for owners in product(*([r for r in roots if g[i] >> r & 1] for i in t)):
            bags = [[r] + [v for v, w in zip(t, owners) if r == w] for r in roots]
            missing = [(a, b) for a, b in combinations(range(6), 2)
                       if not any(g[x] >> y & 1 for x in bags[a] for y in bags[b])]
            if any(sum(i in e for e in missing) <= 1 and
                   sum(i not in e for e in missing) <= 6 for i in range(6)):
                tests.append((core(missing), len(missing), t, owners))
    if not tests:
        raise ValueError(g)
    _, _, t, owners = min(tests)
    return ["root", t, owners]


def main():
    levels, moves = [[()]], []
    for n in range(9):
        layer = [(i, m, g, canonical(g)) for i, parent in enumerate(levels[n])
                 for m, g in extend(parent)]
        levels.append(sorted({item[3] for item in layer}))
        ids = {g: i for i, g in enumerate(levels[-1])}
        moves.append([(i, m, ids[h], perm(g, h)) for i, m, g, h in layer])
    data = dict(levels=levels, moves=moves, cases=list(map(certify, levels[-1])))
    print(json.dumps(data, separators=(",", ":")))


if __name__ == "__main__":
    main()
