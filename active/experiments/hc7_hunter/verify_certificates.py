#!/usr/bin/env python3
"""Independent standard-library checks of the native hunter certificates."""

import argparse
from collections import deque
from itertools import combinations, permutations
from math import comb, gcd
from pathlib import Path


def graph_from(stream):
    n, m = map(int, next(stream).split())
    adj = [set() for _ in range(n)]
    for _ in range(m):
        u, v = map(int, next(stream).split())
        assert 0 <= u < n and 0 <= v < n and u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    return adj


def reachable(adj, allowed, root, omitted_edge=frozenset()):
    seen = {root}
    stack = [root]
    while stack:
        u = stack.pop()
        for v in adj[u] & allowed - seen:
            if {u, v} != omitted_edge:
                seen.add(v)
                stack.append(v)
    return seen


def proper(adj, word, k, omitted_edge=frozenset()):
    assert len(word) == len(adj) and all(0 <= c < k for c in word)
    assert all(word[u] != word[v] or {u, v} == omitted_edge
               for u, row in enumerate(adj) for v in row if u < v)


def unlocked(adj, x, y, word):
    assert y in adj[x] and len(adj[x]) <= 9 and len(adj[x] & adj[y]) <= 4
    assert word[x] == word[y] == 0
    proper(adj, word, 6, {x, y})
    allowed = {v for v, c in enumerate(word) if c in (0, 1)}
    assert y not in reachable(adj, allowed, x, {x, y})


def planar_embedding(stream, adj, header=None):
    label, *words = (next(stream) if header is None else header).split()
    assert label == "apices"
    apices = set(map(int, words))
    vertices = set(range(len(adj))) - apices
    rotation = {}
    assert len(apices) == 2
    for _ in vertices:
        v, *cyclic = map(int, next(stream).split())
        assert v in vertices and v not in rotation
        assert len(cyclic) == len(set(cyclic)) and set(cyclic) == adj[v] & vertices
        rotation[v] = {u: cyclic[i - 1] for i, u in enumerate(cyclic)}
    assert reachable(adj, vertices, min(vertices)) == vertices
    darts = {(u, v) for u, row in rotation.items() for v in row}
    edges = len(darts) // 2
    faces = 0
    while darts:
        start = next(iter(darts))
        dart = start
        while True:
            darts.remove(dart)
            u, v = dart
            dart = v, rotation[v][u]
            if dart == start:
                break
        faces += 1
    assert len(vertices) - edges + faces == 2
    return apices


def connectivity_at_least(adj, k, use_anchor=False):
    """Edmonds–Karp for every nonadjacent pair on a vertex-split graph."""
    n = len(adj)
    assert min(map(len, adj)) >= k
    template = [{} for _ in range(2 * n)]
    for u, row in enumerate(adj):
        template[2*u][2*u+1] = 1
        template[2*u+1].setdefault(2*u, 0)
        for v in row:
            template[2*u+1][2*v] = k
            template[2*v].setdefault(2*u+1, 0)
    pairs = combinations(range(n), 2)
    if use_anchor:
        # A minimal cut either avoids the anchor, or every surviving
        # component has a neighbour of the anchor.
        from itertools import chain
        anchor = min(range(n), key=lambda v: len(adj[v]))
        pairs = chain(((anchor, v) for v in range(n) if v != anchor),
                      combinations(sorted(adj[anchor]), 2))
    for u, v in pairs:
        if v in adj[u]:
            continue
        a, b = 2*u+1, 2*v
        residual = [row.copy() for row in template]
        for _ in range(k):
            queue = deque([a])
            prev = {a: None}
            while queue and b not in prev:
                x = queue.popleft()
                for y, cap in residual[x].items():
                    if cap and y not in prev:
                        prev[y] = x
                        queue.append(y)
            assert b in prev, (u, v)
            y = b
            while y != a:
                x = prev[y]
                residual[x][y] -= 1
                residual[y][x] += 1
                y = x


def fixed_edge(path):
    with path.open() as stream:
        adj = graph_from(stream)
        assert next(stream).strip() == "edge 3 20"
        word = list(map(int, next(stream).strip()))
        unlocked(adj, 3, 20, word)
        apices = planar_embedding(stream, adj)
        assert apices == {34, 35} and not stream.read()
    assert len(adj) == 36 and len(adj[3] & adj[20]) == 4
    connectivity_at_least(adj, 7)
    assert len(adj[3]) == 7
    # The following wheel and adjacent apices survive deletion of 3 and 20.
    rim = (11, 12, 18, 21, 16)
    assert all(rim[i-1] in adj[v] and 17 in adj[v] for i, v in enumerate(rim))
    assert all(set(rim) | {17} <= adj[a] for a in apices) and 34 in adj[35]
    print(f"Fixed 36-vertex edge: unlocked colour word {''.join(map(str,word))}; eligibility verified")


def colourable(adj, k):
    """Exhaust restricted-growth colour partitions in adaptive saturation order."""
    word = [-1] * len(adj)

    def search(remaining, used):
        if not remaining:
            return True
        forbidden = {v: {word[u] for u in adj[v] if word[u] >= 0} for v in remaining}
        v = max(remaining, key=lambda u: (len(forbidden[u]), len(adj[u]), -u))
        for c in range(min(k, used + 1)):
            if c in forbidden[v]:
                continue
            word[v] = c
            if search(remaining - {v}, max(used, c + 1)):
                return True
            word[v] = -1
        return False

    return search(set(range(len(adj))), 0)


def h4_certificate(path):
    with path.open() as stream:
        adj = graph_from(stream)
        assert next(stream).strip() == "centre 7"
        proper(adj, list(map(int, next(stream).strip())), 5)
        apices = planar_embedding(stream, adj)
        all_pairs = {pair for pair in combinations(sorted(adj[7]), 2)
                     if pair[0] not in adj[pair[1]]}
        positive = set()
        for line in stream:
            x, y, *masks = map(int, line.split())
            pair = (x, y)
            assert pair in all_pairs - positive and len(masks) == 5
            available = set(range(len(adj))) - {7, x, y}
            roots = sorted(adj[7] & available)
            assert all(0 < mask < 1 << len(adj) for mask in masks)
            bags = [{v for v in range(len(adj)) if mask & 1 << v} for mask in masks]
            for i, (root, bag) in enumerate(zip(roots, bags, strict=True)):
                assert root in bag <= available and reachable(adj, bag, root) == bag
                for other in bags[:i]:
                    assert not (bag & other) and any(adj[v] & other for v in bag)
            positive.add(pair)
    assert len(adj[7]) == 7 and 7 not in apices
    connectivity_at_least(adj, 7)
    assert not colourable(adj, 4)
    assert len(all_pairs) == 10 and len(positive) == 5
    # At each absent pair at most one apex survives. Four of the five bags
    # would avoid the apices, and their four roots are all adjacent to 7.
    # Those bags plus {7} would make a K5 minor of the certified planar graph.
    assert all(apices.intersection(pair) for pair in all_pairs - positive)
    print(f"H4: chi=5, connectivity=7, exact rooted K5 pairs {sorted(positive)} (5/10)")


def verify_tested(path):
    total = 0
    seen = set()
    with path.open() as stream:
        for header in stream:
            identifier, x, y, verdict = map(int, header.split())
            assert verdict == 20 and identifier not in seen
            adj = graph_from(stream)
            unlocked(adj, x, y, list(map(int, next(stream).strip())))
            seen.add(identifier)
            total += 1
    print(f"Generated 1C witnesses independently checked: {total}")


def models(path):
    total = 0
    with path.open() as stream:
        for name in stream:
            adj = graph_from(stream)
            t, *masks = map(int, next(stream).split())
            assert 5 <= t <= 7 and len(masks) == t
            used = set()
            bags = []
            for mask in masks:
                assert 0 < mask < 1 << len(adj)
                bag = {v for v in range(len(adj)) if mask & (1 << v)}
                assert not (bag & used) and reachable(adj, bag, min(bag)) == bag
                assert all(any(adj[v] & other for v in bag) for other in bags)
                bags.append(bag)
                used.update(bag)
            total += 1
    return total


def group_counts(paths):
    windows = {"J": (14, 30, 6, 7), "KT": (14, 36, 7, 9), "HC7": (19, 55, 7, 10)}
    found = 0
    for path in paths:
        before = found
        for line in path.read_text().splitlines():
            if not line.startswith("SWEEP_SUMMARY "):
                continue
            row = dict(item.split("=") for item in line.split()[1:])
            lo, hi, d_min, d_max = windows[row["hunt"]]
            total = 0
            for n in range(lo, hi+1):
                if row["family"] == "cyclic":
                    involutions = [int(n % 2 == 0)]
                elif row["family"] == "product":
                    involutions = [gcd(a, 2)*gcd(n//a, 2)-1
                                   for a in range(2, n) if a*a <= n and n % a == 0
                                   and gcd(a, n//a) > 1]
                else:
                    involutions = [n//2 + int(n % 4 == 0)] if n % 2 == 0 else []
                for singles in involutions:
                    doubles = (n-1-singles)//2
                    for d in range(d_min, d_max+1):
                        for p in range(d//2+1):
                            total += comb(doubles,p)*comb(singles,d-2*p)
            assert total == int(row["expected_raw"])
            assert int(row["raw"]) == total
            assert int(row["reps"]) == int(row["expected_reps"])
            found += 1
        assert found > before, path
    print(f"Generator-set totals independently recalculated: {found} rows")

def bags_valid(adj, masks, available, roots=None):
    bags = []
    for i, mask in enumerate(masks):
        assert 0 < mask < 1 << len(adj)
        bag = {v for v in available if mask & 1 << v}
        assert len(bag) == mask.bit_count()
        root = roots[i] if roots is not None else min(bag)
        assert root in bag and reachable(adj, bag, root) == bag
        for other in bags:
            assert not (bag & other) and any(adj[v] & other for v in bag)
        bags.append(bag)


def induced(adj, keep):
    labels = {v: i for i, v in enumerate(sorted(keep))}
    return [{labels[v] for v in adj[u] & keep} for u in sorted(keep)]


def bipartite(adj, keep):
    parity = {}
    for u in keep:
        if u in parity:
            continue
        parity[u] = 0
        stack = [u]
        while stack:
            v = stack.pop()
            for w in adj[v] & keep:
                if w in parity:
                    if parity[w] == parity[v]:
                        return False
                else:
                    parity[w] = 1 - parity[v]
                    stack.append(w)
    return True


def five_colour_obstruction(adj, apices, keep):
    a, b = sorted(apices)
    common = adj[a] & adj[b] & keep
    if not (apices <= keep and b in adj[a] and
            any(not bipartite(adj, adj[v] & common) for v in common)):
        # Without a joined odd wheel, independently exhaust colour partitions.
        return not colourable(induced(adj, keep), 5)
    return True


def graph_key(adj):
    return tuple(sum(1 << v for v in row) for row in adj)


def verify_locked(directory, adj, apices, x, y):
    from wave2_unsat import edge_lock, lrat

    quotient = [row.copy() for row in adj]
    for v in quotient[y] - {x}:
        quotient[v].add(x)
        quotient[x].add(v)
    assert colourable(induced(quotient, set(range(len(adj))) - {y}), 6)
    for graph in directory.glob(f"locked_*_{x}_{y}.graph"):
        with graph.open() as candidate:
            if graph_from(candidate) == adj:
                assert next(candidate).split() == [str(x), str(y)]
                assert planar_embedding(candidate, adj) == apices
                lrat(graph.with_suffix(""), edge_lock(adj, x, y))
                return
    raise AssertionError("missing lock proof")


def lock_samples(path):
    outcomes = []
    with path.open() as stream:
        for header in stream:
            label, family, count = header.split()
            assert label == "lock" and family in ("0", "1", "2") and count == "2"
            adj = graph_from(stream)
            apices = planar_embedding(stream, adj)
            universe = set(range(len(adj)))
            connectivity_at_least(adj, 7, use_anchor=True)
            hosts = [graph_key(adj)]
            for expected_codegree in (2, 4):
                x, y, codegree, verdict, upper, *witness = next(stream).split()
                x, y, codegree, verdict = map(int, (x, y, codegree, verdict))
                assert y in adj[x] and len(adj[x]) <= 9
                assert codegree == expected_codegree == len(adj[x] & adj[y])
                keep = universe - {x, y}
                proper(induced(adj, keep), list(map(int, upper)), 6)
                assert five_colour_obstruction(adj, apices, keep)
                if verdict == 0:
                    resolved = path.parent / f"{path.stem}_{len(outcomes)}_{codegree}.resolved"
                    if resolved.exists():
                        replay = resolved.read_text().strip()
                        verdict = 10 if replay == "locked" else 20
                        witness = [] if verdict == 10 else [replay]
                if verdict == 20:
                    assert len(witness) == 1
                    unlocked(adj, x, y, list(map(int, witness[0])))
                else:
                    assert verdict in (0, 10) and not witness
                    if verdict == 10:
                        verify_locked(path.parent, adj, apices, x, y)
                hosts.append(verdict)
            outcomes.append(tuple(hosts))
    return outcomes


def surface_samples(path):
    checked = 0
    with path.open() as stream:
        for header in stream:
            label, euler, orientable = header.split()
            assert label == "surface" and (euler, orientable) in {("-2", "1"), ("-1", "0")}
            adj = graph_from(stream)
            faces = int(next(stream))
            vertices = set(range(len(adj)))
            assert 14 <= len(adj) <= 40 and reachable(adj, vertices, 0) == vertices
            triangles, incidents = set(), {}
            links = [{u: set() for u in row} for row in adj]
            for i in range(faces):
                a, b, c = map(int, next(stream).split())
                triangle = frozenset((a, b, c))
                assert len(triangle) == 3 and triangle <= vertices and triangle not in triangles
                triangles.add(triangle)
                for v, u, w in ((a, b, c), (b, c, a), (c, a, b)):
                    links[v][u].add(w)
                    links[v][w].add(u)
                    incidents.setdefault(tuple(sorted((v, u))), []).append((i, v < u))
            assert set(incidents) == {(u, v) for u in vertices for v in adj[u] if u < v}
            assert len(adj) - len(incidents) + faces == int(euler)
            for link in links:
                assert all(len(row) == 2 for row in link.values())
                assert reachable(link, set(link), min(link)) == set(link)
            dual = [[] for _ in range(faces)]
            for (f, a), (g, b) in incidents.values():
                dual[f].append((g, a == b))
                dual[g].append((f, a == b))
            flips, stack, consistent = {0: False}, [0], True
            while stack:
                f = stack.pop()
                for g, twist in dual[f]:
                    orientation = flips[f] ^ twist
                    if g in flips:
                        consistent &= orientation == flips[g]
                    else:
                        flips[g] = orientation
                        stack.append(g)
            assert len(flips) == faces and consistent == bool(int(orientable))
            checked += 1
    return checked


def target_hit(path):
    from wave2_unsat import colouring, lrat, show_nonapex, unrooted_minor

    with path.open() as stream:
        (target,) = next(stream).split()
        adj = graph_from(stream)
        assert target in ("HC7", "KT", "J")
        if target == "HC7":
            assert not stream.read().strip()
            lrat(path.with_name(path.stem+"_colour"), colouring(adj, 6)[0])
        else:
            connectivity_at_least(adj, 6 if target == "J" else 7, use_anchor=True)
            show_nonapex(stream, adj, 1 if target == "J" else 2)
    lrat(path.with_name(path.stem+"_minor"), unrooted_minor(adj, 6 if target == "J" else 7))
    return adj


def rooted_samples(path, expected=None):
    checked = 0
    outcomes = set()
    missing = {
        1: {(p, d) for p in range(3) for d in range(3, 7)},
        2: {(0,5),(0,6),(1,5),(1,6),(2,5),(2,6),(3,4),(3,6),(4,5)},
        3: {(0,5),(0,6),(1,5),(1,6),(2,4),(2,6),(3,4),(3,6),(4,5)},
    }
    with path.open() as stream:
        while header := stream.readline():
            label, family, centre, count = header.split()
            family, centre, count = map(int, (family, centre, count))
            assert label == "rooted" and count == len(missing[family])
            adj = graph_from(stream)
            vertices = set(range(len(adj)))
            header = stream.readline()
            structure, *data = header.split()
            apices = set()
            if structure == "apices":
                apices = planar_embedding(stream, adj, header)
            elif structure == "K7":
                assert len(data) == 7
                bags_valid(adj, list(map(int, data)), vertices)
            else:
                assert structure == "hit" and len(data) == 1
                assert adj == target_hit(path.parent / (data[0]+".graph"))
            barrier = centre == 28
            if barrier:
                assert family == 1 and len(adj) == 30 and apices == {28, 29}
                connectivity_at_least(adj, 4, use_anchor=True)
                assert min(map(len, adj)) == 4
            else:
                assert centre == 7 and 20 <= len(adj) <= 40
                connectivity_at_least(adj, 7, use_anchor=True)
            roots = adj[centre]
            assert roots == set(range(7))
            assert missing[family] == {(x, y) for x, y in combinations(range(7), 2) if y not in adj[x]}
            positive = 0
            for left, right in sorted(missing[family]):
                x, y, verdict, *masks = map(int, stream.readline().split())
                assert (x, y) == (left, right) and verdict in (0, 10, 20)
                if verdict == 10:
                    positive += 1
                    assert len(masks) == 5
                    if apices and not barrier:
                        assert not apices & {x, y}
                    bags_valid(adj, masks, vertices - {centre, x, y}, sorted(roots - {x, y}))
                else:
                    assert not masks and not barrier
                    # Absence in a planar sample uses the undeleted centre and
                    # at most one surviving apex. Other sample negatives are
                    # CaDiCaL outcomes, not independently used as witnesses.
                    if verdict == 20 and apices & {x, y}:
                        assert centre not in apices
            outcomes.add((family, len(adj), positive))
            checked += 1
    if expected is not None:
        assert outcomes == expected
    return checked


def verify_proof_samples(directory):
    from wave2_unsat import colouring, edge_lock, kuratowski, lrat, unrooted_minor

    with (directory/"clique.graph").open() as stream:
        clique = graph_from(stream)
    with (directory/"multipartite.graph").open() as stream:
        multipartite = graph_from(stream)
    lrat(directory/"colour", colouring(clique, 6)[0])
    lrat(directory/"minor", unrooted_minor(multipartite, 7))
    lrat(directory/"lock", edge_lock(clique, 0, 1))
    edges = [tuple(map(int, line.split())) for line in (directory/"kuratowski.txt").read_text().splitlines()]
    assert all(y in multipartite[x] for x, y in edges)
    kuratowski(len(multipartite), edges)
    print("Colour, minor and lock LRAT and Kuratowski controls checked")


def replayed_colour(path):
    with path.open() as stream:
        adj = graph_from(stream)
        proper(adj, list(map(int, next(stream).strip())), 6)
        assert not stream.read().strip()
    return 1


def check_planar_rim_bound():
    missing = (
        {(0,5),(0,6),(1,5),(1,6),(2,5),(2,6),(3,4),(3,6),(4,5)},
        {(0,5),(0,6),(1,5),(1,6),(2,4),(2,6),(3,4),(3,6),(4,5)},
    )
    expected = ({(0,1),(0,2),(1,2)}, {(0,2),(0,3),(1,2),(1,3)})
    roots = set(range(7))
    for absent, allowed in zip(missing, expected, strict=True):
        possible = set()
        for amount in range(3):
            for removed in combinations(range(7), amount):
                keep = sorted(roots - set(removed))
                edges = set(combinations(keep, 2)) - absent
                for tail in permutations(keep[1:]):
                    rim = (keep[0], *tail)
                    consecutive = {tuple(sorted((v, rim[i-1]))) for i, v in enumerate(rim)}
                    if edges <= consecutive:
                        possible.add(removed)
                        break
        assert possible == allowed
        assert all(sum(not (set(pair) & set(apices)) for pair in absent) == 5 for apices in possible)
    print("Planar H2 and H3 neighbourhood enumeration checked")


def verify_wave2(directories, jobs):
    from concurrent.futures import ProcessPoolExecutor

    files = [path for directory in directories for path in sorted(directory.iterdir())]
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        lock_paths = [p for p in files if p.name.startswith("locks_") and p.suffix == ".txt"]
        waves = set()
        unlocked_count = unknown_count = locked_count = 0
        for samples in pool.map(lock_samples, lock_paths):
            for key, tight, broad in samples:
                assert key not in waves
                waves.add(key)
                unlocked_count += (tight == 20) + (broad == 20)
                unknown_count += (tight == 0) + (broad == 0)
                locked_count += (tight == 10) + (broad == 10)
        print(f"Wave 2 lock hosts {len(waves)}; unlocked {unlocked_count}; locked {locked_count}; open {unknown_count}")
        for kind, check in (("surfaces_", surface_samples), ("rooted_", rooted_samples), ("models_", models), ("colour_", replayed_colour)):
            paths = [p for p in files if p.name.startswith(kind) and p.suffix == ".txt"]
            total = sum(pool.map(check, paths))
            print(f"Wave 2 {kind[:-1]} certificates checked: {total}")
        hits = [p for p in files if p.name.startswith("hit_") and p.suffix == ".graph"]
        print(f"Wave 2 target hits checked: {len(list(pool.map(target_hit, hits)))}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", nargs="?", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--samples", type=Path)
    parser.add_argument("--models", type=Path)
    parser.add_argument("--sweep-logs", type=Path, nargs="+")
    parser.add_argument("--wave2", type=Path, nargs="+")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--proof-samples", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    fixed_edge(args.certificates / "fixed_edge_36_unlocked.txt")
    h4_certificate(args.certificates / "H4_certificates.txt")
    wave2_witnesses = args.certificates / "wave2_rooted_witnesses.txt"
    if wave2_witnesses.exists():
        assert rooted_samples(wave2_witnesses, {(1, 30, 12), (2, 22, 5), (3, 22, 5)}) == 3
        check_planar_rim_bound()
        print("Committed Wave 2 rooted controls checked")

    if args.samples:
        verify_tested(args.samples)
    if args.models:
        print(f"Rechecked clique minor models: {models(args.models)}")
    if args.sweep_logs:
        group_counts(args.sweep_logs)
    if args.proof_samples:
        verify_proof_samples(args.proof_samples)
    if args.wave2:
        if not wave2_witnesses.exists():
            check_planar_rim_bound()
        verify_wave2(args.wave2, args.jobs)


if __name__ == "__main__":
    main()
