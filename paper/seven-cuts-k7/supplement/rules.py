"""Exact two-family SAT sieve and boundary statistics."""
from itertools import combinations_with_replacement
import gzip
from collections import Counter
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = 127
VERTICES = tuple(1 << i for i in range(7))
EDGE = tuple(VERTICES[i] | VERTICES[j] for j in range(1, 7) for i in range(j))
EDGE_BIT = {e: 1 << i for i, e in enumerate(EDGE)}
FOURS = tuple(s for s in range(128) if s.bit_count() == 4)
WORDS = [()]
for _ in VERTICES:
    WORDS = [w + (j,) for w in WORDS for j in range(min(6, 1 + len(set(w))))]
assert Counter(map(lambda w: len(set(w)), WORDS)) == {1: 1, 2: 63, 3: 301, 4: 350, 5: 140, 6: 21}


def blocks(word):
    return tuple(sum(v for v, c in zip(VERTICES, word) if c == i) for i in sorted(set(word)))


PARTS = tuple(map(blocks, WORDS))
SAME = tuple(sum(EDGE_BIT[e] for e in EDGE if any(e & b == e for b in p)) for p in PARTS)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


class FamilySAT:
    def __init__(self, graph):
        self.graph = graph
        self.stable = tuple(not any(graph & EDGE_BIT[e] and e & s == e for e in EDGE)
                            for s in range(128))
        self.entries = [i for i, same in enumerate(SAME) if not same & graph]
        self.part = [PARTS[i] for i in self.entries]
        self.same = [SAME[i] for i in self.entries]
        self.words = [WORDS[i] for i in self.entries]
        self.membership = [{}, {}]
        self.nvars = 0
        self.cnf = []
        self.eq = {}
        for families in self.membership:
            for p in self.part:
                families[p] = self.variable()
            self.add([families[p] for p in self.part if len(p) <= 5])
            for u in range(1, 128):
                if self.stable[u]:
                    self.add([families[p] for p in self.part if u in p])
        for p in self.part:
            self.add([-f[p] for f in self.membership])
        for p in self.part:
            self.spare(p)

    def variable(self):
        self.nvars += 1
        return self.nvars

    def add(self, clause):
        self.cnf.append(tuple(clause))

    def support(self, equal=0, different=0):
        key = equal, different
        if key not in self.eq:
            self.eq[key] = tuple(p for p, same in zip(self.part, self.same)
                                 if same & equal == equal and not same & different)
        return self.eq[key]

    def spare(self, p):
        k = len(p)
        if k == 6:
            return
        splits = []
        repeated = [b for b in p if b.bit_count() >= 2]
        for block in repeated:
            anchor = block & -block
            rest = block ^ anchor
            subset = rest
            while subset:
                splits.append(tuple(sorted((set(p) - {block}) | {block ^ subset, subset},
                                           key=lambda s: s & -s)))
                subset = (subset - 1) & rest
        # Checking the largest allowed subsets implies the smaller requests.
        # Including splits of all repeated blocks produces a strictly weaker (sound) clause.
        for chosen in combinations(repeated, min(len(repeated), 6 - k)):
            same = sum(EDGE_BIT[e] for group in chosen for e in EDGE if e & group == e)
            support = self.support(equal=same)
            for source, target in (self.membership, self.membership[::-1]):
                self.add([-source[p]] + [source[q] for q in splits] + [target[q] for q in support])


from functools import lru_cache
from collections import defaultdict
from pysat.solvers import Solver

def subsets(s):
    original = s
    yield 0
    while s:
        yield s
        s = (s - 1) & original

@lru_cache(None)
def supports(a, b):
    # Each proper colouring of the retained side has six named classes after
    # padding. Pick ordered, distinct colours for the adjacent hubs. Reading
    # their intersections with the hub neighbourhoods gives exactly the sets
    # of incident labels that have to be contracted into the respective hubs.
    table = defaultdict(int)
    for k, p in enumerate(PARTS):
        colours = p + (0,) * (6 - len(p))
        for i, x in enumerate(colours):
            for j, y in enumerate(colours):
                if i != j:
                    table[x & a, y & b] |= 1 << k
    return [(x, y, table[x, y]) for x in subsets(a) for y in subsets(b & ~x)]

def attachments(sat):
    legal = sum(1 << k for k in sat.entries)
    options = {}
    for w in FOURS:
        if not any(sat.stable[i] and sat.stable[w ^ i] for i in subsets(w)):
            continue
        d = T ^ w
        choices = [[], []]
        for i in subsets(w):
            if not i & (w & -w):  # flip symmetry
                continue
            requests = {mask & legal for x, y, mask in supports(d | i, T ^ i)
                        if sat.stable[x] and sat.stable[y]}
            if 0 in requests:
                continue
            selectors = [sat.variable(), sat.variable()]
            options[d, i] = selectors
            for side, selector in enumerate(selectors):
                choices[side].append(selector)
            # A witness to a smaller support also meets every superset.
            kept = []
            for mask in sorted(requests, key=lambda m: (m.bit_count(), m)):
                if any(m & mask == m for m in kept):
                    continue
                kept.append(mask)
                parts = [PARTS[v.bit_length() - 1] for v in bits(mask)]
                for side, selector in enumerate(selectors):
                    sat.add([-selector] + [sat.membership[1 - side][p] for p in parts])
        for group in choices:
            sat.add(group)
    return options

@lru_cache(None)
def clique(s):
    return sum(EDGE_BIT[e] for e in EDGE if e & s == e)

def sizes(p):
    return sorted(b.bit_count() for b in p)

def together(pattern, group):
    return any(b & group == group for b in pattern)

def canonical(blocks):
    return tuple(sorted((b for b in blocks if b), key=lambda b: b & -b))

def pairings(colours):
    if not colours:
        yield ()
        return
    a = colours[0]
    for j, b in enumerate(colours[1:], 1):
        for rest in pairings(colours[1:j] + colours[j+1:]):
            yield ((min(a, b), max(a, b)),) + rest

def components(s, graph):
    blocks = list(bits(s))
    for e in EDGE:
        if graph & EDGE_BIT[e]:
            merged = sum(b for b in blocks if b & e)
            blocks = [b for b in blocks if not b & e] + [merged]
    return canonical(blocks)

@lru_cache(None)
def options(a, b, base):
    # A terminal forest for each family of bicoloured components, retaining
    # all original edges on the labels.
    s = a | b
    if not s: return [(0,((),))]
    assert 1 <= s.bit_count() <= 6 and not (clique(a) | clique(b)) & base
    result = []
    for extra in subsets(clique(s) & ~base):
        tree = base | extra
        if extra.bit_count() >= len(components(s,base)):
            continue
        parts = components(s, tree)
        if len(parts)+extra.bit_count()!=len(components(s,base)): continue
        # Flip any union of components. Complementing that union just swaps
        # the two colour names, so the first component can stay unflipped.
        flips = set()
        for select in product((False, True), repeat=len(parts) - 1):
            m = sum(v for v, using in zip(parts[1:], select) if using)
            flips.add(canonical(((a & ~m) | (b & m), (b & ~m) | (a & m))))
        result.append((extra, tuple(sorted(flips))))
    return result

@lru_cache(None)
def contractions(extra):
    # All quotients obtained by contracting any subset of the added forest.
    return tuple((sum(clique(b) for b in components(T, h)), extra & ~h)
                 for h in subsets(extra))

def paired_colours(sat):
    projected = {}
    for p in sat.part:
        six = p + (0,) * (6 - len(p))
        for pairs in sorted({tuple(sorted(d)) for d in pairings(six)}):
            if max((a | b).bit_count() for a, b in pairs) > 6:
                continue
            choices = [[], []]
            local = [options(a, b, sat.graph & clique(a | b)) for a, b in pairs]
            for pick in product(*local):
                extra = sum(g for g, _ in pick)
                outcomes = [canonical(sum(blocks, ())) for blocks in
                            product(*(flips for _, flips in pick))]
                assert p in outcomes
                for side in range(2):
                    here, other = sat.membership[side], sat.membership[1-side]
                    # Reuse just the consequences on the opposite family.
                    if (side, extra) not in projected:
                        flag = projected[side, extra] = sat.variable()
                        for equal, diff in contractions(extra):
                            if equal & sat.graph:
                                continue
                            assert not equal & diff
                            sat.add([-flag] + [other[q] for q in sat.support(equal, diff)])
                    option = sat.variable()
                    choices[side].append(option)
                    sat.add([-option, projected[side, extra]])
                    for q in outcomes:
                        if q != p:
                            sat.add([-option, here[q]])
            for family, opts in zip(sat.membership, choices):
                sat.add([-family[p]] + opts)

def unique_neighbour(s):
    """If y sees just x of the other triple V, some label of V-x splits."""
    for p in s.part:
        if sizes(p) != [1, 3, 3]:
            continue
        m, n, y = sorted(p, key=int.bit_count, reverse=True)
        for u, v in ((m, n), (n, m)):
            near = [x for x in bits(v) if not s.stable[x | y]]
            if len(near) == 1:
                for a in s.membership:
                    s.add([-a[p], *(a[canonical((u, y, r, v ^ r))]
                                    for r in bits(v ^ near[0]))])

def two_pairs_no_rainbow(s):
    """Strengthened One-Edge Trade (no rainbow hypothesis).

    If A owns U/P/Q where W=P|Q has unique edge, z in Q sees P, t in Q misses P
    (so V=P|t is stable), then either:
      - A owns U/Q/p/q (P splits), or
      - A owns U/V/z (C and R anticomplete, or M misses P), or
      - (i) and (ii) hold, and either (trade + (iii) for some d in P) or (B owns U/V/z).
    """
    for p in s.part:
        if sizes(p) != [2, 2, 3]:
            continue
        u, m, n = sorted(p, key=int.bit_count, reverse=True)
        rainbow = canonical((u, *bits(m | n)))
        for a, b in (s.membership, s.membership[::-1]):
            possible, forced = [], []
            for v, w in ((m, n), (n, m)):
                split = a[canonical((u, w, *bits(v)))]
                possible.append(split)
                if all(not s.stable[v | i] for i in bits(w)):
                    s.add([-a[p], split])
                    forced.append(split)
            s.add([-a[p], *possible])
            if len(forced) == 2:
                s.add([-a[p], a[rainbow]])

            if (clique(m | n) & s.graph).bit_count() != 1:
                continue
            for pair, q in ((m, n), (n, m)):
                z, t = sorted(bits(q), key=lambda i: s.stable[pair | i])
                assert s.stable[pair | t] and not s.stable[pair | z]
                p_splits = a[canonical((u, q, *bits(pair)))]
                a_merges = a[canonical((u, pair | t, z))]
                chosen = s.variable()
                s.add([-a[p], p_splits, a_merges, chosen])
                patterns = ((pair, z, t), (pair, q))
                for rest in patterns:
                    for parts in [(u,), *((i, u ^ i) for i in bits(u))]:
                        s.add([-chosen, a[canonical((*parts, *rest))]])
                s.add([-chosen, *(b[canonical((*bits(u), *rest))] for rest in patterns)])
                outcomes = []
                for d in bits(pair):
                    arm = s.variable()
                    outcomes.append(arm)
                    s.add([-arm, a[canonical((u, d, (pair ^ d) | t, z))]])
                    s.add([-arm, *(b[r] for r in s.part if u in r and together(r, d | t))])
                s.add([-chosen, *outcomes, b[canonical((u, pair | t, z))]])

def rev_enhanced(s):
    """Reversible triple split including the stable-end branch (W' = P|z stable, zt an edge)."""
    for p in s.part:
        if sizes(p) != [1, 3, 3]:
            continue
        x, y, z = sorted(p, key=int.bit_count, reverse=True)
        for u, v in [(x, y), (y, x)]:
            for a, b in (s.membership, s.membership[::-1]):
                hands = []
                for t in bits(v):
                    P = v ^ t
                    if s.stable[P | z]:
                        assert not s.stable[z | t]
                        w_prime = P | z
                        r = s.variable()
                        hands.append(r)
                        s.add([-r, a[canonical((u, P, z, t))]])
                        opts = []
                        # r_comp = 1: B owns U / W' / t
                        c1 = s.variable()
                        opts.append(c1)
                        s.add([-c1, b[canonical((u, w_prime, t))]])
                        # r_comp = 2: U = D + {d}
                        for d in bits(u):
                            D = u ^ d
                            c2 = s.variable()
                            opts.append(c2)
                            s.add([-c2, a[canonical((D, d, P, z, t))]])
                            s.add([-c2, a[canonical((D, d, v, z))]])
                            b_opts = [
                                b[q] for q in s.part
                                if w_prime in q
                                and any((blk & D) == D for blk in q)
                                and not any((blk & w_prime) and (blk & t) for blk in q)
                            ]
                            s.add([-c2] + b_opts)
                        # r_comp = 3, branch (a): some path X fails to separate S_u
                        c3a = s.variable()
                        opts.append(c3a)
                        for d in bits(u):
                            D = u ^ d
                            s.add([-c3a, a[canonical((D, d, P, z, t))]])
                            s.add([-c3a, a[canonical((D, d, v, z))]])
                        b_pair_opts = [
                            b[q] for q in s.part
                            if w_prime in q
                            and any((blk & u).bit_count() >= 2 for blk in q)
                            and not any((blk & w_prime) and (blk & t) for blk in q)
                        ]
                        s.add([-c3a] + b_pair_opts)
                        # r_comp = 3, branch (b): Interval Lemma gives rainbow on U with P/z/t and V/z
                        c3b = s.variable()
                        opts.append(c3b)
                        for d in bits(u):
                            D = u ^ d
                            s.add([-c3b, a[canonical((D, d, P, z, t))]])
                            s.add([-c3b, a[canonical((D, d, v, z))]])
                        s.add([-c3b, a[canonical((*bits(u), P, z, t))]])
                        s.add([-c3b, a[canonical((*bits(u), v, z))]])
                        b_any_w = [
                            b[q] for q in s.part
                            if w_prime in q
                            and not any((blk & w_prime) and (blk & t) for blk in q)
                        ]
                        s.add([-c3b] + b_any_w)
                        s.add([-r] + opts)
                    elif s.stable[z | t]:
                        r = s.variable()
                        hands.append(r)
                        s.add([-r, a[canonical((u, P, z, t))]])
                        for d in bits(u):
                            for rest in [(v, z), (P, z, t)]:
                                s.add([-r, a[canonical((u ^ d, d, *rest))]])
                        double = canonical((u, P, z | t))
                        s.add([-r, -a[double], a[canonical((v, z, *bits(u)))]])
                for t in bits(v):
                    s.add([-a[p], *hands, a[canonical((u, v ^ t, t, z))]])
def add_patterns(sat):
    for w in FOURS:
        u = T ^ w
        if not sat.stable[u]:
            continue
        all_four = canonical((u, *bits(w)))
        for xy in EDGE:
            if xy & w != xy or not sat.stable[xy]:
                continue
            z, t = bits(w ^ xy)
            if any(sat.stable[xy | v] for v in (z, t)):
                continue
            if sat.stable[z | t]:
                continue
            p = canonical((u, xy, z, t))
            for side in sat.membership:
                sat.add([-side[p], side[all_four]])


def add_ordering(sat):
    """Section 4 (Lemma lem:ordering). Variables only select a feasible split or full freedom."""
    for w in FOURS:
        u = T ^ w
        if not sat.stable[u]:
            continue
        all_four = canonical((u, *bits(w)))
        for xy in EDGE:
            if xy & w != xy or not sat.stable[xy] or not sat.stable[xy ^ w]:
                continue
            z, t = bits(w ^ xy)
            if sat.stable[z | xy] or sat.stable[t | xy]:
                continue
            p = canonical((u, xy, z, t))
            for a, b in (sat.membership, sat.membership[::-1]):
                guard = [-a[p], a[all_four]]
                if not any(i != j and sat.stable[z | i] and sat.stable[t | j]
                           for i in bits(u) for j in bits(u)):
                    sat.add(guard)
                    continue
                splits = []
                for e in bits(u):
                    d = u ^ e
                    for i, j in ((z, t), (t, z)):
                        if not sat.stable[d | i] or not sat.stable[e | j]:
                            continue
                        var = sat.variable()
                        splits.append(var)
                        sat.add([-var, a[canonical((d, e, xy, z, t))]])
                        for pair in (
                            ((d | i, j, xy, e), (d | i, j, xy | e)),
                            ((d, i, xy, e | j), (d | xy, i, e | j)),
                        ):
                            sat.add([-var] + [b[canonical(q)] for q in pair if canonical(q) in b])
                # No split selected. All five partitions on U are available.
                sat.add(guard + splits + [a[canonical((xy, z, t, *bits(u)))]])
                for e in bits(u):
                    sat.add(guard + splits + [a[canonical((u ^ e, e, xy, z, t))]])
                for i in (z, t):
                    options = [b[q] for q in sat.part if any(v & xy == xy for v in q)
                               and not any((v & xy and v & (z | t)) or (v & z and v & t)
                                           for v in q)
                               and any(v & i and v & u for v in q)]
                    sat.add(guard + splits + options)


def attach(edge_set, d, a, hub):
    w = T ^ d
    edge_set.add(hub | (hub << 1))
    edge_set.update(v | hub for v in bits(d | a))
    edge_set.update(v | (hub << 1) for v in bits(d | (w ^ a)))

def replay(g, x, y, bags):
    edges = {e for e in EDGE if EDGE_BIT[e] & g}
    attach(edges, *x, 128)
    if y[0]:
        attach(edges, *y, 512)
    assert sum(bags) == (2047 if y[0] else 511)
    assert all(bags) and all(not u & v for u, v in combinations(bags, 2))
    nb = defaultdict(int)
    for edge in edges:
        u, v = bits(edge)
        nb[u] |= v
        nb[v] |= u
    for i, bag in enumerate(bags):
        seen = fringe = bag & -bag
        neighbours = 0
        while fringe:
            for v in bits(fringe):
                neighbours |= nb[v]
            fringe = neighbours & bag & ~seen
            seen |= fringe
        assert seen == bag and all(neighbours & other for other in bags[:i])

def exclusions(s,opts,generate):
    file=HERE/'proofs'/(str(s.graph)+'.models')
    def add(x,y,bags):
        replay(s.graph,x,y,bags)
        for a,b in sorted({(x,y),(y,x)}):
            s.add([-opts[a][0],-opts[b][1]])
    if generate and not file.exists():
        import ctypes
        find=ctypes.CDLL('./models.so').find_model
        with file.with_suffix('.tmp').open('w') as out:
            for x,y in combinations_with_replacement(sorted(opts),2):
                buf=(ctypes.c_uint*7)()
                if find(s.graph,*x,*y,buf):
                    add(x,y,list(buf))
                    print(*x,*y,*buf,file=out)
        file.with_suffix('.tmp').replace(file)
    else:
        for line in file.read_text().splitlines():
            a,b,c,d,*bags=map(int,line.split())
            assert len(bags)==7
            add((a,b),(c,d),bags)
