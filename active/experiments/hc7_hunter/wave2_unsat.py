"""Independent DIMACS regeneration and text LRAT checking for Wave 2 hits."""

from itertools import combinations


class Formula:
    def __init__(self):
        self.variables = 0
        self.clauses = []

    def var(self):
        self.variables += 1
        return self.variables

    def add(self, *clause):
        self.clauses.append(tuple(clause))


def colouring(adj, k):
    formula = Formula()
    colours = []
    for u, row in enumerate(adj):
        variables = [formula.var() for _ in range(k)]
        colours.append(variables)
        formula.add(*variables)
        for i in range(k):
            for j in range(i):
                formula.add(-variables[i], -variables[j])
        for v in sorted(row):
            if v < u:
                for i in range(k):
                    formula.add(-variables[i], -colours[v][i])
    return formula, colours


def edge_lock(adj, x, y):
    cut = [row.copy() for row in adj]
    cut[x].remove(y)
    cut[y].remove(x)
    formula, colours = colouring(cut, 6)
    formula.add(colours[x][0])
    formula.add(colours[y][0])
    sides = [formula.var() for _ in adj]
    formula.add(-sides[x])
    formula.add(sides[y])
    for v, row in enumerate(cut):
        for u in sorted(row):
            if u < v:
                for i in range(2):
                    c, d = colours[v][i], colours[u][1-i]
                    formula.add(-c, -d, -sides[v], sides[u])
                    formula.add(-c, -d, sides[v], -sides[u])
    return formula


def unrooted_minor(adj, t):
    """Parent-rank encoding, without planar deductions."""
    n = len(adj)
    depth = n - t
    reached = {0}
    stack = [0]
    while stack:
        for u in adj[stack.pop()] - reached:
            reached.add(u)
            stack.append(u)
    formula = Formula()
    x, roots, ranks = [], [], []
    for _ in adj:
        x.append([formula.var() for _ in range(t)])
        roots.append(formula.var())
        ranks.append([formula.var() for _ in range(depth)])
    outgoing = [[] for _ in adj]
    for v, row in enumerate(adj):
        if len(reached) == n:
            formula.add(*x[v])
        for c in range(t):
            for d in range(c):
                formula.add(-x[v][c], -x[v][d])
        if depth:
            formula.add(-roots[v], -ranks[v][0])
        for i in range(1, depth):
            formula.add(-ranks[v][i], ranks[v][i-1])
        if not depth:
            continue
        for w in sorted(row):
            parent = formula.var()
            outgoing[v].append(parent)
            for c in range(t):
                formula.add(-parent, -x[v][c], x[w][c])
            formula.add(-parent, ranks[v][0])
            for i in range(depth-1):
                formula.add(-parent, -ranks[w][i], ranks[v][i+1])
            formula.add(-parent, -ranks[w][-1])
    for v in range(n):
        for c in range(t):
            formula.add(*outgoing[v], roots[v], -x[v][c])
    seen = [[0]*t for _ in adj]
    for c in range(t):
        for v in range(n):
            s = seen[v][c] = formula.var()
            variable = x[v][c]
            formula.add(-variable, s)
            if not v:
                formula.add(-s, variable)
                formula.add(-variable, roots[v])
            else:
                p = seen[v-1][c]
                formula.add(-p, s)
                formula.add(-s, p, variable)
                formula.add(-variable, p, roots[v])
                formula.add(-variable, -p, -roots[v])
            if c:
                formula.add(-s, seen[v-1][c-1]) if v else formula.add(-s)
        formula.add(seen[-1][c])
    touch = [[0]*t for _ in adj]
    for v, row in enumerate(adj):
        for c in range(1,t):
            touch[v][c] = formula.var()
            formula.add(-touch[v][c], *(x[w][c] for w in sorted(row)))
    for c, d in combinations(range(t), 2):
        clause = []
        for u, row in enumerate(adj):
            if row:
                contact = formula.var()
                formula.add(-contact, x[u][c])
                formula.add(-contact, touch[u][d])
                clause.append(contact)
        formula.add(*clause)
    return formula


def rup(clauses, conclusion, hints):
    assigned = {-lit for lit in conclusion}
    if any(-lit in assigned for lit in assigned):
        return True
    for identifier in hints:
        clause = clauses[identifier]
        if any(lit in assigned for lit in clause):
            return False
        remaining = clause - {-lit for lit in assigned}
        if not remaining:
            return True
        if len(remaining) != 1:
            return False
        assigned.update(remaining)
    return False


def lrat(prefix, formula):
    """Check RUP and RAT additions against active clauses, including deletions."""
    with prefix.with_suffix(".cnf").open() as stream:
        assert next(stream).split() == ["p", "cnf", str(formula.variables), str(len(formula.clauses))]
        for expected in formula.clauses:
            assert tuple(map(int, next(stream).split())) == (*expected, 0)
        assert not stream.read().strip()
    clauses = {i: frozenset(c) for i, c in enumerate(formula.clauses, 1)}
    next_id = len(clauses)
    empty = False
    with prefix.with_suffix(".lrat").open() as stream:
        for line in stream:
            words = line.split()
            if not words or words[0] == "c":
                continue
            identifier = int(words[0])
            if words[1] == "d":
                for old in map(int, words[2:-1]):
                    del clauses[old]
                assert words[-1] == "0"
                continue
            assert identifier > next_id
            next_id = identifier
            integers = list(map(int, words[1:]))
            zero = integers.index(0)
            conclusion, hints = integers[:zero], integers[zero+1:-1]
            assert integers[-1] == 0
            first_rat = next((i for i, h in enumerate(hints) if h < 0), len(hints))
            if first_rat == len(hints) and rup(clauses, conclusion, hints):
                pass
            else:
                assert conclusion
                pivot = conclusion[0]
                needed = {i for i, c in clauses.items() if -pivot in c}
                verified = set()
                j = first_rat
                while j < len(hints):
                    old = -hints[j]
                    assert old in needed - verified
                    verified.add(old)
                    k = j+1
                    while k < len(hints) and hints[k] > 0:
                        k += 1
                    resolvent = (set(conclusion) - {pivot}) | (clauses[old] - {-pivot})
                    assert rup(clauses, resolvent, hints[:first_rat]+hints[j+1:k])
                    j = k
                assert all(any(-lit in conclusion for lit in clauses[i] - {-pivot})
                           for i in needed - verified)
            clauses[identifier] = frozenset(conclusion)
            if not conclusion:
                empty = True
    assert empty, prefix


def kuratowski(n, edges):
    """Contract edges until the supplied subgraph gives K5 or K3,3."""
    rows = [[] for _ in range(n)]
    for x, y in edges:
        rows[x].append(y)
        rows[y].append(x)
    for bound in range(2, 5):
        for v in range(n):
            row = rows[v]
            if bound == 4 and len(row) == 3 and sum(len(rows[w]) for w in row) < 11:
                continue
            while 0 < len(row) < bound:
                choices = [u for u in row if not set(row).intersection(rows[u])]
                if not choices:
                    break
                u = min(choices, key=lambda w: len(rows[w]))
                row.remove(u)
                for w in rows[u]:
                    if w != v:
                        rows[w] = [v if a == u else a for a in rows[w]]
                        row.append(w)
                rows[u] = []
        if bound == 3 and all(len(row) != 4 for row in rows):
            break
    vertices = {v for v, row in enumerate(rows) if row}
    if len(vertices) == 5:
        assert all(set(rows[v]) == vertices - {v} for v in vertices)
    else:
        assert len(vertices) == 6
        side = set(rows[min(vertices)])
        other = vertices - side
        assert len(side) == len(other) == 3
        assert all(set(rows[v]) == other for v in side)
        assert all(set(rows[v]) == side for v in other)


def show_nonapex(stream, adj, count):
    n = len(adj)
    expected = combinations(range(n), 2) if count == 2 else ((v, v) for v in range(n))
    for x, y in expected:
        a, b, kind, *data = next(stream).split()
        assert (int(a), int(b)) == (x, y)
        keep = set(range(n)) - {x, y}
        if kind == "bound":
            assert not data and sum(len(adj[v] & keep) for v in keep) > 6*len(keep)-12
        else:
            assert len(data) == 2*int(kind)
            values = iter(map(int, data))
            edges = list(zip(values, values))
            assert len({frozenset(e) for e in edges}) == len(edges)
            assert all(u in keep and v in keep and v in adj[u] for u, v in edges)
            kuratowski(n, edges)
    assert not stream.read().strip()
