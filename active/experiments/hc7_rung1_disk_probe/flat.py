"""Exact SAT for marked torus triangulations and verification of flat witnesses."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
import subprocess

import networkx as nx
from pysat.formula import IDPool
from pysat.solvers import Cadical195

from neighbourhoods import RIM, degree_clauses, neighbour_edges, reject

# Clockwise corners of a square. Choice 0 joins corners 0 and 2.
CORNERS = ((0, 0), (1, 0), (1, 1), (0, 1))
# Cyclic order of potential neighbours in the plane.
RAYS = ((1, 0), (1, 1), (0, 1), (-1, 1),
        (-1, 0), (-1, -1), (0, -1), (1, -1))


class Torus:
    """Quotient by the translations (width,0) and (shear,height)."""

    def __init__(self, width, height, shear=0):
        self.width = width
        self.height = height
        self.shear = shear
        self.order = width * height

    def vertex(self, x, y):
        winding, y = divmod(y, self.height)
        x = (x - winding * self.shear) % self.width
        return x + self.width * y

    def offset(self, vertex, dx, dy):
        y, x = divmod(vertex, self.width)
        return self.vertex(x + dx, y + dy)

    def square(self, base):
        return tuple(self.offset(base, x, y) for x, y in CORNERS)

    def wrap_is_safe(self):
        """No translation has both coordinate differences of size at most 3."""
        return all(self.vertex(dx, dy) != 0
                   for dx, dy in product(range(-3, 4), repeat=2) if dx or dy)

    def faces(self, bits):
        for base, bit in enumerate(bits):
            square = self.square(base)
            for face in ((0, 1, 2), (0, 2, 3)) if not bit else ((0, 1, 3), (1, 2, 3)):
                yield tuple(square[i] for i in face)

    def star(self, vertex, bits):
        """Return the exact cyclic link determined by four local square bits."""
        rays = []
        for i, (dx, dy) in enumerate(RAYS):
            if not i % 2 or bits[i // 2] == (i // 2) % 2:
                rays.append(self.offset(vertex, dx, dy))
        return tuple(rays)

    def square_bases(self, vertex):
        return tuple(self.offset(vertex, x, y)
                     for x, y in ((0, 0), (-1, 0), (-1, -1), (0, -1)))


@cache
def allowed_words():
    """Independently test the full five-neighbourhood table for cycle links."""
    result = []
    for word in product(range(4), repeat=5):
        if word.count(3) > 3:
            continue
        edges = neighbour_edges(RIM, word)
        if reject(edges) is None:
            result.append((word, degree_clauses(edges)))
    return tuple(result)


@cache
def independent_positions(length, size):
    return [indices for indices in combinations(range(length), size)
            if all((v - u) % length not in (1, length - 1)
                   for u, v in combinations(indices, 2))]


def build(torus, strong):
    variables = IDPool()
    clauses = []

    def var(*name):
        return variables.id(name)

    def add(*lits):
        clauses.append(lits)

    def local(variable, key, values):
        lits = [var(variable, key, val) for val in values]
        add(*lits)
        for x, y in combinations(lits, 2):
            add(-x, -y)

    for v in range(torus.order):
        local("type", v, range(4))
        local("degree", v, range(5, 9))
        for t, h in enumerate((0, 1, 1, 2)):
            minimum = 7 - h
            for degree in range(5, 9):
                if degree < minimum or (strong and degree // 2 > degree + h - 5):
                    add(-var("type", v, t), -var("degree", v, degree))
    # Translation makes this equivalent to requiring a nonempty degree-five set.
    add(var("degree", 0, 5))

    for v in range(torus.order):
        for bits in product(range(2), repeat=4):
            link = torus.star(v, bits)
            degree = len(link)
            guard = tuple((1 - 2 * bit) * var("square", p)
                          for p, bit in zip(torus.square_bases(v), bits))
            if degree < 5:
                add(*guard)
                continue
            add(*guard, var("degree", v, degree))
            for group in combinations(link, 4):
                add(*guard, -var("type", v, 3), *(-var("type", u, 3) for u in group))
            if strong:
                for centre in (1, 2, 3):
                    limit = degree + centre.bit_count() - 5
                    for bit in (1, 2):
                        if centre & bit:
                            for group in independent_positions(degree, limit):
                                add(*guard, -var("type", v, centre),
                                    *(var("type", link[i], t)
                                      for i in group for t in (bit, 3)))
            if degree != 5:
                continue
            cases = []
            for case, (word, degree_tests) in enumerate(allowed_words()):
                trigger = var("word", v, bits, case)
                cases.append(trigger)
                for u, t in zip(link, word):
                    add(-trigger, var("type", u, t))
                for indices, host_degree, required in degree_tests:
                    # A formal apex is permitted a sufficiently large degree.
                    positions = [i for i in indices if i < 5]
                    quota = required - len(indices) + len(positions)
                    for group in combinations(positions, len(positions) - quota + 1):
                        add(-trigger, *(var("degree", link[i], d)
                                        for i in group
                                        for d in range(max(5, host_degree - word[i].bit_count()), 9)))
            add(*guard, *cases)
    return variables, clauses


def solve(torus, strong):
    variables, clauses = build(torus, strong)
    with Cadical195(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())
    bits = [int(variables.id(("square", v)) in model) for v in range(torus.order)]
    types = [next(t for t in range(4) if variables.id(("type", v, t)) in model)
             for v in range(torus.order)]
    return {"periods": [torus.width, torus.height, torus.shear],
            "diagonals": bits, "types": types, "dirac": strong}


def verify(cert):
    """Check a witness directly against the graph of its triangular faces."""
    types = cert["types"]
    assert set(types) <= {0, 1, 2, 3}
    if "periods" in cert:
        torus = Torus(*cert["periods"])
        bits = cert["diagonals"]
        assert len(bits) == len(types) == torus.order
        assert set(bits) <= {0, 1}
        if not torus.wrap_is_safe():
            # Check the local colouring of the lift on a simple finite cover.
            cover = Torus(*(4 * period for period in cert["periods"]))
            assert cover.wrap_is_safe()
            indices = [torus.vertex(x, y)
                       for y in range(cover.height) for x in range(cover.width)]
            types = [types[i] for i in indices]
            bits = [bits[i] for i in indices]
            torus = cover
        faces = list(torus.faces(bits))
    else:
        faces = cert["faces"]
    order = len(types)

    oriented_edges = Counter((face[i], face[(i + 1) % 3])
                             for face in faces for i in range(3))
    assert all(len(set(f)) == 3 for f in faces)
    assert len({tuple(sorted(f)) for f in faces}) == len(faces) == 2 * order
    assert set(oriented_edges.values()) == {1}
    assert oriented_edges == Counter((v, u) for u, v in oriented_edges)
    graph = nx.Graph()
    graph.add_edges_from(oriented_edges)
    assert set(graph) == set(range(order)) and nx.is_connected(graph)
    assert order - graph.number_of_edges() + len(faces) == 0
    assert sum(dict(graph.degree()).values()) == 6 * order
    verify_labels(graph, dict(enumerate(types)), set(graph), cert["dirac"])
    return sorted(Counter(dict(graph.degree()).values()).items())


def verify_labels(graph, types, interior, strong):
    full = graph.copy()
    a, b = "a", "b"
    full.add_edge(a, b)
    for v, t in types.items():
        if t & 1:
            full.add_edge(v, a)
        if t & 2:
            full.add_edge(v, b)

    five_count = 0
    for v in interior:
        t = types[v]
        planar_degree = graph.degree(v)
        assert planar_degree >= 7 - t.bit_count()
        if t == 3:
            assert sum(types[u] == 3 for u in graph[v]) <= 3
        rim = graph.subgraph(graph[v])
        assert nx.is_connected(rim) and set(dict(rim.degree()).values()) == {2}
        if strong:
            link = full.subgraph(full[v])
            assert all(any(link.has_edge(x, y) for x, y in combinations(group, 2))
                       for group in combinations(link, full.degree(v) - 4))
        if planar_degree == 5:
            five_count += 1
            neighbours = list(rim) + [a, b]
            edges = frozenset((i, j) for i, j in combinations(range(7), 2)
                              if full.has_edge(neighbours[i], neighbours[j]))
            assert t == 3 and reject(edges) is None
            for indices, degree, count in degree_clauses(edges):
                assert sum(i >= 5 or full.degree(neighbours[i]) >= degree for i in indices) >= count
    assert five_count
    for clique in nx.enumerate_all_cliques(full):
        if len(clique) == 3:
            assert len(set.intersection(*(set(full[v]) for v in clique))) <= 3
        elif len(clique) >= 6:
            raise AssertionError("literal K6")
    assert max(map(len, nx.find_cliques(graph.subgraph(
        [v for v in graph if types[v] == 3]))), default=0) < 4


def verify_disk(cert, side):
    """Clip the lifted grid along a square, cutting off corners with chords."""
    assert side >= 4
    torus = Torus(*cert["periods"])
    faces = []
    for x, y in product(range(side), repeat=2):
        bit = cert["diagonals"][torus.vertex(x, y)]
        corners = tuple((x + dx, y + dy) for dx, dy in CORNERS)
        for face in ((0, 1, 2), (0, 2, 3)) if not bit else ((0, 1, 3), (1, 2, 3)):
            faces.append(tuple(corners[i] for i in face))
    corners = set(product((0, side), repeat=2))
    face_count = Counter(v for face in faces for v in face)
    shaved = {v for v in corners if face_count[v] == 1}
    faces = [face for face in faces if not shaved.intersection(face)]
    edge_count = Counter(tuple(sorted(edge)) for face in faces
                         for edge in zip(face, face[1:] + face[:1]))
    graph = nx.Graph()
    graph.add_edges_from(edge_count)
    assert nx.check_planarity(graph)[0]
    assert graph.number_of_nodes() - graph.number_of_edges() + len(faces) == 1
    boundary = {v for edge, count in edge_count.items() if count == 1 for v in edge}
    rim = graph.subgraph(boundary)
    assert nx.is_connected(rim) and set(dict(rim.degree()).values()) == {2}
    types = {(x, y): cert["types"][torus.vertex(x, y)] for x, y in graph}
    verify_labels(graph, types, set(graph) - boundary, cert["dirac"])
    return len(graph), len(boundary)


def census(order, rectangular, lifted):
    for width in range(1, order + 1):
        if order % width:
            continue
        height = order // width
        for shear in (range(width) if not rectangular else (0,)):
            torus = Torus(width, height, shear)
            if lifted or torus.wrap_is_safe():
                yield torus


def parse_rotation(line):
    size, code = line.strip().split()
    rotation = [tuple(ord(c) - ord("a") for c in word) for word in code.split(",")]
    assert len(rotation) == int(size)
    return rotation


def is_chordless(rotation):
    """Every edge lies in just two triangles, so there are no nonfacial triangles."""
    masks = [sum(1 << u for u in row) for row in rotation]
    return all((masks[v] & masks[u]).bit_count() == 2
               for v, row in enumerate(rotation) for u in row if v < u)


def fixed_labels(rotation, strong):
    def var(v, t):
        return 4 * v + t + 1

    valid = []
    for v, row in enumerate(rotation):
        degree = len(row)
        valid.append([t for t in range(4)
                      if degree >= 7 - t.bit_count()
                      and (not strong or degree // 2 <= degree + t.bit_count() - 5)])
    clauses = []
    for v, row in enumerate(rotation):
        degree = len(row)
        choices = [var(v, t) for t in valid[v]]
        clauses.append(choices)
        clauses.extend((-x, -y) for x, y in combinations(choices, 2))
        clauses.extend((-var(v, 3), *(-var(u, 3) for u in group))
                       for group in combinations(row, 4))
        if strong:
            for centre in valid[v]:
                limit = degree + centre.bit_count() - 5
                for bit in (1, 2):
                    if centre & bit:
                        for group in independent_positions(degree, limit):
                            clauses.append((-var(v, centre),
                                            *(var(row[i], t) for i in group
                                              for t in valid[row[i]] if t & bit)))
        if degree == 5:
            words = set()
            for word, tests in allowed_words():
                if all(t in valid[u] for u, t in zip(row, word)) and all(
                    sum(i >= 5 or len(rotation[row[i]]) + word[i].bit_count() >= bound
                        for i in indices) >= required for indices, bound, required in tests
                ):
                    words.add(word)
            for word in product(*(valid[u] for u in row)):
                if word not in words:
                    clauses.append(tuple(-var(u, t) for u, t in zip(row, word)))

    with Cadical195(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        values = set(solver.get_model())
    return [next(t for t in domain if var(v, t) in values) for v, domain in enumerate(valid)]


def surftri_census(executable, min_order, max_order, strong):
    """Exhaust all unlabelled chordless torus triangulations in the stated range."""
    executable = executable.resolve()
    for order in range(min_order, max_order + 1):
        tried, chordless, nonvacuous, count = 0, 0, 0, 0
        best = None
        with subprocess.Popen([executable, "-m5a", str(order), "1"], cwd=executable.parent,
                              text=True, stdout=subprocess.PIPE) as process:
            for line in process.stdout:
                tried += 1
                rotation = parse_rotation(line)
                if not is_chordless(rotation):
                    continue
                chordless += 1
                if not any(len(row) == 5 for row in rotation):
                    continue
                nonvacuous += 1
                types = fixed_labels(rotation, strong)
                if types is None:
                    continue
                count += 1
                if best is None:
                    faces = []
                    for v, row in enumerate(rotation):
                        for u, w in zip(row, row[1:] + row[:1]):
                            if v < min(u, w):
                                faces.append((v, u, w))
                    best = {"faces": faces, "types": types, "dirac": strong}
                    print("Degree census:", verify(best), flush=True)
            if process.wait():
                raise RuntimeError(f"surftri failed at order {order}")
        print(f"Order {order}: {tried} generated, {chordless} chordless, "
              f"{nonvacuous} nonvacuous, {count} SAT", flush=True)
        if best is not None:
            return best
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=36)
    parser.add_argument("--min-order", type=int, default=16)
    parser.add_argument("--surftri", type=Path)
    parser.add_argument("--dirac", action="store_true")
    parser.add_argument("--rectangular", action="store_true")
    parser.add_argument("--lifted", action="store_true",
                        help="also consider translation lattices with wrapped links "
                             "and test the full local stars in their plane lifts")
    parser.add_argument("--write", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--disk-side", type=int)
    args = parser.parse_args()
    if args.verify:
        cert = json.loads(args.verify.read_text())
        print("Verified degree census", verify(cert))
        if args.disk_side:
            print("Verified disk order and perimeter", verify_disk(cert, args.disk_side))
        return
    if args.surftri:
        cert = surftri_census(args.surftri, args.min_order, args.max_order, args.dirac)
        if cert and args.write:
            args.write.write_text(json.dumps(cert, indent=2) + "\n")
        return
    tried = 0
    for order in range(args.min_order, args.max_order + 1):
        for torus in census(order, args.rectangular, args.lifted):
            tried += 1
            cert = solve(torus, args.dirac)
            if cert:
                print("SAT", cert["periods"], "degree census", verify(cert), "periods tried", tried)
                if args.write:
                    args.write.write_text(json.dumps(cert, indent=2) + "\n")
                return
        print(f"Through order {order}: {tried} exact period checks, UNSAT", flush=True)


if __name__ == "__main__":
    main()
