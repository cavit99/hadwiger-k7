"""Construct bounded samples over embedded bases and along seven-vertex cuts."""

import argparse
from collections import defaultdict
from itertools import combinations, islice, product
from random import Random
import subprocess

import networkx as nx

from families import emit, join
from verify import word


def mesh(faces, euler, orientable):
    """Check a closed connected triangulated surface and return its 1-skeleton."""
    sides = defaultdict(list)
    links = defaultdict(nx.Graph)
    n = max(max(face) for face in faces) + 1
    graph = nx.empty_graph(n)
    for i, (a, b, c) in enumerate(faces):
        assert len({a, b, c}) == 3
        for u, v, w in [(a, b, c), (b, c, a), (c, a, b)]:
            edge = min(u, v), max(u, v)
            sides[edge].append((i, u < v))
            links[w].add_edge(u, v)
            graph.add_edge(u, v)
    assert all(len(owners) == 2 for owners in sides.values())
    assert n - len(sides) + len(faces) == euler
    assert nx.is_connected(graph)
    assert all(nx.is_connected(link) and set(dict(link.degree()).values()) == {2}
               for link in links.values())
    dual = defaultdict(list)
    for (a, order_a), (b, order_b) in sides.values():
        same = order_a != order_b
        dual[a].append((b, same))
        dual[b].append((a, same))
    signs = {0: True}
    stack = [0]
    consistent = True
    while stack:
        a = stack.pop()
        for b, same in dual[a]:
            sign = signs[a] == same
            if b in signs:
                consistent &= signs[b] == sign
            else:
                signs[b] = sign
                stack.append(b)
    assert len(signs) == len(faces) and consistent == orientable
    return graph


def triangular_grid(w, h, klein):
    def vertex(x, y):
        if y == h and klein:
            x = -x
        return y % h * w + x % w

    faces = []
    for x, y in product(range(w), range(h)):
        a, b = vertex(x, y), vertex(x+1, y)
        c, d = vertex(x, y+1), vertex(x+1, y+1)
        faces.extend([(a, b, d), (a, d, c)])
    graph = mesh(faces, 0, not klein)
    assert set(dict(graph.degree()).values()) == {6}
    return graph


def cyclic_torus(n, first, second):
    faces = [face for i in range(n) for face in
             [(i, (i+first) % n, (i+first+second) % n),
              (i, (i+first+second) % n, (i+second) % n)]]
    return mesh(faces, 0, True)


def projective_mesh():
    # Frequency-two subdivision of the antipodal icosahedral quotient.
    ico = nx.icosahedral_graph()
    antipode = {v: next(u for u, d in nx.single_source_shortest_path_length(ico, v).items() if d == 3)
                for v in ico}
    indices = {}

    def quotient(*vertices):
        key = min(tuple(sorted(vertices)), tuple(sorted(antipode[v] for v in vertices)))
        return indices.setdefault(key, len(indices))

    faces = []
    for a, b, c in combinations(sorted(ico), 3):
        if ico.has_edge(a, b) and ico.has_edge(b, c) and ico.has_edge(a, c):
            ab, bc, ca = quotient(a, b), quotient(b, c), quotient(c, a)
            faces.extend([(quotient(a), ab, ca), (quotient(b), bc, ab),
                          (quotient(c), ca, bc), (ab, bc, ca)])
    assert len(faces) == 80  # Antipodal faces have the same image.
    faces = sorted(set(tuple(sorted(face)) for face in faces))
    assert len(faces) == 40
    return faces


def flip(faces, graph, rng, floor):
    a, b = rng.choice(list(graph.edges))
    if min(graph.degree(a), graph.degree(b)) <= floor:
        return faces
    incident = [i for i, face in enumerate(faces) if a in face and b in face]
    left, right = incident
    c, = set(faces[left]) - {a, b}
    d, = set(faces[right]) - {a, b}
    if graph.has_edge(c, d):
        return faces
    result = faces.copy()
    result[left] = (c, d, a)
    result[right] = (d, c, b)
    return result


def split_vertex(faces, graph, rng):
    candidates = [v for v in graph if graph.degree(v) >= 6]
    if not candidates:
        return faces
    v = rng.choice(candidates)
    link = nx.Graph()
    for face in faces:
        if v in face:
            link.add_edge(*(set(face) - {v}))
    start = rng.choice(sorted(link))
    rim = [start, min(link[start])]
    while len(rim) < len(link):
        rim.append(next(u for u in link[rim[-1]] if u != rim[-2]))
    last = len(rim) // 2
    moved = {frozenset((rim[i], rim[i+1])) for i in range(last)}
    w = len(graph)
    result = [tuple(w if u == v else u for u in face)
              if v in face and frozenset(face) - {v} in moved else face for face in faces]
    return [*result, (v, w, rim[0]), (v, w, rim[last])]


def projective_bases(rng, trials):
    original = projective_mesh()
    seen = set()
    for additional in range(8):
        for attempt in range(trials):
            faces = original
            for _ in range(additional):
                faces = split_vertex(faces, mesh(faces, 1, False), rng)
            if attempt:
                for _ in range(1 + attempt % 8):
                    faces = flip(faces, mesh(faces, 1, False), rng, 5)
            graph = mesh(faces, 1, False)
            key = word(graph)
            if key not in seen and nx.node_connectivity(graph) >= 5:
                seen.add(key)
                yield f"{additional}_{attempt}", graph


def planar_bases(plantri, cap, conn):
    for n in range(12 if conn == 5 else 8, 25):
        command = [plantri, "-g", f"-c{conn}", f"-m{conn}", str(n)]
        with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as run:
            graphs = list(islice(run.stdout, cap))
            if len(graphs) == cap and run.poll() is None:
                run.terminate()
            code = run.wait()
            assert code in {0, -15}, (command, code)
        for i, line in enumerate(graphs):
            graph = nx.from_graph6_bytes(line.strip().encode())
            assert nx.check_planarity(graph)[0] and graph.number_of_edges() == 3*n-6
            yield f"{n}_{i}", graph


def attach(base, count, floor, rng, style):
    n = len(base)
    host = base.copy()
    host.add_nodes_from(range(n, n+count))
    apices = list(range(n, n+count))
    possible = list(product(range(n), apices)) + list(combinations(apices, 2))
    limit = 5 * len(host) - 15
    favourites = rng.sample(apices, 2) if count >= 2 else apices
    for v in sorted(base, key=base.degree):
        need = max(0, floor - host.degree(v))
        if need > count:
            return None
        choices = rng.sample(apices, len(apices))
        if style:
            choices.sort(key=lambda a: a not in favourites)
        host.add_edges_from((v, a) for a in choices[:need])
    for a in rng.sample(apices, len(apices)):
        while host.degree(a) < floor:
            options = [v for v in host if v != a and not host.has_edge(v, a)]
            if not options:
                return None
            host.add_edge(a, rng.choice(options))
    if host.number_of_edges() > limit:
        return None
    target_edges = rng.randint(host.number_of_edges(), min(limit, host.number_of_edges() + len(base)))
    rng.shuffle(possible)
    if style:
        possible.sort(key=lambda edge: not any(a in favourites for a in edge))
    for u, v in possible:
        if host.number_of_edges() >= target_edges:
            break
        if not host.has_edge(u, v) and all(host.degree(a) < len(host)-2
                                           for a in (u, v) if a >= n):
            host.add_edge(u, v)
    if any(host.degree(a) == len(host)-1 for a in apices):
        return None
    assert min(dict(host.degree()).values()) >= floor
    return host


def emit_attachments(group, bases, count, floor, trials, rng):
    for name, base in bases:
        seen = set()
        for t in range(trials):
            host = attach(base, count, floor, rng, t % 2)
            if host is None:
                continue
            key = word(host)
            if key not in seen:
                seen.add(key)
                emit(f"{group}_a{count}_d{floor}", f"{name}_{t}", host)


def surface_campaign(trials, rng):
    for klein in (False, True):
        bases = [(f"{w}x{h}", triangular_grid(w, h, klein))
                 for w in range(3, 10) for h in range(3, 10) if 12 <= w*h <= 43]
        if not klein:
            for n in range(12, 44):
                bases.extend((f"cyclic{n}_{b}", cyclic_torus(n, 1, b))
                             for b in (2, 3, 4))
        for name, base in bases:
            emit(("klein" if klein else "torus") + "_universal_a1", name, join(base, 1, False))
        for a, floor in [(2, 7), (3, 8)]:
            emit_attachments("klein" if klein else "torus", bases, a, floor, trials, rng)
    bases = list(projective_bases(rng, trials))
    for a, floor in [(2, 7), (4, 8)]:
        emit_attachments("projective", bases, a, floor, trials, rng)


def cut_seed(n, left, floor, rng):
    graph = nx.empty_graph(n)
    cut = 7 + left
    allowed = [(u, v) for u, v in combinations(range(n), 2) if not (7 <= u < cut <= v)]
    m_limit = 5*n - 15
    goal = min(m_limit, (n * floor + 1) // 2 + rng.randrange(0, 5))
    while True:
        low = [v for v in graph if graph.degree(v) < floor]
        if not low:
            break
        rng.shuffle(low)
        v = min(low, key=graph.degree)
        possible = [w for w in graph if w != v and not graph.has_edge(v, w)
                    and not (7 <= min(v, w) < cut <= max(v, w))]
        if not possible:
            return None
        rng.shuffle(possible)
        u = min(possible, key=graph.degree) if rng.randrange(6) else possible[0]
        graph.add_edge(v, u)
        if graph.number_of_edges() > m_limit:
            return None
    rng.shuffle(allowed)
    for u, v in allowed:
        if graph.number_of_edges() >= goal:
            break
        graph.add_edge(u, v)
    return graph


def cutting_campaign(samples, rng, for_anneal):
    for n in range(14, 33):
        for floor in (7, 8):
            for left in range(max(1, floor-6), (n-7)//2 + 1):
                if floor*n > 2*(5*n-15):
                    continue
                for t in range(samples):
                    graph = cut_seed(n, left, floor, rng)
                    if graph is not None:
                        if for_anneal:
                            print(f"cut_d{floor} {n}_{left}_{t} {floor} {left} {word(graph)}")
                        else:
                            emit(f"cut_d{floor}", f"{n}_{left}_{t}", graph)


def anneal_seeds(plantri, rng, count):
    cutting_campaign(count, rng, True)
    for n in range(14, 33):
        for floor in (7, 8):
            if floor*n > 2*(5*n-15):
                continue
            for t in range(count):
                if floor == 7 and n <= 26 and t % 2 == 0:
                    command = [plantri, "-g", "-c5", str(n-2)]
                    with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as run:
                        planar = list(islice(run.stdout, count))
                        if len(planar) == count and run.poll() is None:
                            run.terminate()
                        assert run.wait() in {0, -15}
                    if planar:
                        core = nx.from_graph6_bytes(planar[t % len(planar)].strip().encode())
                        graph = join(core, 2, True)
                        print(f"free_d{floor} {n}_{t} {floor} 0 {word(graph)}")
                        continue
                if n == 14:
                    steps = [*rng.sample(range(1, 7), 3), 7]
                else:
                    steps = rng.sample(range(1, (n+1)//2), 4)
                graph = nx.circulant_graph(n, steps)
                assert graph.number_of_edges() <= 5*n-15
                print(f"free_d{floor} {n}_{t} {floor} 0 {word(graph)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("campaign", choices=["planar", "surface", "cuts", "anneal"])
    parser.add_argument("--plantri", default="plantri")
    parser.add_argument("--cap", type=int, default=96)
    parser.add_argument("--trials", type=int, default=16)
    args = parser.parse_args()
    rng = Random(503879)
    if args.campaign == "planar":
        for c in (4, 5):
            emit_attachments(f"planar_k{c}", planar_bases(args.plantri, args.cap, c),
                             3, 7, args.trials, rng)
        emit_attachments("planar_k5", planar_bases(args.plantri, args.cap, 5), 5, 8,
                         args.trials, rng)
    elif args.campaign == "surface":
        surface_campaign(args.trials, rng)
    elif args.campaign == "cuts":
        cutting_campaign(args.trials, rng, False)
    else:
        anneal_seeds(args.plantri, rng, args.trials)


if __name__ == "__main__":
    main()
