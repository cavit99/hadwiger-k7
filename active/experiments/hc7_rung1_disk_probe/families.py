"""Deterministic inputs for transfer.cpp. Run from the repository root with uv."""

import argparse
import json
from itertools import combinations
from pathlib import Path
import random

import networkx as nx

D, A1, A2, A0 = 15, 31, 47, 63


def pair(u, v):
    return tuple(sorted((u, v)))


def cycle_edges(vertices):
    return {pair(u, v) for u, v in zip(vertices, (*vertices[1:], vertices[0]))}


def check_boundary(n, edges, cycle):
    frame = cycle_edges(cycle)
    assert frame <= edges
    assert {e for e in edges if set(e) <= set(cycle)} == frame
    graph = nx.Graph(edges)
    graph.add_nodes_from(range(n))
    graph.add_edges_from((n, v) for v in cycle)
    assert nx.check_planarity(graph)[0]


def emit(kind, name, masks, edges, left, right=(), rails=(), rail_edges=(), length=20):
    print(kind, name, len(masks), len(edges), len(left))
    print(*masks)
    for e in sorted(edges):
        print(*e)
    print(*left)
    if kind == "chain":
        print(*right)
        print(length, len(rails), len(rail_edges))
        if rails:
            print(*rails)
        for e in sorted(rail_edges):
            print(*e)


def fan(length):
    """Length counts two-edge pieces. 0,1 are the fixed hubs."""
    n = 2 * length + 3
    edges = {(h, v) for h in (0, 1) for v in range(2, n)}
    edges |= {(v, v + 1) for v in range(2, n - 1)}
    return [A0, A0, *([D] * (n - 2))], edges, (0, 2, 1, n - 1)


def lattice(width, intervals, wrap, flipped=()):
    """Triangulate a rectangle or an annulus by choosing each cell's diagonal."""
    edges = set()
    sides = width if wrap else width - 1
    for x in range(intervals + 1):
        edges |= {pair(x * width + y, x * width + (y + 1) % width)
                  for y in range(sides)}
    for x in range(intervals):
        first, second = x * width, (x + 1) * width
        edges |= {(first + y, second + y) for y in range(width)}
        for y in range(sides):
            z = (y + 1) % width
            diag = (first + z, second + y) if (x, y) in flipped else (first + y, second + z)
            edges.add(diag)
    return edges


def tetra_edges(n):
    return {(u, v) for u, v in combinations(range(n), 2) if v - u <= 3}


def mixed_patterns(width, sample, rng, annulus):
    shape = [(A1,) * width, (A2,) * width, (D,) * width,
             tuple(D if i % 2 else A1 for i in range(width)),
             tuple((D, A1, A2, A1)[i % 4] for i in range(width))]
    if annulus:
        shape.extend(tuple(D if i == p else A1 for i in range(width)) for p in range(width))
    while len(shape) < sample:
        shape.append(tuple(rng.choice((D, A1, A2, A0)) for _ in range(width)))
    return shape[:sample]


def pieces(sample, rng, only):
    masks, edges, frame = fan(1)
    check_boundary(len(masks), edges, frame)
    if only in (None, "fan"):
        emit("chain", "fan", masks, edges, (0, 2, 1), (0, 4, 1))
    for width in (2, 3, 4):
        if only not in (None, "rect"):
            break
        side = list(range(width))
        for i, seam in enumerate(mixed_patterns(width, sample, rng, False)):
            # Two layers between ports. Alternating diagonals include periodic 5–7 defects.
            steps = 3
            flipped = {(x, y) for x in range(steps) for y in range(width - 1)
                       if i >= 4 and rng.randrange(4) == 0}
            edges = lattice(width, steps, False, flipped)
            masks = [*seam, *(rng.choice((D, A1, A2, A0)) for _ in range(2 * width)), *seam]
            if i < 4:
                masks = [*seam, *(seam * 2), *seam]
            rail = tuple(x * width + y for x in range(steps + 1) for y in (0, width - 1))
            rail_edges = {(x * width + y, (x + 1) * width + y)
                          for x in range(steps) for y in (0, width - 1)}
            cycle = (*side, *((x + 1) * width - 1 for x in range(1, steps)),
                     *(steps * width + y for y in reversed(side)),
                     *(x * width for x in reversed(range(1, steps))))
            # Width-two triangulations have unavoidable diagonals of the outer cycle.
            if width > 2:
                # Test the prescribed outer face; thin rectangles can have chords.
                cone = nx.Graph(edges)
                cone.add_edges_from((len(masks), u) for u in cycle)
                assert nx.check_planarity(cone)[0]
            emit("chain", f"rect{width}-{i:03}", masks, edges, side,
                 tuple(steps * width + y for y in side), rail, rail_edges)
    for width in (3, 4):
        if only not in (None, "ann"):
            break
        for i, seam in enumerate(mixed_patterns(width, sample, rng, True)):
            steps = 3
            flipped = {(x, y) for x in range(steps) for y in range(width)
                       if i >= 5 and rng.randrange(6) == 0}
            edges = lattice(width, steps, True, flipped)
            bands = seam * 2 if i < 5 else tuple(rng.choice((D, A1, A2, A0))
                                                for _ in range(2 * width))
            emit("chain", f"ann{width}-{i:03}", [*seam, *bands, *seam], edges,
                 tuple(range(width)), tuple(range(steps * width, (steps + 1) * width)))
    if only in (None, "tetra"):
        for i in range(sample):
            seam = tuple(rng.choice((D, A1, A2, A0)) for _ in range(3))
            middle = tuple(rng.choice((D, A1, A2, A0)) for _ in range(3))
            if i < 4:
                seam = ((D, A1, A2), (A1, D, A2), (D, A1, D), (D, D, D))[i]
                middle = seam
            emit("chain", f"tetra-{i:03}", [*seam, *middle, *seam], tetra_edges(9),
                 (0, 1, 2), (6, 7, 8))


def disks(sample, rng):
    for width in (5, 6):
        for length in range(1, 21):
            for i in range(sample):
                flipped = {(x, y) for x in range(length - 1) for y in range(width)
                           if i >= 3 and rng.randrange(7) == 0}
                edges = lattice(width, length, True, flipped)
                n = (length + 1) * width
                edges |= {(v, n) for v in range(length * width, n)}
                masks = [A0] * (n + 1)
                masks[-1] = D if width == 5 else A1
                # The unflipped cap rim has degree five and carries D.
                masks[-1-width:-1] = [D] * width
                # A degree-five pole seeing five D vertices is an invalid control.
                if width == 6 and i >= 1:
                    for v in range(width, n - width):
                        masks[v] = A1 if i == 1 else ((D, A1)[v % 2] if i == 2
                                                    else rng.choice((D, D, A1, A2)))
                check_boundary(n + 1, edges, tuple(range(width)))
                emit("disk", f"cap{width}-{length:02}-{i:03}", masks, edges, tuple(range(width)))
    # A singleton control with six-colour boundary and four neighbours using 1,2,3,4.
    edges = cycle_edges((0, 1, 2, 3)) | {(v, 4) for v in range(4)}
    emit("disk", "wheel4", [A0] * 4 + [D], edges, (0, 1, 2, 3))


def flat_disk(scale):
    cert = json.loads(Path(__file__).with_name("flat_witness.json").read_text())
    assert cert["periods"] == [4, 4, 0]
    diagonals, types = cert["diagonals"], cert["types"]
    last = 4 * scale

    def index(x, y):
        return (x % 4) + 4 * (y % 4)

    edges = set()
    for x in range(last):
        for y in range(last):
            a, b, c, d = (x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)
            edges.update(cycle_edges((a, b, c, d)))
            edges.add(pair(b, d) if diagonals[index(x, y)] else pair(a, c))
    side = [(x, 0) for x in range(last)] + [(last, y) for y in range(last)]
    side += [(x, last) for x in range(last, 0, -1)] + [(0, y) for y in range(last, 0, -1)]
    corners = {(0, 0), (last, 0), (last, last), (0, last)}
    drop = {v for i, v in enumerate(side) if v in corners
            and pair(side[i - 1], side[(i + 1) % len(side)]) in edges}
    side = tuple(v for v in side if v not in drop)
    vertices = sorted({(x, y) for x in range(last + 1) for y in range(last + 1)} - drop)
    label = {v: i for i, v in enumerate(vertices)}
    masks = [(A0, A2, A1, D)[types[index(*v)]] for v in vertices]
    boundary = tuple(label[v] for v in side)
    edges = {pair(label[u], label[v]) for u, v in edges if u in label and v in label}
    for v in boundary:
        masks[v] = A0
    check_boundary(len(vertices), edges, boundary)
    return masks, edges, boundary


def sample_flat_disks(sample, rng):
    for scale in range(1, 21):
        masks, edges, boundary = flat_disk(scale)
        emit("sample", f"flat-{scale:02}", masks, edges, boundary)
        alternating = [1 + i % 2 for i in range(len(boundary))]
        if len(boundary) % 2:
            alternating[-1] = 3
        words = {tuple(alternating)}
        palettes = ((1, 2, 3, 4), (1, 2, 3, 4, 5), (1, 2, 3, 4, 6), (1, 2, 3, 4, 5, 6))
        while len(words) < sample:
            palette = palettes[len(words) % len(palettes)]
            word = [rng.choice(palette)]
            for j in range(1, len(boundary)):
                omitted = {word[-1]}
                if j == len(boundary) - 1:
                    omitted.add(word[0])
                word.append(rng.choice(tuple(c for c in palette if c not in omitted)))
            words.add(tuple(word))
        print(len(words))
        for word in sorted(words):
            print(*word)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("pieces", "fan", "rect", "ann", "tetra", "disks", "flat"))
    parser.add_argument("--samples", type=int, default=32)
    args = parser.parse_args()
    rng = random.Random(7731)
    if args.family == "disks":
        disks(args.samples, rng)
    elif args.family == "flat":
        sample_flat_disks(args.samples, rng)
    else:
        pieces(args.samples, rng, None if args.family == "pieces" else args.family)


if __name__ == "__main__":
    main()
