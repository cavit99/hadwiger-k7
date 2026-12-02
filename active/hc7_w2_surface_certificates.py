"""Check the small certificates in the Wave 2 surface argument."""

import argparse
import hashlib
import re
from itertools import combinations
from pathlib import Path


CATALOGUE_SHA256 = "c3d953a8a823db58729f308985d00b441bc5a839cca1546e4cff3e0a475610a1"


def adjacent(i, j):
    return 0 < min(abs(i - j), 11 - abs(i - j)) <= 3


def check_bags(bags, missed):
    vertices = [v for bag in bags for v in bag]
    assert len(bags) == 6 and sorted(vertices) == list(range(11))
    for bag in bags:
        assert len(bag) == 1 or (len(bag) == 2 and adjacent(*bag))
        assert set(bag) - missed
    for left, right in combinations(bags, 2):
        assert any(adjacent(i, j) for i in left for j in right)


def check_cycle_cube():
    assert adjacent(0, 8) and not adjacent(0, 7)
    for eight in combinations(range(11), 8):
        assert all(not adjacent(i, j) for i, j in zip(eight[:4], eight[4:]))
    interval = [(5,), (0, 8), (1, 4), (2, 10), (3, 6), (7, 9)]
    pair = [(1,), (0, 2), (3, 5), (4, 6), (7, 9), (8, 10)]
    check_bags(interval, {0, 1, 2, 3})
    for distance in (4, 5):
        check_bags(pair, {0, distance})


def check_catalogue(path):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == CATALOGUE_SHA256
    drawings = re.split(r"(?m)(?=^G:)", data.decode("ascii").strip())[1:]
    assert len(drawings) == 18
    for number, drawing in enumerate(drawings):
        header, *rows = drawing.splitlines()
        index, order, face_count = re.fullmatch(r"G:(\d+) -?\d+ v: (\d+) f: (\d+)\s*", header).groups()
        assert int(index) == number
        faces, neighbours = {}, {}
        for row in rows:
            if not row.strip():
                continue
            match = re.fullmatch(r"([fv])(\d+):\s+(\d+)\s+([\d\s]+)", row)
            kind, label, length, entries = match.groups()
            vertices = tuple(map(int, entries.split()))
            assert len(vertices) == int(length)
            (faces if kind == "f" else neighbours)[int(label)] = vertices
        assert len(neighbours) == int(order) and len(faces) == int(face_count)
        if number <= 6:
            assert len(neighbours) == 6 and all(len(row) == 5 for row in neighbours.values())
        elif number in (13, 14, 15, 16):
            for u, v in [(3, 4), (4, 3)]:
                assert set(neighbours[u]) == {v, 0, 1, 2, 5}
            assert all({3, 4}.isdisjoint(face) for face in faces.values() if len(face) != 3)
        else:
            assert len(neighbours) <= 10 and max(map(len, faces.values())) <= 4


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path, help="authors' out_6-critical_drawings file")
    args = parser.parse_args()
    check_cycle_cube()
    check_catalogue(args.catalogue)
    print("PASS: 165 eight-sets, 3 rooted contact certificates, 18 cellular drawings")
