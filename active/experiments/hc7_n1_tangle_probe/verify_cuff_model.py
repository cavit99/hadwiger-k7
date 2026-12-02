"""Check the finite projective-plane templates in the working proof."""

from collections import Counter
from itertools import combinations


def edge(u, v):
    return frozenset((u, v))


def connected(vertices, edges):
    if not vertices:
        return False
    reached = {next(iter(vertices))}
    while True:
        expanded = reached | {
            v for e in edges if e & reached for v in e if v in vertices
        }
        if reached == expanded:
            return reached == vertices
        reached = expanded


def is_clique_model(bags, edges):
    return (
        all(connected(bag, edges) for bag in bags)
        and sum(map(len, bags)) == len(set().union(*bags))
        and all(
            any(edge(u, v) in edges for u in left for v in right)
            for left, right in combinations(bags, 2)
        )
    )


def main():
    infinity = 5
    vertices = set(range(6))
    faces = {
        frozenset((infinity, i, (i + 1) % 5)) for i in range(5)
    } | {
        frozenset((i, (i + 1) % 5, (i + 3) % 5)) for i in range(5)
    }
    incidence = Counter(
        edge(u, v) for face in faces for u, v in combinations(face, 2)
    )
    assert len(faces) == 10 and len(incidence) == 15
    assert set(incidence.values()) == {2}
    assert len(vertices) - len(incidence) + len(faces) == 1
    for v in vertices:
        link = {face - {v} for face in faces if v in face}
        assert connected(vertices - {v}, link)
        assert all(sum(w in e for e in link) == 2 for w in vertices - {v})

    label = dict(zip((infinity, 0, 1, 4, 3, 2), range(1, 7), strict=True))
    faces = {frozenset(label[v] for v in face) for face in faces}
    central = frozenset((1, 2, 3))
    boundary = (1, 4, 2, 5, 3, 6)
    opened = {f for f in faces if len(f & central) >= 2}
    assert central in opened and len(opened) == 4
    rim_count = Counter(
        edge(u, v) for face in opened for u, v in combinations(face, 2)
    )
    rim = {edge(boundary[i], boundary[(i + 1) % 6]) for i in range(6)}
    assert rim == {e for e, count in rim_count.items() if count == 1}
    assert len(set().union(*opened)) - len(rim_count) + len(opened) == 1

    vortex = tuple(range(7, 13))
    removed = {edge(u, v) for u, v in combinations(central, 2)}
    core_edges = {edge(u, v) for u, v in combinations(range(1, 7), 2)} - removed
    vortex_edges = {
        edge(vortex[i], vortex[(i + step) % 6])
        for i in range(6)
        for step in (1, 2)
    }
    matching = {edge(u, v) for u, v in zip(boundary, vortex, strict=True)}
    bags = [{1, 7}, {2, 9}, {3, 11}, {4}, {5}, {6}, {8, 10, 12}]
    graph_edges = core_edges | vortex_edges | matching
    assert is_clique_model(bags, graph_edges)
    assert not is_clique_model(bags, graph_edges - {edge(7, 9)})
    assert not is_clique_model(bags, graph_edges - {edge(4, 8)})
    print("PASS: K6 triangulation, hexagonal opening and K7 cuff model")


if __name__ == "__main__":
    main()
