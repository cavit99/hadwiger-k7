"""Verify a flat triangulation with a cubic common-neighbour graph."""

from collections import Counter, defaultdict
from itertools import combinations

import networkx as nx


def quotient(width, height, shift=0):
    """Identify tile translations (width, 0) and (shift, height)."""
    faces = []

    def vertex(i, j, role):
        turns, row = divmod(j, height)
        return (i - turns * shift) % width, row, role

    def band(index, row):
        i, parity = divmod(index, 2)
        return vertex(i, row, 4 + parity)

    for j in range(height):
        for i in range(width):
            left, upper, lower, right = (vertex(i, j, role) for role in range(4))
            next_left = vertex(i + 1, j, 0)
            faces.extend(((left, upper, lower), (lower, upper, right)))
            for rim, row, indices in (
                ((left, upper, right, next_left), j, (2*i, 2*i+1, 2*i+2)),
                ((left, lower, right, next_left), j-1, (2*i, 2*i+1, 2*i+1)),
            ):
                for x, y, index in zip(rim, rim[1:], indices):
                    faces.append((x, y, band(index, row)))
            for x, row, index in (
                (upper, j, 2*i), (right, j, 2*i+1),
                (left, j-1, 2*i-1), (lower, j-1, 2*i),
            ):
                faces.append((x, band(index, row), band(index + 1, row)))

    graph = nx.Graph()
    edge_faces = Counter()
    links = defaultdict(nx.Graph)
    for face in faces:
        assert len(set(face)) == 3
        graph.add_edges_from(combinations(face, 2))
        edge_faces.update(tuple(sorted(edge)) for edge in combinations(face, 2))
        for v in face:
            links[v].add_edge(*(x for x in face if x != v))
    assert len({tuple(sorted(t)) for t in faces}) == len(faces)
    assert len(graph) - graph.number_of_edges() + len(faces) == 0
    assert nx.is_connected(graph) and set(edge_faces.values()) == {2}
    for v in graph:
        link = links[v]
        assert nx.is_connected(link) and all(d == 2 for _, d in link.degree)
        assert set(link) == set(graph[v])
        assert (set(map(frozenset, graph.subgraph(link).edges)) ==
                set(map(frozenset, link.edges)))
    return graph


def induced_four_cycle(graph):
    for x, z in combinations(graph, 2):
        if z in graph[x]:
            continue
        for a, b in combinations(set(graph[x]) & set(graph[z]), 2):
            if b not in graph[a]:
                return x, a, z, b
    return None


def check_local_data(graph):
    common = {v for v in graph if v[2] < 4}
    assert all(graph.subgraph(common).degree(v) == 3 for v in common)
    assert all(len(clique) <= 3 for clique in nx.find_cliques(graph.subgraph(common)))
    for v, d in graph.degree:
        assert d == (6, 5, 5, 6, 7, 7)[v[2]]
        if d == 5:
            assert sum(x in common for x in graph[v]) == 3
            assert graph.subgraph(set(graph[v]) & common).number_of_edges() == 2

    # Label the universal apex b, so all the band vertices are of type A1.
    disk = set(graph)
    a, b = "a", "b"
    host = graph.copy()
    host.add_edge(a, b)
    host.add_edges_from((b, v) for v in disk)
    host.add_edges_from((a, v) for v in common)
    for clique in nx.enumerate_all_cliques(host):
        if len(clique) > 5:
            raise AssertionError("literal K6")
        if len(clique) == 3:
            assert len(set.intersection(*(set(host[x]) for x in clique))) <= 3
    for v in disk:
        neighbours = host.subgraph(host[v])
        assert all(len(s) <= host.degree(v) - 5
                   for s in nx.find_cliques(nx.complement(neighbours)))
    return Counter(dict(graph.degree).values())


def main():
    graph = quotient(3, 1, 2)
    counts = check_local_data(graph)
    assert counts == {5: 6, 6: 6, 7: 6}
    print(f"skew torus: {len(graph)} vertices, degrees {dict(sorted(counts.items()))}")

    # Each edge changes either tile coordinate by at most one in the lift.
    # Thus every closed walk of length <= 4 in this quotient lifts closed.
    local_cover = quotient(7, 7)
    check_local_data(local_cover)
    assert induced_four_cycle(local_cover) is None
    print("planar lift: all triangles facial, no separating 4-cycle")


if __name__ == "__main__":
    main()
