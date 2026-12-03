"""Verify the sparse-label example built from the side-three icosahedral grid.

From the repository root run
    uv run --frozen python3 archive/hc7_world_ab_all_order_probes/world_a_probe/sparse_labels.py
"""

from itertools import combinations

import networkx as nx

from probe import check_model


def main():
    ico = nx.icosahedral_graph()
    faces = [f for f in combinations(sorted(ico), 3)
             if all(ico.has_edge(u, v) for u, v in combinations(f, 2))]
    base = nx.Graph()
    for x, y, z in faces:
        # Each sorted triple gives barycentric coordinates with sum three.
        points = [tuple(sorted((x,) * i + (y,) * j + (z,) * (3-i-j)))
                  for i in range(4) for j in range(4-i)]
        for u, v in combinations(points, 2):
            if sum(abs(u.count(w) - v.count(w)) for w in (x, y, z)) == 2:
                base.add_edge(u, v)

    number = {p: i for i, p in enumerate(sorted(base))}
    base = nx.relabel_nodes(base, number)
    assert len(base) == 92 and nx.check_planarity(base)[0]
    assert nx.node_connectivity(base) == 5
    a, b, c = range(92, 95)
    graph = base.copy()
    graph.add_edges_from(combinations((a, b, c), 2))
    labels = {}
    for p, i in number.items():
        labels[i] = ({a, b}, {a}, {c})[len(set(p)) - 1]
        graph.add_edges_from((i, apex) for apex in labels[i])
    assert min(dict(graph.degree).values()) == nx.node_connectivity(graph) == 7
    assert max(map(len, labels.values())) == 2
    assert all(len(labels[u] | labels[v]) <= 2 for u, v in base.edges)

    # A hub and three consecutive arcs of its rim give four bags in the
    # icosahedron. Lift each corner with the five grid points nearest to it.
    rim = list(nx.check_planarity(ico)[1].neighbors_cw_order(0))
    corner_groups = [[0], rim[:1], rim[1:2], rim[2:]]
    bags = []
    used_faces = set()
    for corners in corner_groups:
        bag = {i for p, i in number.items() if any(p.count(v) >= 2 for v in corners)}
        face = next(f for f in faces if f not in used_faces and corners[0] in f)
        used_faces.add(face)
        bag.add(number[face])
        bags.append(sorted(bag))
    bags.extend([[a], [b], [c]])
    check_model(graph, [sum(1 << v for v in bag) for bag in bags])
    print("95 vertices, connectivity 7, minimum degree 7, no tricoloured base edge")
    print("Verified K7 bags:", bags)


if __name__ == "__main__":
    main()
