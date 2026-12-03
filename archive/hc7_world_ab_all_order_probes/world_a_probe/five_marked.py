"""Check seven-vertex triangulations with five triply adjacent marked vertices.

    uv run --frozen python3 archive/hc7_world_ab_all_order_probes/world_a_probe/five_marked.py

Use --certificates FILE to retain all 210 graph6 words and seven-bag models.
"""

import argparse
from itertools import combinations
import json
from pathlib import Path

import networkx as nx

from probe import check_model


def expand(parents):
    """Split a vertex along each pair of distinct vertices of its cyclic link."""
    children = []
    for graph in parents:
        planar, embedding = nx.check_planarity(graph)
        assert planar
        for vertex in graph:
            cycle = list(embedding.neighbors_cw_order(vertex))
            for i, j in combinations(range(len(cycle)), 2):
                child = graph.copy()
                new = len(graph)
                child.remove_edges_from((vertex, u) for u in cycle[i + 1:j])
                child.add_edges_from((new, u) for u in cycle[i:j + 1])
                child.add_edge(vertex, new)
                if not any(nx.is_isomorphic(child, other) for other in children):
                    children.append(child)
    return children


def find_model(graph):
    """Contract an edge at one endpoint of a missing adjacency in a quotient."""
    neighbours = {1 << v: sum(1 << w for w in graph[v]) for v in graph}

    def search(bags):
        missing = next(((u, v) for u, v in combinations(bags, 2)
                        if not neighbours[u] & v), None)
        if missing is None:
            return bags[:7]
        if len(bags) == 7:
            return None
        for endpoint in missing:
            for other in bags:
                if endpoint == other or not neighbours[endpoint] & other:
                    continue
                joined = endpoint | other
                neighbours[joined] = neighbours[endpoint] | neighbours[other]
                model = search([bag for bag in bags if bag not in (endpoint, other)] + [joined])
                if model is not None:
                    return model
        return None

    return search(list(neighbours))


def hosts(base):
    for full in combinations(range(7), 5):
        first, second = sorted(set(base) - set(full))
        # The omitted labels at the two remaining vertices coincide or differ.
        for omitted_second in (7, 8):
            graph = base.copy()
            graph.add_edges_from((v, a) for v in full for a in (7, 8, 9))
            graph.add_edges_from((first, a) for a in (8, 9))
            graph.add_edges_from((second, a) for a in (7, 8, 9) if a != omitted_second)
            yield graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates", type=Path)
    args = parser.parse_args()
    graphs = [nx.complete_graph(4)]
    for n, expected in ((5, 1), (6, 2), (7, 5)):
        graphs = expand(graphs)
        assert len(graphs) == expected
        assert all(nx.check_planarity(g)[0] and len(g) == n and g.number_of_edges() == 3*n - 6
                   for g in graphs)

    # Cross-check against the independent small graph atlas.
    atlas = [g for g in nx.graph_atlas_g() if len(g) == 7 and g.number_of_edges() == 15
             and nx.check_planarity(g)[0]]
    assert len(atlas) == len(graphs)
    assert all(any(nx.is_isomorphic(g, h) for h in atlas) for g in graphs)
    check_model(nx.complete_graph(7), find_model(nx.complete_graph(7)))
    negative = nx.complete_graph(7)
    negative.remove_edge(0, 1)
    assert find_model(negative) is None

    records = []
    for base in graphs:
        for graph in hosts(base):
            bags = find_model(graph)
            assert bags is not None
            check_model(graph, bags)
            records.append({"graph6": nx.to_graph6_bytes(graph, header=False).decode().strip(),
                            "bags": bags})
    assert len(records) == 210
    if args.certificates:
        args.certificates.write_text("".join(json.dumps(record) + "\n" for record in records))
    print("5 triangulations, 21 marked sets each, 2 label patterns, 210 checked K7 models")


if __name__ == "__main__":
    main()
