"""Test facial predictions for contractions that restore a planar apex deletion.

    uv run --frozen python3 archive/hc7_world_ab_all_order_probes/world_a_probe/check_contractions.py
"""

from collections import Counter
from random import Random

import networkx as nx

from probe import attachments, capped_tube, check_model, planar_pairs, remove_edges, search_model, triangulations


def faces_of(graph):
    planar, embedding = nx.check_planarity(graph)
    assert planar
    visited = set()
    return [set(embedding.traverse_face(u, v, visited))
            for u, v in embedding.edges() if (u, v) not in visited]


def exceptional_edges(core, graph, apex, faces):
    neighbours = set(core) & set(graph[apex])
    assert len(neighbours) >= 5 and all(neighbours - face for face in faces)
    matches = [face for face in faces if len(neighbours - face) == 1]
    assert len(matches) <= 1
    edges = set()
    if matches:
        face = matches[0]
        w, = neighbours - face
        contacts = set(core[w]) & face
        assert len(contacts) <= 2
        if len(contacts) == 2:
            assert core.has_edge(*contacts)
        edges.update(tuple(sorted((w, u))) for u in contacts)
    return edges


def hosts():
    # One deliberate repair below the K7 extremal edge bound. On the middle
    # latitude the extra chord 12--14 disappears on contracting 13--14.
    tube = capped_tube(6, 5)
    host = tube.copy()
    a, b = len(tube), len(tube) + 1
    host.add_edges_from((v, x) for v in tube for x in (a, b))
    host.add_edge(a, b)
    host.add_edge(12, 14)
    for v in (6, 8, 9, 10, 11):
        host.remove_edge(a if v % 2 == 0 else b, v)
    assert not list(planar_pairs(host))
    reduced = nx.contracted_nodes(host, 13, 14, self_loops=False)
    assert nx.node_connectivity(reduced) == 7 and list(planar_pairs(reduced)) == [(a, b)]
    check_model(host, search_model(host, 256, Random(34)))
    yield host, (a, b, 12)

    rng = Random(771203)
    for i, planar in enumerate(triangulations(12, rng)):
        remove_edges(planar, 2 * (i % 2), rng)
        for group, host, apex in attachments(planar, rng):
            if group == "control" or list(planar_pairs(host)):
                continue
            yield host, apex


def main():
    ico = nx.icosahedral_graph()
    join = ico.copy()
    join.add_edges_from((a, v) for a in (12, 13) for v in ico)
    join.add_edge(12, 13)
    assert nx.node_connectivity(join) == 7
    for u, v in ico.edges():
        reduced = nx.contracted_nodes(join, u, v, self_loops=False)
        assert nx.node_connectivity(reduced) < 7
    print("icosahedral join: 0 of 30 icosahedral edges seven-contractible")

    totals = Counter()
    for host, apex in hosts():
        assert nx.node_connectivity(host) == 7
        core = host.subgraph(set(host) - set(apex)).copy()
        faces = faces_of(core)
        predicted = {x: exceptional_edges(core, host, x, faces) for x in apex}
        candidates = set.union(*predicted.values())
        assert len(candidates) <= 6
        totals["tested hosts"] += 1
        totals["hosts with a geometric repair"] += bool(candidates)
        for u, v in core.edges():
            edge = tuple(sorted((u, v)))
            reduced_core = nx.contracted_nodes(core, u, v, self_loops=False)
            for x in apex:
                star = reduced_core.copy()
                image = {u if t == v else t for t in host[x] if t in core}
                star.add_edges_from((x, t) for t in image)
                assert nx.check_planarity(star)[0] == (edge in predicted[x])
                totals["one-apex planarity tests"] += 1
            if edge in candidates:
                totals["geometric repair edges"] += 1
                reduced_host = nx.contracted_nodes(host, u, v, self_loops=False)
                if nx.node_connectivity(reduced_host) >= 7:
                    assert list(planar_pairs(reduced_host))
                    totals["seven-contractible repair edges"] += 1
    for label, value in sorted(totals.items()):
        print(label, value)


if __name__ == "__main__":
    main()
