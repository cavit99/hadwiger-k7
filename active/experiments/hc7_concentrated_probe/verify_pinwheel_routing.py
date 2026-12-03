"""Check both 104-rung subdivisions in two explicit plane routing examples."""

from itertools import pairwise

import networkx as nx


RUNGS = 104
APICES = ("a", "b")


def annulus(feet):
    graph = nx.Graph()
    nx.add_cycle(graph, feet)
    nx.add_cycle(graph, ["D" + foot for foot in feet])
    graph.add_edges_from((foot, "D" + foot) for foot in feet)
    for i in range(RUNGS):
        graph.add_edges_from((apex, f"x{i}") for apex in APICES)
    return graph


def side_by_side():
    feet = [f"{toe}{i}" for i in range(RUNGS) for toe in "lmr"]
    graph = annulus(feet)
    outer, inner, rungs = [], [], []
    for i in range(RUNGS):
        following = (i + 1) % RUNGS
        rim = [f"n{i}_{j}" for j in range(5)]
        between = [f"q{i}_{j}" for j in range(5)]
        for j, neighbour in enumerate(rim):
            nx.add_path(graph, [neighbour, between[j], rim[(j + 1) % 5]])
            graph.add_edge(f"x{i}", neighbour)
        for neighbour, toe in zip(rim[:3], "lmr"):
            graph.add_edge(neighbour, f"{toe}{i}")
        # Each spoke triangle was subdivided on its opposite edge, so the
        # bypass uses three consecutive quadrilateral faces of the wheel.
        outer.append([rim[0], between[4], rim[4], between[3], rim[3],
                      between[2], rim[2], f"r{i}", f"l{following}",
                      f"n{following}_0"])
        inner.append([f"Dm{i}", f"Dr{i}", f"Dl{following}", f"Dm{following}"])
        rungs.append([rim[0], f"x{i}", rim[1], f"m{i}", f"Dm{i}"])
    return graph, (outer, inner, rungs)


def nested():
    first = [f"l{i}" for i in range(RUNGS)]
    last = [f"r{i}" for i in range(RUNGS)]
    far_arc = [f"{toe}{i}" for i in reversed(range(RUNGS)) for toe in "mr"]
    graph = annulus(first + far_arc)
    outer, inner, rungs = [], [], []
    for i in range(RUNGS):
        graph.add_edges_from((f"x{i}", f"{toe}{i}") for toe in "lmr")
        rungs.append([first[i], f"x{i}", last[i]])
        if i + 1 < RUNGS:
            outer.append([first[i], first[i + 1]])
            inner.append([last[i], f"m{i}", last[i + 1]])
    # Close each boundary path through its two extreme private rails.
    outer.append([first[-1], *("D" + foot for foot in reversed(first)), first[0]])
    inner.append([last[-1], *("D" + foot for foot in far_arc[1:]), last[0]])
    return graph, (outer, inner, rungs)


def is_marked_ladder(graph, certificate):
    outer, inner, rungs = certificate
    if any(len(paths) != RUNGS for paths in certificate) or any(not p for p in rungs):
        return False
    branches = {end for p in rungs for end in (p[0], p[-1])}
    if len(branches) != 2 * RUNGS or branches.intersection(APICES):
        return False
    occupied = branches.union(APICES)
    for i, rung in enumerate(rungs):
        head = f"x{i}"
        if head not in rung[1:-1] or any(not graph.has_edge(head, a) for a in APICES):
            return False
        following = rungs[(i + 1) % RUNGS]
        for path, start, end in ((rung, rung[0], rung[-1]),
                                 (outer[i], rung[0], following[0]),
                                 (inner[i], rung[-1], following[-1])):
            if len(path) < 2 or (path[0], path[-1]) != (start, end):
                return False
            if len(set(path)) != len(path) or not occupied.isdisjoint(path[1:-1]):
                return False
            if any(not graph.has_edge(u, v) for u, v in pairwise(path)):
                return False
            occupied.update(path[1:-1])
    return True


def main():
    for build in (side_by_side, nested):
        graph, certificate = build()
        assert nx.check_planarity(graph.subgraph(set(graph) - set(APICES)))[0]
        assert is_marked_ladder(graph, certificate)
        for edge in (("a", "x52"), ("l0", "Dl0") if build is nested else ("n0_4", "q0_4")):
            broken = graph.copy()
            broken.remove_edge(*edge)
            assert not is_marked_ladder(broken, certificate)
    graph, (outer, inner, rungs) = side_by_side()
    # This alternative outer path uses existing edges but steals a rung interior.
    overlapping = [outer[0][:1] + ["x0"] + outer[0][2:], *outer[1:]]
    assert nx.is_path(graph, overlapping[0])
    assert not is_marked_ladder(graph, (overlapping, inner, rungs))
    print("PASS: 2 marked 104-rung subdivisions and 5 negative mutations")


if __name__ == "__main__":
    main()
