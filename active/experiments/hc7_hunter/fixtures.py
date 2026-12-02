"""Export exact fixtures from the existing repository generators."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[3]


def load(path):
    with redirect_stdout(StringIO()):
        return runpy.run_path(str(ROOT / path))


def emit(name, order, edges):
    pairs = sorted({tuple(sorted(pair)) for pair in edges})
    print(name, order, len(pairs))
    for pair in pairs:
        print(*pair)


def main():
    source = load("barriers/hc7_degree7_three_kempe_models_verify.py")
    hosts = {}
    for name, case in source["CASES"].items():
        rows = source["graph"](case)
        hosts[name] = {(u, v) for u, row in enumerate(rows) for v in row if u < v}
        emit(name, len(rows), hosts[name])
    split_clique = load("barriers/hc7_split_clique_all_responses_verify.py")["build_graph"]()
    emit("H1_4connected", len(split_clique), split_clique.edges)
    two_root = load("active/hc7_two_root_kempe_minimum_verify.py")["graphs"]()[2]
    emit("two_root_34", len(two_root), two_root.edges)
    fixed_edge = load("active/hc7_fixed_edge_colour_class_verify.py")["graph"]()
    emit("fixed_edge_36", len(fixed_edge), fixed_edge.edges)
    labels = {v: v if 8 <= v <= 14 else v + (27 if v < 8 else 20) for v in range(27)}
    glued = hosts["H2"] | {(labels[u], labels[v]) for u, v in hosts["H3"]}
    emit("H2_H3_gluing_47", 47, glued)
    ico = load("barriers/hc7_two_root_kempe_class_icosahedron_barrier_verify.py")
    emit("apex_icosahedron_13", 13, ico["ICO_EDGES"] | {(v, 12) for v in range(12)})


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("usage: fixtures.py")
    main()
