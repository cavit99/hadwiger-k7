"""Deterministic fixtures for the finite encodings; run with uv run python3."""

import json
import random
from pathlib import Path
from tempfile import TemporaryDirectory

import networkx as nx

from solver import Formula, Master, check_proof, coloring, full_graph, kminor, minimal_support, parse_core, require, static_conditions, unsat_proof, valid_color, valid_model
from sat_certificates import gzwrite


def main():
    a = nx.complete_graph(7)
    require(coloring(a,6) is None,"K7 colouring")
    require(valid_model(a,kminor(a,shortcut=False)),"K7 model")
    a.remove_edge(0,1)
    require(valid_color(a,coloring(a,6),6) and kminor(a,shortcut=False) is None,"K7-e")
    a.add_edges_from([(0,7),(7,1)])
    require(valid_model(a,kminor(a,shortcut=False)),"topological K7")
    require(kminor(nx.complete_multipartite_graph(2,2,2,2),shortcut=False) is None,"cross-polytope")
    core = nx.complete_graph(6)
    g = full_graph(core,list(core),[0,1,2,3])
    bags = [[v] for v in range(7)]
    require(minimal_support(core,g,bags)==[list(core),[]],"fixed-model minimum support")
    with TemporaryDirectory() as temp:
        p=Path(temp)/"proof.gz"
        for clauses in [([1],[-1]),([1,2],[-1,2],[1,-2],[-1,-2]),([],)]:
            f=Formula(2)
            f.clauses=list(map(list,clauses))
            unsat_proof(f,p)
            check_proof(f,p)
        f=Formula(1)
        f.add([1])
        gzwrite(p,b"0\n")
        try:
            check_proof(f,p)
        except ValueError:
            pass
        else:
            raise ValueError("false UNSAT accepted")
    # A six-vertex core is enough for a unit fixture of the unrestricted crossing rule.
    core=nx.cycle_graph(6)
    master=Master(core,[[0,1],[2],[3],[4],[5]])
    require(master.crossing([2,5],[0,1])==[1,2,7,8],"either root can repair this separator")
    master.close()
    seeds=json.loads(Path(__file__).with_name("cores.json").read_text())
    for seed in seeds:
        if seed["name"] in {"double-torus-apex", "double-torus-rerouted"}:
            core=parse_core(seed)
            require([1] in seed["rows"] and core.degree(7)==6, "missing forced attachments")
            bags=[[0],[1],[9],[2,4],[3,5],[6,8],[7,len(core)]]
            require(valid_model(full_graph(core,[1,7],[]),bags), "two-edge minor failed")
    seed=seeds[0]
    core=parse_core(seed)
    master=Master(core,seed["rows"])
    rng=random.Random(7919)
    passed=failed=0
    examples=[master.pick()]
    examples.extend([rng.sample(list(core),rng.randint(6,len(core))) for _ in range(2)] for _ in range(128))
    for a,b in examples:
        allowed=static_conditions(full_graph(core,a,b),seed["rows"])
        require(master.admit(a,b)==allowed,"static master and graph predicates disagree")
        if allowed:
            passed+=1
        else:
            failed+=1
    require(passed and failed,"differential fixtures lack both answers")
    master.close()
    print(f"Verified colouring, exact positive/negative minors, support, two-root cuts, forced double-torus minors, DRAT, and {passed}+{failed} differential master fixtures.")


if __name__ == "__main__":
    main()
