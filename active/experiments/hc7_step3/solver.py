"""Two nonadjacent roots over a six-chromatic core, exact SAT and replayable cuts."""

import argparse
from collections import Counter
from itertools import combinations
import gzip
import hashlib
import json
from pathlib import Path
import re

import networkx as nx
from pysat.solvers import Solver

from sat_certificates import Formula, check_proof, gzwrite, unsat_proof


def require(test, message):
    if not test:
        raise ValueError(message)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def adj_masks(graph):
    return [sum(1 << w for w in graph[v]) for v in range(len(graph))]


def independent_sets(adj, available, size):
    if size == 0:
        yield ()
        return
    while available.bit_count() >= size:
        bit = available & -available
        available ^= bit
        v = bit.bit_length() - 1
        for tail in independent_sets(adj, available & ~adj[v], size-1):
            yield (v,) + tail


def color_formula(graph, k):
    f = Formula()
    labels = [[f.variable() for _ in range(k)] for _ in graph]
    for row in labels:
        f.exactly_one(row)
    for v, w in sorted(graph.edges()):
        for c in range(k):
            f.add([-labels[v][c], -labels[w][c]])
    clique = max((sorted(C) for C in nx.find_cliques(graph)), key=lambda C: (len(C), C))
    if len(clique) > k:
        f.add([])
    else:
        for c, v in enumerate(clique):
            f.add([labels[v][c]])
    return f, labels


def coloring(graph, k):
    f, labels = color_formula(graph, k)
    with Solver(name="g4", bootstrap_with=f.clauses) as sat:
        if not sat.solve():
            return None
        true = set(sat.get_model())
        return [next(c for c, var in enumerate(row) if var in true) for row in labels]


def valid_color(graph, colors, k):
    return len(colors) == len(graph) and all(type(c) is int and 0 <= c < k for c in colors) and all(
        colors[v] != colors[w] for v,w in graph.edges())


def valid_model(graph, bags, k=7):
    if len(bags) != k or any(not b or len(set(b)) != len(b) for b in bags):
        return False
    used = [v for b in bags for v in b]
    if len(used) != len(set(used)) or not set(used) <= set(graph):
        return False
    return all(nx.is_connected(graph.subgraph(bag)) for bag in bags) and all(
        any(graph.has_edge(v,w) for v in a for w in b) for a,b in combinations(bags,2))


def small_bag_model(graph, k):
    """A positive-only shortcut. A work limit hands the instance to the complete oracle."""
    adj = adj_masks(graph)
    sets = [1 << v for v in range(len(graph))]
    sets.extend((1 << v) | (1 << w) for v,w in sorted(graph.edges()))
    boundaries = [0] * len(sets)
    for i, bag in enumerate(sets):
        for v in vertices(bag):
            boundaries[i] |= adj[v]
    compat = [0] * len(sets)
    for i, a in enumerate(sets):
        for j in range(i + 1, len(sets)):
            if not a & sets[j] and boundaries[i] & sets[j]:
                compat[i] |= 1 << j
    work = 0

    def search(candidates, need):
        nonlocal work
        if not need:
            return []
        while candidates.bit_count() >= need and work < 12000:
            bit = candidates & -candidates
            candidates ^= bit
            i = bit.bit_length() - 1
            work += 1
            tail = search(candidates & compat[i], need-1)
            if tail is not None:
                return [list(vertices(sets[i]))] + tail
        return None

    return search((1 << len(sets)) - 1, k)


def minor_formula(graph, k):
    """Disjoint nonempty bags, actual contacts and a parent forest with strict ranks."""
    n = len(graph)
    f = Formula()
    bag = [[f.variable() for _ in range(k)] for _ in range(n)]
    for v in range(n):
        # Unused vertices are allowed, including in a disconnected host.
        for i,j in combinations(range(k),2):
            f.add([-bag[v][i], -bag[v][j]])
        # Canonical bag order by minimum vertex.
        for i in range(1,k):
            f.add([-bag[v][i]] + [bag[u][i-1] for u in range(v)])
    for i in range(k):
        f.add([bag[v][i] for v in range(n)])
    edges = sorted(tuple(sorted(e)) for e in graph.edges())
    for i,j in combinations(range(k),2):
        contacts = []
        for x,y in edges:
            for u,v in ((x,y),(y,x)):
                c = f.variable()
                f.add([-c,bag[u][i]])
                f.add([-c,bag[v][j]])
                contacts.append(c)
        f.add(contacts)
    ranks = [[f.variable() for _ in range(n-1)] for _ in range(n)]
    for row in ranks:
        for lo,hi in zip(row,row[1:]):
            f.add([-hi,lo])
    for v in range(n):
        parents = []
        for u in sorted(graph[v]):
            p = f.variable()
            parents.append(p)
            for i in range(k):
                f.add([-p,-bag[v][i],bag[u][i]])
            f.add([-p,ranks[v][0]])
            for lo,hi in zip(ranks[u],ranks[v][1:]):
                f.add([-p,-lo,hi])
            f.add([-p,-ranks[u][-1]])
        has_parent = f.variable()
        f.add([-has_parent] + parents)
        for i in range(k):
            for u in range(v):
                f.add([-bag[v][i],-bag[u][i],has_parent])
    return f, bag


def kminor(graph, k=7, shortcut=True):
    if shortcut and len(graph) >= k:
        bags = small_bag_model(graph, k)
        if bags is not None:
            return bags
    if len(graph) < k:
        return None
    f, labels = minor_formula(graph,k)
    with Solver(name="g4", bootstrap_with=f.clauses) as sat:
        if not sat.solve():
            return None
        true = set(sat.get_model())
    bags = [[v for v in graph if labels[v][i] in true] for i in range(k)]
    require(valid_model(graph,bags,k), "SAT minor failed witness verification")
    return bags


def shrink_model(graph, bags):
    bags = [list(b) for b in bags]
    for bag in bags:
        for v in bag.copy():
            if len(bag) == 1:
                break
            bag.remove(v)
            if not valid_model(graph,bags,len(bags)):
                bag.append(v)
    return [sorted(b) for b in bags]


def full_graph(core, a, b):
    m = len(core)
    g = core.copy()
    g.add_nodes_from([m,m+1])
    g.add_edges_from((m,v) for v in a)
    g.add_edges_from((m+1,v) for v in b)
    return g


def single_root_graph(core, attachment):
    g = core.copy()
    g.add_node(len(core))
    g.add_edges_from((len(core), v) for v in attachment)
    return g


def minimal_support(core, graph, bags):
    m = len(core)
    g = graph.copy()
    for r in (m,m+1):
        for v in sorted(g[r]):
            g.remove_edge(r,v)
            if not valid_model(g,bags):
                g.add_edge(r,v)
    return [sorted(g[r]) for r in (m,m+1)]


def parse_core(seed):
    m = seed["n"]
    require(type(m) is int and 11 <= m <= 26, "core order outside 11..26")
    require(re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_-]*",seed["name"]), "invalid core identifier")
    graph = nx.Graph()
    graph.add_nodes_from(range(m))
    for pair in seed["edges"]:
        require(len(pair)==2 and all(type(v) is int and 0 <= v < m for v in pair), "invalid core edge")
        a,b = pair
        require(a != b and not graph.has_edge(a,b),"loop or duplicate edge")
        graph.add_edge(a,b)
    rows = seed["rows"]
    require(len(rows)==5 and sorted(v for row in rows for v in row)==list(range(m)), "rows do not partition core")
    require(valid_model(graph,rows,5), "rows do not model K5")
    return graph


class Master:
    def __init__(self, core, rows):
        self.core = core
        self.rows = rows
        self.m = m = len(core)
        self.f = f = Formula(2*m)
        self.x = [[1+r*m+v for v in range(m)] for r in (0,1)]
        for xs in self.x:
            f.bound(xs,7,lower=True)
            for row in rows:
                f.add(xs[v] for v in row)
        for v in core:
            f.bound([xs[v] for xs in self.x],7-core.degree(v),lower=True)
        all_lits = self.x[0] + self.x[1]
        n = m+2
        f.bound(all_lits,(7*n+1)//2-core.number_of_edges(),lower=True)
        f.bound(all_lits,5*n-15-core.number_of_edges(),lower=False)
        adj = adj_masks(core)
        full = (1<<m)-1
        if next(independent_sets(adj,full,3),None) is None:
            # Every possible independent triple either uses both roots or one root.
            terms = [[-self.x[0][v],-self.x[1][v]] for v in range(m)]
            for pair in independent_sets(adj,full,2):
                for xs in self.x:
                    terms.append([-xs[v] for v in pair])
            witnesses = []
            for literals in terms:
                q = f.variable()
                f.clauses.extend([[-q,lit] for lit in literals])
                witnesses.append(q)
            f.add(witnesses)
        # For root r, |N(r) minus I| >= 5 for every maximal independent core set I.
        independent = sorted(tuple(sorted(C)) for C in nx.find_cliques(nx.complement(core)))
        for xs in self.x:
            for group in independent:
                f.bound([xs[v] for v in range(m) if v not in group],5,lower=True)
        # At core v, fix both attachment bits and the subset of these roots in
        # a forbidden independent set of size degree(v)-4. It survives precisely
        # when all chosen roots avoid the necessary core vertices.
        for v in range(m):
            for presence in range(4):
                d = core.degree(v)+presence.bit_count()
                undo = [(-lit[v] if presence & (1<<r) else lit[v]) for r,lit in enumerate(self.x)]
                for chosen in range(4):
                    if chosen & ~presence:
                        continue
                    needed = d-4-chosen.bit_count()
                    # Under the minimum-degree conditions only positive sizes occur.
                    if needed < 0:
                        f.add(undo)
                        continue
                    for group in independent_sets(adj,adj[v],needed):
                        f.add(undo+[xs[w] for r,xs in enumerate(self.x) if chosen & (1<<r) for w in group])
        self.sat = Solver(name="g4",bootstrap_with=f.clauses)

    def close(self):
        self.sat.delete()

    def pick(self):
        if not self.sat.solve():
            return None
        positive = set(self.sat.get_model())
        return [[i for i,x in enumerate(xs) if x in positive] for xs in self.x]

    def admit(self, a,b):
        return self.sat.solve(assumptions=[x if v in part else -x for xs,part in zip(self.x,(a,b))
                                          for v,x in enumerate(xs)])

    def crossing(self, separator, shore):
        S,U = set(separator),set(shore)
        return [self.x[r][v] for r in (0,1) if self.m+r not in S for v in range(self.m)
                if v not in S and ((self.m+r in U) != (v in U))]

    def cut(self, record):
        before = len(self.f.clauses)
        if "colors" in record:
            selector = self.f.variable()
            for r,xs in enumerate(self.x):
                for c in range(6):
                    self.f.add([selector if r else -selector]+[x for v,x in enumerate(xs) if record["colors"][v] == c])
        if "bags" in record:
            self.f.add([-self.x[r][v] for r,s in enumerate(record["support"]) for v in s])
        if "cut" in record:
            self.f.add(self.crossing(record["cut"]["separator"],record["cut"]["shore"]))
        for clause in self.f.clauses[before:]:
            self.sat.add_clause(clause)


def static_conditions(graph, rows):
    n = len(graph)
    if not ((7*n + 1)//2 <= graph.number_of_edges() <= 5*n - 15):
        return False
    if any(d < 7 for _, d in graph.degree()):
        return False
    if not all(any(graph.has_edge(r,v) for v in row) for row in rows for r in (n-2,n-1)):
        return False
    adj = adj_masks(graph)
    if next(independent_sets(adj,(1<<n)-1,3),None) is None:
        return False
    return all(next(independent_sets(adj,adj[v],graph.degree(v)-4),None) is None for v in graph)


def check_candidate(core, master, k, record, confirm_chi):
    a,b = record["a"],record["b"]
    for part in (a,b):
        require(part == sorted(set(part)) and all(type(v) is int and 0<=v<len(core) for v in part),"invalid attachment")
    require(master.admit(a,b),"master did not admit the recorded assignment")
    graph = full_graph(core,a,b)
    require(static_conditions(graph,master.rows),"direct structural test rejected the master assignment")
    if "colors" in record:
        require("bags" not in record and "cut" not in record and valid_color(graph,record["colors"],6), "invalid colouring")
        return
    if confirm_chi:
        require(coloring(graph,6) is None,"falsely reported chromatic obstruction")
    if "root_colors" in record:
        require(len(record["root_colors"]) == 2, "invalid root deletion data")
        for part, colors in zip((a,b),record["root_colors"]):
            single = single_root_graph(core,part)
            if colors is None:
                if confirm_chi:
                    require(coloring(single,6) is None, "false one-root obstruction")
            else:
                require(valid_color(single,colors,6), "bad one-root colouring")
    if "bags" in record:
        bags = record["bags"]
        require(valid_model(graph,bags),"invalid minor")
        x,y = record["support"]
        require(set(x)<=set(a) and set(y)<=set(b),"support outside proposal")
        g = full_graph(core,x,y)
        require(valid_model(g,bags),"invalid supported minor")
        for r,part in enumerate((x,y)):
            for v in part:
                g.remove_edge(len(core)+r,v)
                require(not valid_model(g,bags),"support not inclusion-minimal for saved bags")
                g.add_edge(len(core)+r,v)
    if "cut" in record:
        S,U = map(set,(record["cut"]["separator"],record["cut"]["shore"]))
        V=set(graph)-S-U
        require(len(S)<k and U and V and not (U&S) and S|U|V == set(graph),"invalid separator")
        require(not any(graph.has_edge(u,v) for u in U for v in V),"edge crosses recorded cut")
    require("bags" in record or record.get("status")=="counterexample","missing minor result")


def write_line(file, record):
    file.write(json.dumps(record,sort_keys=True,separators=(",",":"))+"\n")
    file.flush()


def seed_hash(seed):
    return hashlib.sha256(json.dumps(seed,sort_keys=True,separators=(",",":")).encode()).hexdigest()


def run(seed, out, k, max_steps):
    from os import replace
    core = parse_core(seed)
    m = len(core)
    stem = seed["name"]+f".k{k}"
    partial = out/(stem+".partial.jsonl")
    archive = out/(stem+".jsonl.gz")
    if archive.exists():
        print(stem, "already finished", flush=True)
        return
    master = Master(core,seed["rows"])
    try:
        stats = Counter()
        if partial.exists():
            with partial.open() as src:
                header = json.loads(next(src))
                require(header["seed_hash"]==seed_hash(seed) and header["connectivity"]==k,"incompatible partial run")
                for line in src:
                    record = json.loads(line)
                    require(record["type"]=="candidate","non-resumable final record")
                    check_candidate(core,master,k,record,False)
                    master.cut(record)
                    stats["steps"]+=1
                    stats["color" if "colors" in record else "minor"]+=1
                    if "cut" in record:
                        stats["connectivity"]+=1
        else:
            c = coloring(core,6)
            require(c is not None and coloring(core,5) is None and nx.node_connectivity(core)>=5,"invalid chromatic/connectivity seed")
            with partial.open("x") as handle:
                write_line(handle,{"type":"header","version":1,"name":seed["name"],"seed_hash":seed_hash(seed),
                                   "connectivity":k,"core_colors":c,"base_clauses":len(master.f.clauses)})
        with partial.open("a") as handle:
            while max_steps is None or stats["steps"]<max_steps:
                attached=master.pick()
                if attached is None:
                    cert=unsat_proof(master.f,out/(stem+".drat.gz"))
                    write_line(handle,{"type":"final","status":"exhausted","counts":dict(stats),"certificate":cert})
                    break
                a,b=attached
                graph=full_graph(core,a,b)
                c=coloring(graph,6)
                record={"type":"candidate","a":a,"b":b}
                if c is not None:
                    record["colors"]=c
                    stats["color"]+=1
                else:
                    record["root_colors"]=[coloring(single_root_graph(core,s),6) for s in (a,b)]
                    cut=sorted(nx.minimum_node_cut(graph))
                    record["kappa"]=len(cut)
                    if len(cut)<k:
                        rest=graph.subgraph(set(graph)-set(cut))
                        shore=min((sorted(C) for C in nx.connected_components(rest)),key=lambda C:(len(C),C))
                        record["cut"]={"separator":cut,"shore":shore}
                        stats["connectivity"]+=1
                    bags=kminor(graph)
                    if bags is None:
                        record["status"]="counterexample"
                        colour_cnf,_=color_formula(graph,6)
                        minor_cnf,_=minor_formula(graph,7)
                        record["chi_proof"]=unsat_proof(colour_cnf,out/(stem+".colour.drat.gz"))
                        record["minor_proof"]=unsat_proof(minor_cnf,out/(stem+".minor.drat.gz"))
                        check_proof(colour_cnf,out/record["chi_proof"]["proof"])
                        check_proof(minor_cnf,out/record["minor_proof"]["proof"])
                        write_line(handle,record)
                        write_line(handle,{"type":"final","status":"counterexample","counts":dict(stats)})
                        break
                    record["bags"]=shrink_model(graph,bags)
                    record["support"]=minimal_support(core,graph,record["bags"])
                    stats["minor"]+=1
                check_candidate(core,master,k,record,False)
                write_line(handle,record)
                master.cut(record)
                stats["steps"]+=1
            else:
                print(stem,"partial",dict(stats),flush=True)
                return
        tmp=out/(stem+".jsonl.gz.new")
        gzwrite(tmp,partial.read_bytes())
        replace(tmp,archive)
        partial.unlink()
        print(stem,"finished",dict(stats),flush=True)
    finally:
        master.close()


def replay(seed, archive):
    core=parse_core(seed)
    with gzip.open(archive,"rt") as handle:
        head=json.loads(next(handle))
        require(head["type"]=="header" and head["version"]==1 and head["seed_hash"]==seed_hash(seed),"bad header")
        k=head["connectivity"]
        require(head["name"]==seed["name"] and archive.name==f"{seed['name']}.k{k}.jsonl.gz", "wrong named family or threshold")
        require(k in (6,7) and nx.node_connectivity(core)>=5 and valid_color(core,head["core_colors"],6)
                and coloring(core,5) is None,"core certificate failed")
        master=Master(core,seed["rows"])
        try:
            require(head["base_clauses"]==len(master.f.clauses),"base CNF discrepancy")
            stats=Counter()
            cex=False
            for line in handle:
                record=json.loads(line)
                if record["type"]=="final":
                    require(not handle.read().strip(),"records after final")
                    if record["status"]=="counterexample":
                        require(cex,"missing counterexample")
                    else:
                        require(record["status"]=="exhausted" and record["counts"]==dict(stats),"bad final count")
                        cert=record["certificate"]
                        require(cert["cnf"]==master.f.fingerprint(),"final CNF digest mismatch")
                        require(cert["variables"]==master.f.pool.top and cert["clauses"]==len(master.f.clauses),
                                "final CNF size mismatch")
                        require(cert["proof"]==f"{seed['name']}.k{k}.drat.gz", "wrong exhaustion proof name")
                        proof_path=archive.parent/cert["proof"]
                        with gzip.open(proof_path,"rb") as proof:
                            require(sum(1 for _ in proof)==cert["proof_lines"], "wrong exhaustion proof length")
                        check_proof(master.f,proof_path)
                    return
                require(record["type"]=="candidate" and not cex,"bad record")
                check_candidate(core,master,k,record,True)
                if record.get("status")=="counterexample":
                    g=full_graph(core,record["a"],record["b"])
                    for f,cert in [(color_formula(g,6)[0],record["chi_proof"]), (minor_formula(g,7)[0],record["minor_proof"])]:
                        require(cert["cnf"]==f.fingerprint(),"counterexample digest mismatch")
                        check_proof(f,archive.parent/cert["proof"])
                    cex=True
                    continue
                if "kappa" in record:
                    require(nx.node_connectivity(full_graph(core,record["a"],record["b"]))==record["kappa"],"wrong connectivity")
                master.cut(record)
                stats["steps"]+=1
                stats["color" if "colors" in record else "minor"]+=1
                if "cut" in record:
                    stats["connectivity"]+=1
            raise ValueError("missing final record")
        finally:
            master.close()


def planted_record(seed, output, write_proofs):
    """Check the distinguished assignment against the fixed-graph witnesses at both thresholds."""
    core = parse_core(seed)
    a, b = seed["example"]
    graph = full_graph(core, a, b)
    rows = seed["rows"]
    require(static_conditions(graph, rows), "planted assignment fails a structural filter")
    kappa = nx.node_connectivity(graph)
    require(kappa >= 7, "planted example must attain seven-connectivity")
    m = len(core)
    record = {"name": seed["name"], "seed_hash": seed_hash(seed), "a": a, "b": b,
              "order": len(graph), "edges": graph.number_of_edges(),
              "delta": min(dict(graph.degree()).values()), "kappa": kappa,
              "row_hits": [[sorted(set(part) & set(row)) for row in rows] for part in (a, b)],
              "independent_triple": list(next(independent_sets(adj_masks(graph), (1 << len(graph))-1, 3))),
              "one_root_label": m, "six_colours": {}, "coverage": {}}
    for name, projected in [("G", graph), ("J_plus_a", single_root_graph(core, a)),
                            ("J_plus_b", single_root_graph(core, b))]:
        colours = coloring(projected, 6)
        if colours is not None:
            require(valid_color(projected, colours, 6), "invalid planted colouring")
            obstruction = {"colors": colours}
        else:
            clique = next((sorted(c)[:7] for c in nx.find_cliques(projected) if len(c) >= 7), None)
            if clique is not None:
                require(valid_model(projected, [[v] for v in clique]), "invalid planted clique")
                obstruction = {"clique": clique}
            else:
                formula, _ = color_formula(projected, 6)
                path = output / f"{seed['name']}.example.{name}.colour.drat.gz"
                if write_proofs:
                    unsat_proof(formula, path)
                check_proof(formula, path)
                obstruction = {"unsat_proof": path.name, "cnf": formula.fingerprint()}
        record["six_colours"][name] = obstruction
    require("colors" not in record["six_colours"]["G"], "planted example must be seven-chromatic")
    for k in (6, 7):
        archive = output / f"{seed['name']}.k{k}.jsonl.gz"
        covered = []
        with gzip.open(archive, "rt") as handle:
            head = json.loads(next(handle))
            require(head["seed_hash"] == seed_hash(seed) and head["connectivity"] == k, "wrong planted archive")
            upper = head["core_colors"] + [6, 6]
            require(valid_color(graph, upper, 7), "invalid seven-colouring of the planted graph")
            record["seven_colors"] = upper
            for index, line in enumerate(handle, 1):
                candidate = json.loads(line)
                if "bags" not in candidate:
                    continue
                x, y = candidate["support"]
                if set(x) <= set(a) and set(y) <= set(b):
                    bags = candidate["bags"]
                    require(valid_model(full_graph(core, x, y), bags) and valid_model(graph, bags),
                            "recorded minor does not cover the planted graph")
                    covered.append({"candidate": index, "bags": bags, "support": [x, y]})
        require(covered, "no saved minor covers the planted graph")
        record["coverage"][str(k)] = covered
    return record


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=["run","replay","examples"])
    p.add_argument("seeds",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--connectivity",choices=(6,7),type=int)
    p.add_argument("--core",action="append")
    p.add_argument("--max-steps",type=int)
    args=p.parse_args()
    seeds=json.loads(args.seeds.read_text())
    table={s["name"]:s for s in seeds}
    require(len(table)==len(seeds),"duplicate seed name")
    selected=[table[n] for n in args.core] if args.core else seeds
    args.output.mkdir(parents=True,exist_ok=True)
    if args.mode=="run":
        require(args.connectivity is not None,"specify --connectivity")
        for seed in selected:
            run(seed,args.output,args.connectivity,args.max_steps)
    elif args.mode=="examples":
        for seed in selected:
            if "example" in seed:
                path=args.output/(seed["name"]+".example.json")
                path.write_text(json.dumps(planted_record(seed,args.output,True),indent=2)+"\n")
                print("saved",path.name,flush=True)
    else:
        for seed in selected:
            for k in [args.connectivity] if args.connectivity else [6,7]:
                f=args.output/(seed["name"]+f".k{k}.jsonl.gz")
                require(f.exists(),f"missing archive {f}")
                replay(seed,f)
                print("verified",f.name,flush=True)
            if "example" in seed and args.connectivity is None:
                example_path=args.output/(seed["name"]+".example.json")
                require(json.loads(example_path.read_text())==planted_record(seed,args.output,False),"planted example mismatch")
                print("verified",example_path.name,flush=True)


if __name__=="__main__":
    main()
