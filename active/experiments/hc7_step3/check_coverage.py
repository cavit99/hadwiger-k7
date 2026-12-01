"""Independently test semantic coverage of the saved attachment witnesses."""

import argparse
import gzip
import itertools
import json
from pathlib import Path

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def proper(graph, colors, k):
    return len(colors) == len(graph) and all(type(c) is int and 0 <= c < k for c in colors) and all(
        colors[u] != colors[v] for u, v in graph.edges)


def colourable(graph, k):
    """Backtrack over colour classes, trying only one as-yet unused colour."""
    assigned = {}
    def visit(used):
        if len(assigned) == len(graph):
            return True
        options = {}
        for v in graph:
            if v not in assigned:
                banned = {assigned[w] for w in graph[v] if w in assigned}
                options[v] = [c for c in range(min(used + 1, k)) if c not in banned]
        v = min(options, key=lambda u: (len(options[u]), -graph.degree(u), u))
        for c in options[v]:
            assigned[v] = c
            if visit(max(used, c + 1)):
                return True
            del assigned[v]
        return False
    return visit(0)


def model(graph, bags, size):
    if len(bags) != size or any(not bag or len(bag) != len(set(bag)) for bag in bags):
        return False
    flat = [v for bag in bags for v in bag]
    if len(set(flat)) != len(flat) or not set(flat) <= set(graph):
        return False
    return all(nx.is_connected(graph.subgraph(b)) for b in bags) and all(
        nx.cut_size(graph, left, right) > 0 for left, right in itertools.combinations(bags, 2))


def extend(j, parts):
    g = j.copy()
    for root, part in enumerate(parts, len(j)):
        g.add_node(root)
        g.add_edges_from((root, v) for v in part)
    return g


class Remaining:
    """A fresh cardinality encoding with no imports from the search or DRAT checker."""
    def __init__(self, j, rows):
        self.pool = IDPool()
        self.clauses = []
        defined_union = set()
        self.roots = (len(j), len(j) + 1)
        self.bits = {r: {v: self.pool.id((r, v)) for v in j} for r in self.roots}
        for bits in self.bits.values():
            self.atleast(bits.values(), 7)
            self.clauses.extend([[bits[v] for v in row] for row in rows])
        all_bits = [x for bits in self.bits.values() for x in bits.values()]
        n = len(j) + 2
        self.atleast(all_bits, (7*n + 1)//2 - j.number_of_edges())
        maximum = 5*n - 15 - j.number_of_edges()
        self.atleast([-x for x in all_bits], len(all_bits) - maximum)
        for v in j:
            self.atleast([self.bits[r][v] for r in self.roots], 7 - j.degree(v))
        # An independent triple in the edgeless-root template must survive.
        options = []
        unrestricted = False
        for triple in itertools.combinations([*j, *self.roots], 3):
            old = set(triple) & set(j)
            if j.subgraph(old).number_of_edges():
                continue
            avoid = [-self.bits[r][v] for r in self.roots if r in triple for v in old]
            if not avoid:
                unrestricted = True
                break
            selector = self.pool.id()
            self.clauses.extend([[-selector, x] for x in avoid])
            options.append(selector)
        if not unrestricted:
            self.clauses.append(options)
        complement = nx.complement(j)
        for independent in nx.find_cliques(complement):
            for bits in self.bits.values():
                self.atleast([bits[v] for v in j if v not in independent], 5)
        for v in j:
            # For every possible independent subset P of adjacent roots, extend
            # its old vertices inside a maximal stable set I of the old N(v).
            # Outside that independent set count old neighbours outside I, those
            # in I hit by P, and adjacent roots outside P. At least five must remain.
            for group in nx.find_cliques(complement.subgraph(j[v])):
                for size in range(3):
                    for selected in itertools.combinations(self.roots, size):
                        count = [self.bits[r][v] for r in self.roots if r not in selected]
                        for w in group:
                            inputs = [self.bits[r][w] for r in selected]
                            if len(inputs) == 1:
                                count.append(inputs[0])
                            elif len(inputs) == 2:
                                z = self.pool.id(('either', w))
                                if z not in defined_union:
                                    self.clauses.extend([[-z, *inputs], *[[-x, z] for x in inputs]])
                                    defined_union.add(z)
                                count.append(z)
                        guard = [-self.bits[r][v] for r in selected]
                        self.atleast(count, 5 - (j.degree(v) - len(group)), guard)

    def atleast(self, bits, k, guard=()):
        bits = list(bits)
        if k <= 0:
            return
        if k > len(bits):
            self.clauses.append(list(guard))
            return
        clauses = CardEnc.atleast(bits, k, vpool=self.pool, encoding=EncType.totalizer).clauses
        self.clauses.extend([*guard, *c] for c in clauses)

    def exclude_witness(self, rec, j, k):
        a, b = self.roots
        if 'colors' in rec:
            colors = rec['colors']
            for i, h in itertools.product(range(6), repeat=2):
                self.clauses.append([self.bits[a][v] for v in j if colors[v] == i] +
                                    [self.bits[b][v] for v in j if colors[v] == h])
        if 'support' in rec:
            self.clauses.append([-self.bits[r][v] for r, part in zip(self.roots, rec['support']) for v in part])
        if 'cut' in rec:
            deleted, side = (set(rec['cut'][key]) for key in ('separator', 'shore'))
            opposite = set([*j, a, b]) - deleted - side
            assert len(deleted) < k and side and opposite and not side & deleted
            assert not nx.cut_size(extend(j, [rec['a'], rec['b']]), side, opposite)
            self.clauses.append([self.bits[r][v] for r in self.roots for v in j
                                 if (r in side and v in opposite) or (r in opposite and v in side)])


def check(seed, directory, k):
    j = nx.Graph()
    j.add_nodes_from(range(seed['n']))
    j.add_edges_from(seed['edges'])
    rows = seed['rows']
    assert len(j.edges) == len(seed['edges']) and not nx.number_of_selfloops(j)
    assert sorted(itertools.chain.from_iterable(rows)) == list(range(len(j))) and model(j, rows, 5)
    assert nx.node_connectivity(j) >= 5 and not colourable(j, 5)
    remaining = Remaining(j, rows)
    stem = seed['name'] + f'.k{k}'
    with gzip.open(directory / (stem + '.jsonl.gz'), 'rt') as src:
        records = list(map(json.loads, src))
    header, final = records[0], records[-1]
    assert header['name'] == seed['name'] and header['connectivity'] == k
    assert proper(j, header['core_colors'], 6) and final['status'] == 'exhausted'
    for rec in records[1:-1]:
        assert rec['type'] == 'candidate'
        parts = [rec['a'], rec['b']]
        assert all(len(p) == len(set(p)) and set(p) <= set(j) for p in parts)
        g = extend(j, parts)
        if 'colors' in rec:
            assert proper(g, rec['colors'], 6)
        else:
            assert not colourable(g, 6) and nx.node_connectivity(g) == rec['kappa']
            for part, colors in zip(parts, rec['root_colors'], strict=True):
                single = extend(j, [part])
                assert (not colourable(single, 6)) if colors is None else proper(single, colors, 6)
            assert all(set(p) <= set(full) for p, full in zip(rec['support'], parts))
            support = extend(j, rec['support'])
            assert model(support, rec['bags'], 7)
            for r, part in zip(remaining.roots, rec['support']):
                for v in part:
                    support.remove_edge(r, v)
                    assert not model(support, rec['bags'], 7)
                    support.add_edge(r, v)
        remaining.exclude_witness(rec, j, k)
    with Solver(name='cadical195', bootstrap_with=remaining.clauses) as solver:
        if solver.solve():
            positive = set(solver.get_model())
            parts = [[v for v, x in bs.items() if x in positive] for bs in remaining.bits.values()]
            raise ValueError(f'{stem} leaves uncovered attachments {parts}')
    print(stem, len(records)-2, 'witness cuts, independent formula UNSAT', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seeds', type=Path)
    parser.add_argument('witnesses', type=Path)
    parser.add_argument('--core', action='append')
    args = parser.parse_args()
    for seed in json.loads(args.seeds.read_text()):
        if not args.core or seed['name'] in args.core:
            for threshold in (6, 7):
                check(seed, args.witnesses, threshold)
