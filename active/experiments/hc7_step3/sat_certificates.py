"""Deterministic CNF construction and a standalone DRAT verifier with watched literals."""

from collections import defaultdict
import gzip
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


class Formula:
    def __init__(self, inputs=0):
        self.pool = IDPool(start_from=inputs + 1)
        self.clauses = []

    def variable(self):
        return self.pool.id()

    def add(self, clause):
        self.clauses.append(list(clause))

    def bound(self, lits, count, *, lower):
        lits = list(lits)
        if (lower and count <= 0) or (not lower and count >= len(lits)):
            return
        if (lower and count > len(lits)) or (not lower and count < 0):
            self.add([])
            return
        operation = CardEnc.atleast if lower else CardEnc.atmost
        enc = operation(lits=lits, bound=count, vpool=self.pool, encoding=EncType.seqcounter)
        self.clauses.extend(enc.clauses)

    def exactly_one(self, lits):
        self.add(lits)
        for i, a in enumerate(lits):
            for b in lits[:i]:
                self.add([-a, -b])

    def fingerprint(self):
        digest = hashlib.sha256()
        digest.update(f"p cnf {self.pool.top} {len(self.clauses)}\n".encode())
        for clause in self.clauses:
            digest.update((" ".join(map(str, clause + [0])) + "\n").encode())
        return digest.hexdigest()


def gzwrite(path, data):
    with Path(path).open("wb") as raw:
        with gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as out:
            out.write(data)


def unsat_proof(formula, path):
    with Solver(name="g4", bootstrap_with=formula.clauses, with_proof=True) as solver:
        if solver.solve():
            raise ValueError("SAT when generating an exhaustion proof")
        proof = solver.get_proof()
    # During clause loading the contradiction can already be unit-propagated.
    if not proof or proof[-1].strip() != "0":
        proof.append("0")
    additions = [row for row in proof if not row.startswith("d ")]
    gzwrite(path, ("\n".join(additions) + "\n").encode())
    try:
        check_proof(formula, path)
        proof = additions
    except ValueError:
        gzwrite(path, ("\n".join(proof) + "\n").encode())
        _check_trace(formula, path, apply_deletions=True)
    return {"cnf": formula.fingerprint(), "proof": Path(path).name,
            "variables": formula.pool.top, "clauses": len(formula.clauses),
            "proof_lines": len(proof)}


class DRAT:
    """Unit propagation implements RUP, with the first literal as the optional RAT pivot."""

    def __init__(self, clauses):
        self.rows = []
        self.alive = []
        self.by_key = defaultdict(list)
        self.occ = defaultdict(set)
        self.watch = defaultdict(list)
        self.units = set()
        self.empties = set()
        for row in clauses:
            self.add(row)

    def add(self, row):
        if any(-x in row for x in row):
            return
        row = list(dict.fromkeys(row))
        i = len(self.rows)
        self.rows.append(row)
        self.alive.append(True)
        self.by_key[frozenset(row)].append(i)
        for x in row:
            self.occ[x].add(i)
        if not row:
            self.empties.add(i)
        elif len(row) == 1:
            self.units.add(i)
        else:
            self.watch[row[0]].append(i)
            self.watch[row[1]].append(i)

    def delete(self, row):
        ids = self.by_key.get(frozenset(row))
        if not ids:
            return
        i = ids.pop()
        self.alive[i] = False
        for x in self.rows[i]:
            self.occ[x].discard(i)
        self.units.discard(i)
        self.empties.discard(i)

    def rup(self, clause):
        if self.empties:
            return True
        trail = [-x for x in clause] + [self.rows[i][0] for i in self.units]
        assigned = set()
        p = 0
        while p < len(trail):
            lit = trail[p]
            p += 1
            if -lit in assigned:
                return True
            if lit in assigned:
                continue
            assigned.add(lit)
            false = -lit
            watched = self.watch[false]
            index = 0
            while index < len(watched):
                i = watched[index]
                if not self.alive[i]:
                    watched[index] = watched[-1]
                    watched.pop()
                    continue
                row = self.rows[i]
                if row[0] == false:
                    row[0], row[1] = row[1], row[0]
                if row[1] != false:
                    raise ValueError("stale watch")
                other = row[0]
                if other in assigned:
                    index += 1
                    continue
                fresh = next((k for k in range(2, len(row)) if -row[k] not in assigned), None)
                if fresh is not None:
                    row[1], row[fresh] = row[fresh], row[1]
                    self.watch[row[1]].append(i)
                    watched[index] = watched[-1]
                    watched.pop()
                    continue
                if -other in assigned:
                    return True
                trail.append(other)
                index += 1
        return False

    def rat(self, row):
        pivot = row[0]
        remainder = set(row) - {pivot}
        for i in self.occ[-pivot]:
            resolvent = remainder | (set(self.rows[i]) - {-pivot})
            if any(-x in resolvent for x in resolvent):
                continue
            if not self.rup(resolvent):
                return False
        return True


def _check_trace(formula, path, apply_deletions):
    db = DRAT(formula.clauses)
    found = False
    with gzip.open(path, "rt") as inp:
        for lineno, line in enumerate(inp, 1):
            tokens = line.split()
            if not tokens or tokens[-1] != "0":
                raise ValueError(f"invalid proof line {lineno}")
            deletion = tokens[0] == "d"
            row = [int(x) for x in tokens[int(deletion):-1]]
            if 0 in row:
                raise ValueError("internal zero")
            if deletion:
                if apply_deletions:
                    db.delete(row)
            else:
                taut = any(-x in row for x in row)
                if not taut and not db.rup(row) and not (row and db.rat(row)):
                    raise ValueError(f"unchecked proof addition at line {lineno}")
                db.add(row)
                if not row:
                    found = True
                    break
    if not found:
        raise ValueError("proof has no derived empty clause")


def check_proof(formula, path):
    # The portable implementation above also handles RAT and deletions. Large
    # addition-only DRUP traces can be checked with compact C watch lists.
    if Path(path).stat().st_size > 80_000 and shutil.which("cc"):
        with tempfile.TemporaryDirectory(prefix="hc7-rup-") as folder:
            exe = Path(folder)/"rup"
            subprocess.run(["cc", "-std=c99", "-O2", str(Path(__file__).with_name("rup.c")),
                            "-o", str(exe)],check=True)
            with tempfile.TemporaryFile() as stream:
                stream.write(f"p cnf {formula.pool.top} {len(formula.clauses)}\n".encode())
                for row in formula.clauses:
                    stream.write((" ".join(map(str,row+[0]))+"\n").encode())
                with gzip.open(path,"rb") as proof:
                    shutil.copyfileobj(proof,stream)
                stream.seek(0)
                checked = subprocess.run([str(exe)],stdin=stream,capture_output=True)
            if checked.returncode == 0:
                return
    _check_trace(formula, path, apply_deletions=True)
