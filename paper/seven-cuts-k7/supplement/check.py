from rules import *
import hashlib,sys
from census import census
def run(g,create):
    s=FamilySAT(g)
    opts=attachments(s)
    two_pairs_no_rainbow(s)
    unique_neighbour(s)
    rev_enhanced(s)
    for stage in ['local','paired','ordered','joint']:
        if stage=='paired':paired_colours(s)
        if stage=='ordered':add_patterns(s);add_ordering(s)
        if stage=='joint':exclusions(s,opts,create)
        path=HERE/'proofs'/str(g)
        if create and not path.exists():
            with Solver(name='cadical195',bootstrap_with=s.cnf,with_proof=True) as solver:
                solver.configure({k:0 for k in ('elim','probe','vivify','subsume','decompose','condition','block','cover','factor','compact','inprocessing')})
                if solver.solve():continue
                with gzip.open(path,'wt') as f:
                    print(stage,file=f)
                    for line in solver.get_proof():
                        if not line.startswith('d '):print(line,file=f)
        with gzip.open(path,'rt') as f:
            if f.readline().strip()!=stage:continue
            with Solver(name='minisat22',bootstrap_with=s.cnf) as up:
                for line in f:
                    row=list(map(int,line.split()))
                    assert row.pop()==0 and not up.propagate(assumptions=[-x for x in row])[0]
                    if not up.add_clause(row,no_return=False):break
                assert not up.propagate()[0]
        digest=hashlib.sha256()
        for cl in s.cnf:digest.update((' '.join(map(str,cl))+' 0\n').encode())
        print(g,stage,len(s.cnf),digest.hexdigest(),flush=True)
        return
    raise RuntimeError(g)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    graphs=sorted(census())
    assert len(graphs)==len(set(graphs))==103
    for g in graphs:run(g,'--generate' in sys.argv)
