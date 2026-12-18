from itertools import combinations, permutations
V=set(range(7))
edges=[{i,j} for j in range(7) for i in range(j)]
def mask(S):
    return sum(1<<i for i,e in enumerate(edges) if e<=S)
triples=[(mask(set(t)),[mask(set(q)) for q in combinations(V-set(t),3)]) for t in combinations(V,3)]
fours=[mask(set(t)) for t in combinations(V,4)]
free=[i for i,e in enumerate(edges) if not(e<={0,1,2} or e<={3,4,5})]
def census():
    seen=set()
    for x in range(1<<len(free)):
        g=sum(1<<j for i,j in enumerate(free) if x>>i&1)
        if g in seen or any(not g&f for f in fours):continue
        if any(not g&t and any(g&q==q for q in qs) for t,qs in triples):continue
        pairs=[tuple(e) for i,e in enumerate(edges) if g>>i&1]
        orbit={sum(1<<(max(p[i],p[j])*(max(p[i],p[j])-1)//2+min(p[i],p[j])) for i,j in pairs) for p in permutations(range(7))}
        seen.update(orbit)
        yield min(orbit)
if __name__=='__main__':
    for g in sorted(census()):print(g)
