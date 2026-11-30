# Cycles among common neighbours in a split-clique neighbourhood

**Written proof, 30 November 2026.**

**Theorem.** Let `G` be a finite simple seven-connected graph. Suppose a
vertex `u` has neighbourhood `P ∪ D`, where `P` induces a triangle, `D`
induces a four-clique, and there are no edges between `P` and `D`. Choose
any distinct `a,b ∈ P` and any distinct `c,d ∈ D`. Let `Z` consist of
the vertices outside `N[u]` adjacent to all four of `a,b,c,d`.
If `G[Z]` contains a cycle, then `G` has a `K7` minor. Consequently, in
a `K7`-minor-free graph satisfying the hypotheses, `G[Z]` is a forest
for every such choice of four vertices.

**Proof.** Write `p` for the third vertex of `P` and `T={a,b,c,d}`.
We will use the following fact about a cycle disjoint from four
pairwise adjacent connected branch sets containing the four vertices
of `T` separately. If the cycle contains three distinct vertices of
`Z`, split it into three connected segments at those vertices. In cyclic
order, each segment starts at one marked vertex and ends immediately
before the next. The segments are disjoint and pairwise adjacent. Each
meets all four branch sets by edges from its own marked vertex to `T`.
The four branch sets and three segments therefore form a `K7` model.

Take a cycle `Q` in `G[Z]`. Let `F` be the vertex set of the component
of `G − (V(Q) ∪ T ∪ {u})` containing `p`. If either `c` or `d` has a
neighbour in `F`, exchange their names if necessary so that `c` does.
Then four disjoint connected branch sets are

```
{a},   {b},   F ∪ {c},   {u,d}.
```

The edge `ab` joins the first two sets. Each is adjacent to `p` in the
third set and to `u` in the fourth. The last two sets are joined by
`cd`. They all avoid `Q`, so the cycle gives the three remaining bags.

It remains to consider the case in which neither `c` nor `d` has a
neighbour in `F`. All neighbours of `F` outside `F` now belong to
`V(Q) ∪ {u,a,b}`. Deleting the external neighbourhood of `F` separates
`p` from `c`, so seven-connectivity forces at least four distinct
vertices of `Q` to have neighbours in `F`. Among them choose `x,y`
nonconsecutive on `Q`. Since `F` is connected, an `x`–`y` path has all
its internal vertices in `F`. This path together with either `x`–`y`
arc of `Q` gives a cycle `Q′`. The chosen arc has an internal vertex,
so it contributes at least three vertices of `Z` to `Q′`, counting
`x,y`. The other arc also has an internal vertex `z`, which lies in `Z`
and outside `Q′`.

Use the four disjoint connected branch sets

```
{a,u},   {b,z},   {c},   {d}.
```

The first two sets are joined by `ab`, and the last two by `cd`. Both
`u` and `z` are adjacent to both `c` and `d`, which gives all four
cross-contacts. The cycle `Q′` avoids these sets because its added path
has interior in `F` and its chosen arc avoids `z`. Applying the cycle
partition to `Q′` completes the `K7` model. ∎
