# All twelve split-neighbourhood Kempe schemes can coexist without a seven-clique minor

**Status.** Explicit counterexample to an intermediate inference, with a
finite certificate check. The graph has order 30.

## Statement refuted

Suppose that a graph has a degree-seven vertex `u` with neighbourhood a
triangle `P` anticomplete to a four-clique `D`. For every choice of
`p in P` and `d in D`, suppose there is a six-colouring of the contraction
of `{u,p,d}` in which the other five roots have distinct colours, and all
six missing root edges have Kempe paths of their endpoint colours with
interiors in the exterior. Even if the following also hold, the graph can
exclude a `K7` minor.

- Every vertex of `P` has degree eight and the exterior is connected.
- Deleting `P` leaves a four-connected, five-chromatic graph in which
  any four distinct vertices root a `K4` minor.
- For every `d`, the graph `J_d=G-{u,d}` has a `K5` model meeting the two
  remaining triangles in every bag. In fact one can prescribe its five
  distinct roots as any `(P-{p}) union (D-{d})`.
- Deleting any independent set of `G` leaves a connected complement.

The example has connectivity four and a five-colouring. Thus the
seven-connectivity and failed six-colouring of the original research
problem remain available for a different construction.

## The graph and its excluded minor

Take `P=(0,1,2)`, `D=(3,4,5,6)`, and two concentric 9-cycles
`A_i=7+i`, `B_i=16+i`, indexed modulo nine. Join `A_i` to
`B_i,B_(i+1)`. Cap the outer cycle with the triangle `P` and the inner
cycle with the triangle `(3,4,5)`. In each cap, its vertex of index `i`
in the displayed order sees the four consecutive cycle vertices of
indices `3i,3i+1,3i+2,3i+3`. Place 6 inside the inner triangle and
join it to its three corners. Into each face `(3+i,3+((i+1) mod 3),6)`
place vertex `25+i` adjacent to the three corners. These instructions
triangulate a sphere on vertices 0 through 27.

Finally add `u=28` adjacent exactly to `P union D`, and `x=29` adjacent
to the vertices from 0 to 27 except 3 and 6. There are no other edges.
The exterior is connected through `x`. Every vertex of `P` sees two
others in its triangle, four on the outer ring, and `u,x`.

Deleting `u,x` gives the displayed planar graph. In any seven-clique
model at least five bags would avoid both of them, giving a five-clique
minor in a planar graph. This proves the minor exclusion. All its
minors are six-colourable as well. In any minor, discard the at most two
vertices whose preimages contain `u` or `x` and four-colour the resulting
planar minor, then give the discarded vertices fresh colours.

A five-colouring in vertex order 0 through 29 is
`243312443413121212124234323100`. The clique `D union {u}` persists in
`G-P`, so both graphs are five-chromatic. The checker verifies that
`G-P` and `G` each have connectivity four. The upper bound for both also
follows from vertex 25, of degree four. By the four-connected nonplanar
case of the rooted four-minor theorem, every four distinct vertices in
`G-P` root a `K4` model. [Fabila-Monroy and Wood, Theorem 6](https://arxiv.org/pdf/1102.3760)

## The twelve contractions

The [certificate checker](hc7_split_clique_all_responses_verify.py)
contains twelve strings of 29 digits in lexicographic `(p,d)` order.
Each colours the vertices `0,...,27,29` of `G-u`. The selected pair
has colour 5 and the other five roots have colours 0 through 4. Hence
giving the contracted vertex colour 5 defines a proper colouring of
`G/{u,p,d}`. For each string, the checker finds a path from each of
the two remaining triangle roots to each of the three remaining
four-clique roots in the subgraph induced by their two colours.
Their interiors avoid every root and every vertex of colour 5. Paths
at disjoint pairs cannot meet because their colour pairs are disjoint.

For each choice the six paths are therefore a scheme of the missing
`K2,3`. Its rooted minor, together with the two literal cliques on its
roots, gives the promised rooted `K5` in `J_d`. This implication uses
the [bipartite contractibility theorem](../results/bipartite_contractibility_via_matroid_reduction.md).
The example allows every choice of the contracted pair and already
supplies the rooted four-minor conclusion in the common graph `G-P`.
A completion must use information beyond these existential models and
colourings.

Finally, let `I` be any independent set. Each 9-cycle has at least five
vertices outside `I`. Their induced complement is connected, since a
disconnection would make its original graph a join, and a graph of
maximum degree two on five or more vertices cannot be a nontrivial join.
A surviving vertex of either ring has at most two neighbours on the
other ring, so the two retained rings lie in one complement component.
Every surviving vertex outside the rings except `x` misses a whole ring.
The nonneighbours of `x` are the triangle `{u,3,6}`, at least two of
which survive. This attaches `x` as well.

Run the check from the repository root.

```sh
uv run python3 barriers/hc7_split_clique_all_responses_verify.py
```

Expected output is `PASS: 30 vertices, 12 contraction colourings, 72 Kempe paths`.
