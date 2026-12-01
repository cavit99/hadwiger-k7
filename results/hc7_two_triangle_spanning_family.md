# Degree-seven neighbourhoods containing a universal vertex and two disjoint triangles

**Theorem (written proof).** Let `G` be a finite simple seven-connected graph with
`χ(G) ≥ 7`. Suppose `N(u) = {r} ∪ P ∪ Q`, where `P,Q` are disjoint triangles
and `r` is adjacent to all six of their vertices. Every such `G` has a `K7`
minor, for every choice of the edges between `P` and `Q`.

If there are no edges between the triangles, apply the
[anticomplete-triangle theorem](../results/hc7_two_triangle_case_closure.md).
Suppose instead that `pq` is an edge with `p ∈ P` and `q ∈ Q`. Put
`A = {r,p,q}`, `T = (P ∪ Q) − {p,q}` and `L = G − (A ∪ {u})`.
Thus `A` is a triangle and `G − A` is obtained from `L` by adding `u`
with neighbourhood exactly `T`.

The graph `L` is three-connected, since four vertices were deleted from a
seven-connected graph. In each separation of `L` of order three, each open
side contains a vertex of `T`. Indeed, a side missing `T` has no neighbour
at `u`. Removing the three vertices of the separator and the three vertices
of `A` would separate that side from `u` in `G`.

Suppose first that `L` has a `T`-rooted `K4` minor. Each of its four bags
contains a different member of `T`. Add `{u}`, `{r}` and `{p,q}`. The last
bag is connected by `pq` and touches each retained root through its own
triangle. Both singletons see all four roots and the three new bags are
pairwise adjacent. This gives seven disjoint connected pairwise adjacent bags.

If the rooted minor is absent, Martinsson and Steiner's Lemma 3.1 applies
to the three-connected graph `L` and its four roots, since the preceding
separation argument makes `T` spread out in their terminology. It gives a
planar embedding after adding a vertex adjacent to `T`. This graph is
exactly `G − A`. [Martinsson and Steiner, Lemma 3.1 and Theorem 1.3](https://doi.org/10.1016/j.jctb.2023.08.009)

For completeness, four-colour `G − A`. It has chromatic number four,
since three colours there and three fresh colours on `A` would colour `G`.
Put `D = ⋂_{a∈A} N(a) − A`. In every four-colouring of `G − A`, all four
colours occur on `D`. To see this, let `Z` be a colour class missing `D`.
Every vertex of `Z` adjacent to `r` misses at least one of `p,q`. Recolour
these vertices with fresh colours five and six, using five only on vertices
missing `p` and six only on vertices missing `q`. They form an independent
set. Now give `r` the old colour of `Z`, `p` colour five and `q` colour six.
This would six-colour `G`.

Theorem 1.3 of Martinsson and Steiner now gives four pairwise adjacent bags
in `G − A`, each meeting `D`. Each bag touches all three vertices of `A`.
Adding the three singletons of that triangle yields a `K7` minor. This
finishes the spanning family. The original anticomplete case is an input;
the extension here covers all positive numbers of cross edges. ∎
