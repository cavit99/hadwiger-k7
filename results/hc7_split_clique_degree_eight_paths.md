# Reserving an exterior neighbour at a degree-eight triangle vertex

**Written proof, 30 November 2026.** Let `G` be a finite simple
seven-connected graph. Assume `N(u)` is the disjoint union of a
triangle `P` and a four-clique `D`, with no edges between `P` and `D`.
Fix `p∈P` of degree eight. Put `R=P−{p}`, `T=N(p)−N[u]` and `H=G−u`.
Thus `|T|=5` and `N_H(p)=R∪T`.

**Theorem.** If both vertices of `R` have degree at least eight in `G`,
then `H` has six pairwise vertex-disjoint paths whose ends belong to
different sets among `D,P,T`. One is the single edge `px` for some
`x∈T`. The others comprise three `D–T` paths, one `D–R` path and one
`R–T` path. All twelve terminals are ends, so none of these five paths
contains `x` or `p`.

**Corollary.** Under the same hypotheses, if the missing edges of `G[T]`
form a matching, then `G` has a `K7` minor. The conclusion also holds
with no degree assumptions on `R` if `G` is seven-chromatic and every
proper minor is six-colourable.

## The six paths

Suppose that there are at most five disjoint paths with ends in different
terminal sets. Mader's path-packing theorem supplies a set `W`, a
partition of `V(H)−W` into cells `Y_i`, and subsets `X_i⊆Y_i`. Write
`w=|W|`. They satisfy the following conditions.
[Niu and Zhang, Lemma 3.2, p. 4097](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/DM-2009-Apex.pdf#page=4)

1. The sum `w+Σ floor(|X_i|/2)` is at most five.
2. Every surviving terminal and every vertex with a neighbour in a
   different cell belongs to its own cell's `X_i`.
3. Each path in `H−W` with ends in different terminal sets uses an edge
   internal to a cell.

Delete all edges internal to individual cells in `H−W`. For each
`S∈{D,P,T}` let `A_S` be the union of the vertex sets of the resulting
components meeting `S−W`. These three unions are disjoint by condition 3.
Their vertices all lie on frontiers `X_i` by condition 2. A path in
`H−W` between distinct unions uses two distinct vertices of a common
frontier. Take any edge of the path removed with the cell edges. The
maximal portion of the path lying consecutively in its cell and containing
this edge has distinct frontier ends. Each end either belongs to a
reachable union as an endpoint of the whole path or has a path neighbour
in another cell. Assigning such a pair to each of several disjoint paths
bounds their number by `Σ floor(|X_i|/2)≤5−w`.

The graph `H−W` is `(6−w)`-connected. For each `A_S` the other two
unions contain at least `7−w` terminals. If `|A_S|≥6−w`, Menger's
theorem would give `6−w` disjoint paths between these sets, which exceeds
the frontier bound. Thus `|A_S|≤5−w`. The five terminals in `T` force
`W⊆T`, and the four terminals in `D` then force `w≤1`.

Choose a certificate maximizing `w`. Every frontier is nonempty, since
a cell with empty frontier would be cut off from all surviving terminals
in connected `H−W`. Its size is odd. If one had positive even size,
moving one of its vertices to `W` would preserve the cost and all three
certificate conditions. The paths avoiding the moved vertex would still
have their original internal witness edges. Also `Y_i=X_i` whenever
`w+|X_i|≤6`. Any nonempty interior would miss `u`, whose neighbours in
`H` are all terminals. It would be separated from `u` in `G` by at most
the six vertices of `W∪X_i`.

A terminal in a singleton cell has all of its neighbours in `H−W` in
its own reachable union, and has degree in `H` at most
`(|A_S|−1)+w≤4`. Every terminal has degree at least six in `H`, so
singletons contain no terminal. A vertex of `R` cannot lie in a cell
with three frontier vertices either. This cell equals its frontier,
giving degree in `H` at most `2+(|A_P|−1)+w≤6`, whereas both `R`
vertices have degree at least seven in `H`.

Every vertex of `T−W` shares a cell with `p`. Its edge to `p` is itself
a path with ends in different classes, so condition 3 forces that edge
to be internal. These vertices and `p` all belong to that cell's frontier.

If `w=1`, the frontier in this cell has size five, seven or nine. At
size five the cell equals its frontier, consisting of `p` and the four
members of `T−W`. Here `A_T=T−W` by the size bound. A vertex of `T−W`
has at most four neighbours in the cell and one in `W`, with no neighbour
in a different cell of `H−W`. Its degree in `H` is at least seven, since
it misses `u` in `G`. At size seven there is capacity for just one further
frontier of size three, and all other cells are singletons. Both `R`
vertices must join the seven-vertex frontier. The four vertices of `D`
could then occupy at most three slots elsewhere. At size nine every
other frontier is a singleton, leaving insufficient room for the eleven
surviving terminals. This excludes `w=1`.

We therefore have `w=0`. The frontier of the cell containing `p` and all
five members of `T` has size seven, nine or eleven. At size eleven no
other cell can hold a terminal, and there are twelve terminals. At size
nine, any other nonsingleton frontier must be the unique one of size
three. Both `R` vertices must be in the nine-vertex frontier. To fit all
twelve terminals, exactly three vertices of `D` must form the other cell.
Every neighbour in `H` of one of these three then belongs to `A_D`,
since even its cellmates belong to `D`. This would give degree at most
`|A_D|−1≤4`.

At size seven, the frontier containing `p` and `T` has room for at most
one further terminal. An `R` vertex outside it needs another frontier of
size at least five. The budget permits exactly one five-vertex frontier
and only singletons besides. All twelve frontier slots in the two large
cells are consequently terminals. The cell of size five equals its
frontier and consists only of vertices of `D∪R`, including at least
one member of `D`. This vertex misses every cellmate in `R`, and its
neighbours outside the cell all belong to `A_D`. Its degree in `H` is
again at most four. This excludes the last certificate and proves the
existence of six disjoint paths.

The paths must use all twelve terminals as ends. Every neighbour of `p`
in `H` is a terminal, so the path at `p` consists of one edge. Its other
end must be `x∈T`, since `R` belongs to its own terminal class. Removing
this path leaves four `D` ends, four `T` ends and two `R` ends. Counting
ends gives the three asserted path types with multiplicities `3,1,1`. ∎

## Completing the minor

Use the five remaining paths as branch sets, together with the singletons
`u,p`. The singletons are adjacent, and each sees every path via a `D`
or `R` end for `u` and a `T` or `R` end for `p`. The four paths meeting
`D` are pairwise adjacent there. The `R–T` path sees the `D–R` path
through the edge of `R`. Write `s` for its `T` end. If `s` sees all
three `T` ends on the `D–T` paths, the model is complete.

Otherwise let `y` be one of those three ends missed by `s`. The matching
condition makes `y` the unique nonneighbour of `s` in `T` and makes `s`
the unique nonneighbour of `y`. The reserved vertex `x` lies on none of
the five paths and is distinct from `s,y`. It is adjacent to both. Add
`x` to the `R–T` branch set using `sx`. The edge `xy` supplies the final
contact without disturbing any previous one. This proves the corollary
under its degree assumptions.

In the critical graph, seven-connectivity already gives minimum degree
seven. If an `R` vertex has degree seven, the previous five-path theorem
gives `K7` by its critical-host corollary. Otherwise both `R` vertices
have degree at least eight, as required here. [Five-path theorem](../results/hc7_split_clique_mader_paths.md)

For example, `T=K_{2,2,1}` satisfies the corollary and contains no
four-clique. When several missing edges meet `s`, the present packing
gives one spare vertex but supplies no general adjacency from it to
all deficient branches. The general degree-eight case remains open.
