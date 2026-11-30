# Five disjoint paths from a split-clique neighbourhood

**Status, 30 November 2026.** Written proof. The path theorem and
its minor construction apply to finite graphs of arbitrary order.

## A path packing for every four exterior vertices

**Theorem.** Let `G` be a finite simple seven-connected graph. Suppose
the neighbourhood of `u` consists of a triangle `P` and a four-clique
`D`, with no edges between them. Choose any `p` in `P` and any four
distinct vertices `Q` outside `N[u]`. Put `R=P−{p}` and `J=G−{u,p}`.
There are five pairwise vertex-disjoint paths in `J`. Three join `D` to
`Q`, one joins `D` to `R`, and one joins `Q` to `R`. Their ten ends are
precisely the vertices of `D`, `Q` and `R`.

**Proof.** Call a path good if its ends belong to different sets among
`D,Q,R`. Five disjoint good paths have ten distinct ends, so they use
every terminal. If `x,y,z` count their `D–Q`, `D–R` and `Q–R` paths,
then `x+y=4`, `x+z=4` and `y+z=2`. Thus `x=3` and `y=z=1`.

Suppose there are at most four disjoint good paths. Use the set-valued
form of Mader's path-packing theorem, stated by Niu and Zhang as
Lemma 3.2 and attributed there to Robertson, Seymour and Thomas.
There exist a set `W`, a partition of `V(J)−W` into nonempty sets `Y_i`,
and subsets `X_i` of `Y_i` with the following properties.
[Niu and Zhang, Lemma 3.2, p. 4097](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/DM-2009-Apex.pdf#page=4)

1. With `w=|W|`, one has `w + Σ_i floor(|X_i|/2) ≤ 4`.
2. Every terminal in `Y_i` lies in `X_i`. Every vertex of `Y_i` with a
   neighbour in `J−(W∪Y_i)` also lies in `X_i`.
3. Every good path in `J−W` uses an edge internal to some `Y_i`.

Delete from `J−W` all edges internal to the individual `Y_i`, obtaining
`F`. For `S` equal to `D`, `Q` or `R`, let `A_S` be the union of the
vertex sets of the components of `F` meeting `S−W`. These three unions
are pairwise disjoint by property 3. They lie in the union of the
`X_i`, since each vertex of `Y_i−X_i` is an isolated nonterminal in `F`.

Every path of `J−W` between two different unions uses two distinct
vertices of a common `X_i`. Indeed, it must use an edge deleted in
forming `F`. Take the maximal consecutive run inside its `Y_i` that
contains this edge. Both ends of the run lie in `X_i`. At an end of
the whole path this holds by membership in an `A_S`, and elsewhere
by the edge going outside `Y_i`. The run contains an edge and the
path is simple, so its ends are distinct. Assigning any such pair to
each of a collection of disjoint paths bounds the size of the
collection by `Σ_i floor(|X_i|/2)`.

Fix one `S`. The other two terminal sets have at least six vertices in
total before `W` is removed. Their two unions therefore contain at
least `6−w` vertices. The graph `J−W` is `(5−w)`-connected because it
is obtained from `G` by deleting `2+w` vertices and `w≤4`. If `A_S`
contained at least `5−w` vertices, Menger's theorem would give `5−w`
disjoint paths from it to the other two unions, exceeding the bound
`4−w` just proved. Hence `|A_S|≤4−w` for all three choices of `S`.

In particular `4−|D∩W|≤4−w`, so `W` is contained in `D`. The same
argument puts `W` inside `Q`, which is disjoint from `D`. Thus every
certificate of cost at most four satisfies

    W = ∅,    A_D = D,    A_Q = Q,    |A_R| ≤ 4.

Each `X_i` is nonempty. Otherwise `Y_i` contains no terminal and is
separated from all terminals in the connected graph `J`. Each `|X_i|`
is odd. From an even positive `X_i` one could move any one of its
vertices to `W`, removing it from `Y_i` and `X_i`. The cost stays the
same. Property 2 persists because the moved vertex is in `W`, and
every good path avoiding the new `W` still has the old internal edge.
This would give a certificate with nonempty `W`.

If `|X_i|≤5`, then `Y_i=X_i`. Indeed an interior vertex of `Y_i−X_i`
has no neighbour in `J−Y_i` by property 2. It also misses `u`, since
the surviving neighbours of `u` in `J` are terminals. Consequently
`X_i∪{p}` would separate a nonempty interior from `u` using at most
six vertices. This argument allows `p` to have other neighbours.

Every vertex in `D∪Q` belongs to a block with `|X_i|≥5`. To check this,
let `v` belong to one of those two four-element terminal sets `S`.
An edge of `J` from `v` to another block lies in `F`, so its other end
lies in `A_S=S`. A vertex of `D` misses `p` and a vertex of `Q` misses
`u`. In a block of size at most three, `v` would consequently have at
most two neighbours in its block, three further neighbours in `S`,
and one among `u,p`. This contradicts the minimum degree of seven.
Also, neither vertex of `R` can lie in a singleton block. Its
neighbours in `J` would all lie in `A_R`, giving at most three there
and two among `u,p`.

All eight vertices of `D∪Q` must therefore fit in the frontiers of
size at least five. If there is just one such frontier, its odd size
must be at least nine. The budget then forces its size to be nine and
every other frontier to have size one. It would have to accommodate
all ten terminals, since both `R` vertices also avoid singletons. If
there are at least two large frontiers, the budget instead forces
exactly two frontiers of size five, with all others singletons. Both
five-vertex blocks equal their frontiers and together contain exactly
the ten terminals.

For `S=D` or `S=Q`, if a five-vertex block contains `k≥1` vertices of
`S`, each of them has degree at most `4+(4−k)+1`. The three terms
count block neighbours, possible `S` neighbours outside the block,
and neighbours among `u,p`. Hence `k≤2`. Each of the two blocks must
contain two vertices of `D`, two of `Q`, and one of `R`. A vertex of
`D` misses the `R` vertex in its block by hypothesis, lowering its
degree bound from seven to six. This final contradiction proves the
path packing. ∎

## A clique minor and the degree-seven case on the triangle side

**Corollary.** Under the theorem's hypotheses, suppose `p` is adjacent
to every vertex of `Q` and `Q` induces a four-clique. Then `G` has
a `K7` minor.

**Proof.** Use the five paths as branch sets, together with the
singletons `{u}` and `{p}`. The three cliques `D∪{u}`, `Q∪{p}` and
`R∪{u,p}` provide all required adjacencies. Each path meets two of
the cliques by its ends, and each singleton lies in two. Any two
branch sets therefore meet a common clique at distinct vertices. ∎

**Corollary.** Suppose also that `G` is seven-chromatic and every
proper minor is six-colourable. If some vertex `p` of `P` has degree
seven, then `G` has a `K7` minor. Hence in a `K7`-minor-free critical
host of this form all three vertices of `P` have degree at least eight.

**Proof.** The neighbours of `p` beyond `u` and `R` form a four-element
set `Q` outside `N[u]`. If two of them were nonadjacent, those two
vertices together with `u` would form an independent triple `I` in
`N(p)`. Contract the star on `{p}∪I` and six-colour the proper minor.
Giving `I` the contracted colour yields a proper colouring of `G−p`,
because `I` is independent. At most five colours appear in `N(p)`, one
on `I` and at most four on its complement there. The unused colour
extends the colouring to `p`, contradicting seven-chromaticity. Thus
`Q` is a four-clique, and the preceding corollary applies. ∎

In the minimum-shore construction, a singleton triangle-side shore gives
exactly such a degree-seven `p`. [Minimum-shore construction](../active/hc7_split_clique_global_colour_lifts.md#minimising-a-shore-while-retaining-the-root-placements)
The other minimum shores, and the case in which every triangle vertex
has a four-clique-free exterior neighbourhood, remain open.
