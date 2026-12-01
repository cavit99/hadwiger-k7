# A chosen contraction colouring and its rooted five bags can fail to extend

**Status.** Explicit counterexamples to an intermediate minor-completion claim, with
finite certificates. Three 27-vertex graphs realize the exact neighbourhoods
`H2,H3,H4`. Each is seven-connected, has all proper minors six-colourable
and itself admits a six-colouring.

## Claim refuted

Let `u` have degree seven in a seven-connected graph, and let `S=N(u)`,
`F` the complement of the graph on `S`, and `xy` an edge of `F`. Put
`T=S−{x,y}`. Suppose a six-colouring after contracting `{u,x,y}` uses
five different colours on `T`. In this same colouring, assume every
edge of `F[T]` has a path between its ends in their two colours, with
interior outside the closed neighbourhood of `u`. Suppose also that
the five roots have a rooted clique minor avoiding `u,x,y` and all
vertices of the contracted vertex's colour.

Even when `F[T]` is one of the specified `K3,2`, star or `K2,3`
and every proper minor of the host is six-colourable, these hypotheses
do not imply a `K7` minor. In each example the contacts from `x,y`
to the five root vertices are precisely those of the corresponding
edge-minimal neighbourhood. In the star example the four leaf bags
are singletons and the centre bag consists of the four exhibited paths
with their leaf endpoints removed.

## Three explicit graphs

Use vertex set `{0,…,26}`, centre `u=7` and neighbourhood `S={0,…,6}`.
The table specifies an inner pentagon in cyclic order, five positive
integers of sum nine and two additional vertices. For each additional
vertex the braces list **all** omitted neighbours other than itself.

| Neighbourhood | Pentagon | Gap sizes | Additional vertices and omissions | Pair `xy` |
|---|---|---|---|---|
| `H2` | 2,3,5,6,4 | 1,1,3,3,1 | 0 omits {5,6,13}, 1 omits {5,6,10,16} | 3,4 |
| `H3` | 4,1,3,5,6 | 2,1,1,2,3 | 0 omits {5,6,14}, 2 omits {4,6,8} | 4,5 |
| `H4` | 0,2,5,6,4 | 1,2,2,2,2 | 1 omits {3,4,6,8,13,15}, 3 omits {1,2,5,9,11} | 0,5 |

Draw the pentagon about `u` and join `u` to its five vertices. Outside
it draw two concentric nine-cycles with vertices `b_j=8+j` and
`c_j=17+j` in the same cyclic order, indexed modulo nine. Write
`s_i` for the sum of the first `i` gaps, starting with `s_0=0`.
Join the pentagon vertex at position `i=0,…,4` to every `b_j` from
`s_i` to `s_(i+1)` inclusive. Add the edges `b_j c_j`,
`b_j c_(j+1)` and `c_j 26` for all `j`. These triangulate the
two annuli and cap the outer cycle in the sphere. Finally add the
two specified vertices with the displayed omissions. This defines
every edge.

Deleting the two additional vertices recovers the displayed planar graph.
The class of graphs made planar by deleting at most two vertices is
minor-closed. Indeed, after any minor operation one can discard the
images of the surviving deleted vertices and take a minor of the planar
remainder. All minors therefore have a six-colouring by the Four Colour
Theorem. The same argument excludes `K7`, since even deleting two
vertices of `K7` leaves a nonplanar `K5`.

## Colouring and branch-set certificates

Each word lists the colours at `0,…,26`, with `x` in position seven.
In the contraction give the merged vertex the common colour of the pair.
The other five neighbours of `u` then have the five other colours.

| Case | Colour word | Missing edges on the five roots |
|---|---|---|
| `H2` | `0123345x4513202315242454523` | {0,1,2} to {5,6} |
| `H3` | `4152330x5103024121021210203` | 6 to {0,1,2,3} |
| `H4` | `0415203x4532340131210121203` | {1,2} to {3,4,6} |

The [deterministic checker and certificates](hc7_degree7_three_kempe_models_verify.py)
list every path and all five bags in each example. It checks the full
labelled set of nonedges on `S`, each path and its two colours, and
each bag's root, connectedness, ownership and pairwise contacts. No
scheme extraction theorem is needed for those explicit models.
For example, the four paths in `H3`, listed from the centre root, are

    6 14 23 0
    6 15 25 17 18 9 10 1
    6 8 18 2
    6 16 25 24 23 13 12 3

For each of the three graphs the checker also verifies connectivity
after every one of the 296,010 choices of six deleted vertices. A smaller
disconnecting set could be enlarged to size six while retaining one
vertex on each of two sides. Together with `d(u)=7` this gives
connectivity exactly seven. Run from the repository root with

    uv run python3 barriers/hc7_degree7_three_kempe_models_verify.py

The three lines report `PASS` with six, four and six paths for the
designated pairs, and five, five and one certified pair colourings.

For the designated pair in each graph, any path joining its ends and
avoiding `u` and the five bags would itself give a sixth bag adjacent
to each of them. Indeed, each of the five roots is adjacent to at least
one of `x,y`. The singleton `u` then completes `K7`. Thus every such
model separates the pair in `G−u`, even if all five bags are reselected.
The checker verifies the separation directly for the listed bags.

## Five choices of the repeated pair on the same host

In each of `H2,H3` **exactly five of the nine nonedges** admit a
contraction colouring with all the specified two-colour paths. They are
all five nonedges disjoint from the two additional vertices. For `H2`
they are 25, 26, 34, 36 and 45. For `H3` they are 15, 16, 34, 36 and
45. The checker verifies the corresponding colour words and tests
reachability in each required pair of colours.

For the exclusion in these examples, take a repeated pair containing
one of the two additional vertices. Four surviving pentagon vertices
have distinct colours. The other additional vertex either belongs to
the repeated pair or has its own fifth root colour. No path using the
colours of two of the four pentagon roots can contain either additional
vertex. The four roots lie in order on the face exposed by deleting
`u` in the planar graph. Each pair of opposite roots has its literal
edge or a path in its two colours. These two connections would be
disjoint because they use disjoint colour pairs, contradicting their
alternating order on the face.

In the displayed `H2` colouring the component of vertex 3 in colours
3 and 5 is exactly {3,9}, and the component of vertex 4 in colours 3
and 4 is exactly {4,8}, both in `G−u`. Either interchange alone
gives the full path system for its new repeated pair, respectively
36 and 45. Performing both prescribed changes assigns colour 3 to
both ends of the edge 8–9.

## Why these examples cannot realize every pair

More generally, suppose a seven-connected graph becomes planar on deleting
two vertices, `d(u)=7`, its neighbourhood contains a `K4` minor, and every
vertex of the neighbourhood has a nonneighbour there. For some nonedge
`xy` in the neighbourhood there is no `T`-rooted `K5` model in
`G−{u,x,y}`.

Let `P` be the graph left by the two deletions. It has minimum degree at
least five. The planar edge bound gives at least twelve vertices of degree
five, each adjacent in the host to both deleted vertices. This excludes
`u` from the deleted pair. At least one deleted vertex lies in `N(u)`,
since otherwise `u` and its neighbourhood's four clique-minor bags would
give `K5` in `P`. Choose that deleted vertex as `x` and one of its
neighbourhood nonneighbours as `y`. In any proposed five-bag model at
most one bag contains the other deleted vertex. The other four bags
are in `P−u` and each contains a neighbour of `u`. Together with `u`
they again give `K5` in `P`.

All three exact neighbourhoods satisfy these hypotheses. The first two
contain a literal four-clique. In `H4` the bags `{1},{2},{5},{0,4,6}`
give a four-clique minor. The examples therefore leave open a construction
using other repeated pairs or the requirement that the whole host is
seven-chromatic.
