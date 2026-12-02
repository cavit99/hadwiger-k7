# A flat family with a cubic common-neighbour graph

**Status.** Explicit counterexample to a perimeter bound from the local
degree, neighbourhood, clique and short-cycle conditions listed below.
The construction describes the planar graph inside the disk.

Take integer rows of diamonds. In position `i` of row `j`, use vertices
`L_i,U_i,V_i,R_i` with diamond edges
`L_i U_i, L_i V_i, U_i V_i, R_i U_i, R_i V_i`. Join `R_i` to
`L_(i+1)` in the same row. These vertices are all in `D`. Between
rows `j` and `j+1`, put a path with vertices `A^j_t`, indexed by
the integers in that order. These vertices are all in `A1`.

For the upper side of row `j`, join both ends of each of
`L_i U_i, U_i R_i, R_i L_(i+1)` to the vertex of `A^j` with index
`2i, 2i+1, 2i+2` respectively. For its lower side, join both ends of
`L_i V_i, V_i R_i, R_i L_(i+1)` to the vertex of `A^(j-1)` with
index `2i, 2i+1, 2i+1` respectively. Along either side the index
is nondecreasing and changes by at most one. Draw the rows as disjoint
monotone strips. The consecutive spokes triangulate the space between a
diamond row and an `A1` path.

Every `U_i,V_i` has degree five and cyclic neighbour-type word
`D,D,D,A1,A1` (the 11333 orbit). Every `L_i,R_i` has degree six,
with three neighbours in `D`; every `A1` has two path neighbours
and five neighbours in the two adjoining diamond rows, for degree
seven. On augmenting by adjacent apices `a,b`, with `a` seeing
`D` and `b` seeing every vertex, the neighbours of each degree-seven
disk vertex consist of the two apices and the indicated marked
five-cycle. This is the universal-neighbour supergraph of the Moser
spindle in the local table. In particular neither exact H2 nor
exact H3 occurs at a degree-five vertex. The graph induced by `D`
is cubic and `K4`-free.

The translations by `(3,0)` and `(2,1)` in tile coordinates give a
simple toroidal triangulation on 18 vertices with six vertices of each
degree five, six and seven. The [checker](diamond_tiling.py) also
checks Dirac's neighbourhood inequality at every disk vertex, the
absence of a literal `K6`, and the bound of three common neighbours
for every triangle in the apex augmentation. In the large rectangular
quotient it verifies that every triangle is facial and that there is
no induced four-cycle. Each cycle of length at most four in the
infinite lift projects injectively to this quotient, since a step
changes either tile coordinate by at most one and the periods have
length seven. Hence in the planar lift every four-cycle consists of
two facial triangles or would be induced. In particular no triangle
or four-cycle separates vertices of the plane triangulation.

For a disk crop, take `n` diamond rows and `n` positions. The two
horizontal sides lie on the bands above and below those rows and
each has length `2n`. The vertical sides follow the paths alternating
a fixed `L_i` with the even-indexed `A` vertex in each band, also
of length `2n` each. This gives perimeter `8n` and quadratic area.
Drop any chord between boundary vertices to obtain the disk
convention from Corollary 3.2b, retaining the original edges in
the augmented graph used to evaluate the local host tests. Every
interior vertex keeps its marked neighbourhood in that graph and
its planar degree in the disk. The family therefore precludes a
positive uniform curvature surplus from the stated tests. The full
minimum-host colour and exterior minor hypotheses are outside this
construction.

## A colouring reduction for the diamond family

**Status.** Working proof of a sufficient local reduction. Suppose a
seven-contraction-critical graph has a degree-seven vertex `v` with
neighbours `a,b`, where `ab` is an edge, and a
chordless rim `x,y,z,s,t` in that cyclic order, where `x,y,z` see both
apices and `s,t` see only `b`. Suppose the nonapex neighbours of `s`
are common neighbours of the apices except for `t` and a vertex `s'`
seeing at most one apex. Suppose likewise that the nonapex neighbours of `s'`
are common neighbours except for `s` and a vertex `s''` seeing only
one apex. These two conditions hold for the diamond family when the
indicated neighbourhoods are inside the disk. Then the graph has a
`K7` minor.

Contract the star with centre `v` and leaves `a,t`, then restore
`a,t` with the colour of the contracted vertex and leave `v` out.
This gives a six-colouring of `G-v` in which `a,t` have colour five,
`b` has colour six and `x,y,z,s` have distinct colours in
`{1,2,3,4}`. Otherwise a colour is available for `v`. The
singleton-colour argument supplies an induced `x`–`z` path `P`
in their two colours and a `y`–`s` path `Q` in their two colours.
Their interiors avoid the whole closed neighbourhood of `v`, and
they are disjoint.

Split `P` across any edge into the bags at `x,z`. Keep `{y}` and
`(V(Q)-{y}) ∪ {t}` as the other two bags. The split edge and first
edge of `Q` supply the two crossing contacts. The rim edges supply
the four remaining contacts, using `tx` for the contact to the bag
at `x`. Both `{v}` and `{b}` touch all four bags at their rim
roots. The singleton `{a}` touches the first three bags at
`x,y,z`, as well as `{v}` and `{b}`. If any common neighbour
outside the closed neighbourhood of `v` touches `t` or
`V(Q)-{y}` and lies outside `P`, include it in the bag at `s`
unless it is already there. This completes a `K7` model.
Consequently all such common neighbours lie on `P`.

The path `Q` must start from `s` through `s'`: the exterior
common neighbours of `s` are on `P`, its rim neighbours `z,t`
have different colours from `y`, and `b` has colour six. From
`s'` the path must next take `s''`. An exterior common neighbour
of `s'` is on `P`, and among the three retained common neighbours
in the rim only `y` has a colour on `Q`. The vertex `y` has the
same colour as `s'`, so it cannot be the next vertex.

Recolour `s'` with a colour from `{5,6}` absent from its apex
neighbourhood. The common neighbours avoid both colours, and its
two other nonapex neighbours `s,s''` both have the original colour
of `s`. Now give `s` the colour
of `y`: its exterior common neighbours use the colours of
`x,z` on `P`, and its remaining neighbours in `G-v` are
`z,t,s',b`. The old colour of `s` is now available for `v`,
contradicting seven-chromaticity.
