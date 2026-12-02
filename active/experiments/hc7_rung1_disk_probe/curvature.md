# Equality in the local torus discharging calculation

**Status.** Written argument for the triangulated local model.
Let a simple triangulation of the torus have induced cycle links.
Partition its vertices into the four marked types. Assume
`D` induces a subcubic `K4`-free graph, every vertex of `D` has
degree at least five, and every vertex of `A=A0 ∪ A1 ∪ A2` has
degree at least seven, with degree at least eight on `A0`.
Assume every degree-five link is one of the four chordless words
in the [local census](neighbourhoods.py), with the exact
[H2/H3 degree bounds](../../../results/hc7_h2_h3_degree_and_path_bounds.md)
at its disk neighbours. Write `p` for the number of degree-five
vertices. Then `p=|A|`, all of `A` has degree seven, and no face
has three vertices in `A`. Each vertex in `D` either is a
degree-five vertex of type 11223 or lies in an induced diamond
on four vertices of `D`. The middle two vertices of each such
diamond have degree five and type 11333. The outer two have
degree six and three neighbours in `D`.

Write `f_i` for the number of faces with exactly `i` vertices in
`D`, and `l(v)` for the number of all-`D` faces at `v`.
The subcomplexes on `A` and `D` have Euler characteristics
summing to zero, since the number of mixed faces equals the
number of edges between the types. Counting edge-sides gives

```text
f1 = sum_D (d(v) - 2 d_D(v) + l(v))
   = 2 |A| + 2 χ(D) - f0
χ(D) = sum_D (1 - d_D(v)/2 + l(v)/3).
```

Consequently

```text
2 (|A| - p) = f0 + sum_D [d_A(v) - 2 + l(v)/3 - 2·1_{d(v)=5}].
```

An ordinary vertex incident with no all-`D` face has summand
at least one if its degree is at least six, since it has at least
three neighbours in `A`. The only degree-five possibility there
is type 11223, with four neighbours in `A` and summand zero.

Group the other vertices by the all-`D` triangles. Two triangles
through a vertex share an edge, as otherwise that vertex would
have four neighbours in `D`. If they share an edge, their four
vertices induce a diamond by `K4`-freeness. Its middle vertices
already have three neighbours in `D`. Each outer vertex has
only one available further neighbour in `D`, and neither
middle vertex can meet that neighbour. Hence no extra triangle
can intersect the diamond. The groups are therefore single
triangles and diamonds, with disjoint vertex sets.

A degree-five vertex of a single triangle has type 01332
(exact H3), giving summand `-2/3`. The other two vertices are
its two degree-at-least-eight host neighbours in the exact H3
four-clique. Both have degree at least six in the triangulation
and give summand at least `4/3` each. Thus a single triangle
gives a positive sum with or without a degree-five vertex.

A degree-five middle vertex of a diamond has type 11333 or
00333, with summand `-4/3`. A middle vertex of degree at least
six gives summand at least `5/3`. A degree-five outer vertex
can only have type 01332 and then forces both middles to have
degree at least six by H3. Its summand is `-2/3`. An outer
vertex of degree at least six gives summand at least `4/3`,
with equality precisely at degree six and three neighbours in
`D`. Thus the diamond sum is positive if at most one middle
has degree five, and nonnegative if both do. In the latter
case neither middle has type 00333 (exact H2): the middle
member of its three consecutive `D` neighbours is the opposite
middle of the diamond and must have host degree at least nine
by H2. That would give planar degree at least seven.

All groups have nonnegative totals, so `p ≤ |A|`. Euler's
degree sum gives `p = sum_{d(v)≥7} (d(v)-6) ≥ |A|`. Equality
forces each of the asserted degree and face conditions, and the
vanishing groups give exactly the stated `D` vertex types.

At equality every vertex of `A` has two or three neighbours in
`A`. At most three positions of its seven-cycle link can belong
to `A`, since no face is all-`A`. If at most one position belongs
to `A`, at least six consecutive positions belong to `D`. Internal
vertices of such a block cannot have type 11223, which has only
one neighbour in `D`, or 11333, whose two neighbours in `A` form
a face with it. In particular a 11333 vertex at an `A`-link
position has an adjacent position in `A`. All internal vertices
would therefore be outer vertices of diamonds. Each has at most
one neighbour among the outer vertices, since its two middle
neighbours in `D` are fixed. They cannot contain the required path.

If there are `q` vertices of type 11223 and `h` diamonds, there are
`q+2h` vertices in `A` and `4q+10h` edges from `D` to `A`.
The sum of the degrees within `A` is therefore
`7(q+2h)-(4q+10h)=3q+4h`. Exactly `2h` vertices of `A` have two
neighbours in `A`. In the pure diamond case this holds at every
vertex of `A`, so a local neighbourhood from that case in a
minimum host meets the working [colouring reduction](diamond_tiling.md#a-colouring-reduction-for-the-diamond-family).
That reduction permits either one-apex type at the next vertex of
the band.

The [square-grid witness](flat_witness.json) realises the case
with no diamonds. The [cubic example](diamond_tiling.md) has
no vertices of type 11223. The identities also allow both
structures in the equality analysis. The mixed local contacts
remain to be handled. Exact flatness is only a local
calculation here. A uniform linear area bound for actual
disks would require control of near-equality as well.

## Minimum translation-cell size

Apply the equality calculation to a sufficiently large toroidal cover
of a periodic plane triangulation satisfying the full local profile.
The period group acts freely on vertices, and a nonzero translation
cannot preserve a finite set of vertices. Thus, counting per period
cell, each diamond contributes four vertices of \(D\) and two vertices
to the number of degree-five vertices. If there are \(h\) diamond
orbits and \(q\) orbits of degree-five vertices of type 11223, the
total number of vertex orbits is \(2q+6h\). There are at least six
as soon as a diamond occurs.

If there are no diamonds, \(D\) induces a matching. Each matched
pair contributes two distinct vertex orbits, so \(q\) is positive
and even for a nonvacuous profile. Suppose the cell has only four
vertices, with \(q=2\). Deleting the matched pairs leaves a connected
plane graph on \(A\). Each pair and its incident triangles is enclosed
by a six-cycle of \(A\), formed from the two four-vertex paths in
the links of the matched vertices. The paths share only their
endpoints, the two common \(A\)-neighbours of the pair. Every face
comes from such a pair, since there is no all-\(A\) face. For
connectivity, a walk that enters a pair can be rerouted along its
six-cycle.

Each six-cycle has three consecutive vertices of each one-apex type.
Its two common neighbours of the matched pair are the middle
vertices of those three-vertex runs. A vertex of \(A\) has three
neighbours in \(A\), by the equality count with \(h=0\). The four
positions in \(D\) in its link are in runs of sizes two, one and one,
separated by the three \(A\) positions. Thus it is a common neighbour
for exactly one face, and its two edges in that face have ends of
the same type. In each of its other two faces one of its two incident
edges joins opposite types. It follows that every vertex of \(A\)
has precisely one neighbour of the opposite type.

The four-vertex cell would have just one orbit of each \(A\) type.
Let \(u,v\) be the ends of an opposite-type edge and write their
translates as \(u+\lambda,v+\lambda\) for \(\lambda\) in the
rank-two period lattice. The opposite-type edges match equal
\(\lambda\)'s. The two same-type neighbours at the translates of
\(u\) have shifts \(\pm r\) for a nonzero lattice vector \(r\);
in the other type the shifts are \(\pm s\). Along a hexagonal face,
each monochromatic three-vertex run takes two successive shifts
with the same sign. Closing the face gives \(2r=\pm2s\). All
edges of \(A\) would therefore preserve the coset modulo the
rank-one subgroup generated by \(r\), contradicting connectivity.

The [six-site witness](flat_lifted_minimum.json) attains the lower
bound. Thus six is the smallest nonvacuous translation-cell size
under the full chordless local profile. A translation cell may
identify vertices in a local star. The simple chordless torus
minimum is the separate 16-vertex result.
