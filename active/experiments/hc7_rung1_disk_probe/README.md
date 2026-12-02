# Adjacent-apex disk probes for Hadwiger $K_7$

The mixed-list system admits arbitrarily large critical disks of perimeter
four when interior degree floors are dropped. The degree-constrained search
found no such disk. The degree-seven neighbourhood and curvature constraints
admit arbitrarily large flat plane patches, so they cannot give a perimeter
bound by themselves. These results leave Corollary 3.2(ii) at minimum degree
seven open. [Surface reduction, Corollaries 3.2 and 3.2b and Proposition 4](../../../results/hc7_surface_precolouring_and_treewidth.md)

## 1A. Transfer and precolouring

### An unbounded critical family

For each $k\geq1$, take a path $x_0\ldots x_{2k}$ and join each
path vertex to two nonadjacent vertices $p,q$. The disk has outer
cycle $p x_0 q x_{2k} p$. Every interior vertex belongs to $D$,
and $D$ induces a path, so the common-neighbour degree and clique
constraints hold. Fix

$$
c(p)=1,\qquad c(q)=2,\qquad c(x_0)=3,\qquad c(x_{2k})=4.
$$

Every internal path vertex must use 3 or 4. The parity of the length
forces equal endpoint colours. Deleting an interior vertex or a path edge
leaves subpaths which can alternate independently. If a spoke at an
interior vertex is deleted, give that vertex the colour of the removed
spoke's hub and alternate on either side. Thus every proper subgraph
containing the boundary extends the same fixed trace. The order is
$2k+3$ at constant perimeter four.

One transfer piece uses two path edges, with ordered ports $(p,x_0,q)$
and $(p,x_2,q)$. It shares the two boundary hubs across the seam.
With the endpoint ports in $\{1,2,3,4\}$, its exact extension relation has
268 pairs among the 100 proper states per side. A pair belongs to the
relation precisely when the two hub assignments agree and the middle
vertex has a colour in $\{1,2,3,4\}\setminus\{c(p),c(q),c(x_0),c(x_2)\}$.
The same obstruction uses ordinary six-colour boundary lists. The
restricted endpoint-port calculation suffices for the witness, whose
endpoint colours are 3 and 4.

The native calculation composes the exact relation through $k=20$.
The [independent Python checker](verify_fan.py) computes the one-piece
relation with a list search, checks the prescribed outer face, and
verifies 20 failed extensions, 400 successful vertex deletions and 1,220
successful edge deletions. The parity and deletion arguments give the
unbounded statement.

### Host embedding, contractions and Kempe interchanges

Every internal fan vertex has disk degree four. For a stronger
subgraph obstruction, the fan contains a four-wheel. In a planar
embedding of a four-wheel, a new vertex on the side of the rim
containing the centre is inside one of its triangular faces. That
triangle separates it from a remaining rim vertex. A new vertex on the
other side is separated from the centre by the four-cycle. Thus a
five-connected planar graph cannot contain a four-wheel. Deleting two
planarising vertices from a seven-connected graph would leave a
five-connected graph. This excludes the marked fan with the prescribed
apex pair. For the augmentation joining both apices to every vertex of
the fan, the checker finds a four-wheel after every two-vertex deletion,
also excluding alternate planarising pairs for that augmentation.

The native follow-up contracts every path edge for $1\leq k\leq20$.
All 420 quotients, including 380 with both ends interior, extend the
fixed trace with the two apex colours fixed at 5 and 6. The contraction
shortens the path by one edge. Identifying the ends of a contracted edge
gives an improper colouring upon restoration, and parity excludes any
repair that preserves the trace. The natural apex augmentation and
its minors are two-apex and exclude $K_7$ by minor closure and
nonplanarity of $K_5$. Any minor found in a quotient would lift by
transitivity. In the valid trace with equal endpoint colours the
3–4 Kempe component contains the whole path, so interchanging it moves
both endpoints together. With the four prescribed colours held fixed,
no sequence of Kempe interchanges can produce the failed trace.

### Finite degree-constrained search

The C++20 oracle uses CaDiCaL and colour symmetry on $\{1,2,3,4\}$.
It computes all one-piece extension pairs, composes Boolean relations
through 20 copies and checks deletion criticality against the assembled
graph for failing traces. A criticality check stops when it finds a
witness for that graph and length. The standard run uses 40 markings
per width and geometry, including fixed templates and deterministic
sampling. Equal-width ports of sizes two, three and four permit
self-composition.

| Pieces | Chains tested | $D$ constraints | Also degree floors | Critical chain lengths under both screens |
|---|---:|---:|---:|---:|
| Shared-hub fan | 20 | 20 | 0 | 0 |
| Rectangular slabs, widths 2–4 | 2,400 | 2,381 | 1,151 | 1 |
| Annuli, widths 3 and 4 | 1,600 | 1,427 | 183 | 0 |
| Modified stacked $K_4$ chains | 800 | 743 | 210 | 0 |

The slabs fix only the two ends and can have chords of their long outer
cycle. Width two has no interior. The sole degree-qualified critical
slab is `rect3-002` at one copy, with 12 vertices and port trace
`121131`. It has boundary chords and unpinned rail vertices. It therefore
provides a partial-boundary control for the oracle. The annuli and stacked
chains use two disjoint marked end cycles. Every failing degree-qualified
transfer chain of at least two copies had a single deletion that still
failed to extend the same trace. The test keeps the frame unchanged.

The direct disk runs fix the entire chordless outer cycle. Of 240 capped
cylinders, the five-ring caps with a degree-five pole were deliberately
invalid controls for the $D$ constraint. The six-ring caps had 66
admissible instances, 46 also meeting the degree floors. All 56,562
proper boundary-colour orbits of the admissible instances extended,
including 39,422 for instances passing the degree floors. The four-wheel
control gave one critical trace. On 20 flat 5–7 disk crops with
$D$ a matching, orders 22–6,558, the native oracle tested 64 proper
boundary colourings per crop. One trace failed on the 22-vertex crop.
That instance was noncritical. These searches resolve specific families
over their stated ranges. Hyperbolicity under the degree floors remains
open. Postle and Thomas's type-345 hypotheses cover the all-five-list
case and the globally triangle-free four-list case. [Postle–Thomas,
Theorems 1.1 and 3.17](https://thomas.math.gatech.edu/PAP/hyperbolic.pdf)

For a fixed-trace critical disk, every boundary edge incident with an
interior vertex must forbid a distinct colour in its list. Otherwise
that edge can be deleted without changing its possible colours. After
removing the boundary and reducing each list to $L'$, the degree floors
therefore give $d_{\mathrm{int}}(v)\geq |L'(v)|+1$. If there is more
than one interior vertex, every reduced list is nonempty and the interior
is connected by criticality. In particular the relaxed fan's path mechanism
cannot give a critical disk meeting the degree floors.

## 1B. Neighbourhoods and curvature

### Complete marked local table

The [table](neighbourhoods.md) has **62** marked isomorphism types up to
permuting the five planar neighbours and interchanging the apices. The
minimum neighbourhood edge count is **9**. Each row gives the entire
planar link, apex-attachment types, spanning minimal templates and
additional host degree clauses. Here $H_1=K_3\mathbin{\dot\cup}K_4$,
$H_2$ and $H_3$ have the labels in the degree-bound result, and
$H_0$ is the Moser spindle, named $H_4$ in the 27-vertex examples.
Together they are the edge-minimal templates with independence number
two after excluding templates containing $K_5$.
[Local template discussion](../../hc7_c21_rooted_density_construction.md#which-supergraphs-of-the-four-minimal-neighbourhoods-are-excluded) ·
[Spindle labels](../../../barriers/hc7_degree7_three_kempe_models.md)

The enumerator takes every simple five-vertex graph whose cone is
planar and each of its four-way attachment assignments. It tests the
cap of three common neighbours in $D$, Dirac's independence bound,
absence of literal $K_6$, the triangle codegree bound, and the
two-connected nonisolated complement and matching-of-size-three
conditions. It rejects the universal vertex with spanning triangles
and any $K_7$ obtained by contracting the connected exterior to a
second independent cone vertex. The latter check is exhaustive since
the quotient has only nine vertices. Exact $H_2$ clauses require
host degrees (9,9,9) on the triangle, (8,8) at its two common
neighbours, and at least eight at one of the other two vertices. Exact
$H_3$ requires all four clique vertices to have degree at least eight
and at least two to have degree at least nine.
[Complement restrictions](../../../results/hc7_degree7_aligned_near_k7_model.md) ·
[Connected exterior](../../../results/hc7_degree7_anti_neighbourhood_connectivity.md) ·
[Spanning triangle exclusion](../../../results/hc7_two_triangle_spanning_family.md) ·
[Degree bounds](../../../results/hc7_h2_h3_degree_and_path_bounds.md) ·
[Audit of degree bounds](../../../results/hc7_h2_h3_degree_and_path_bounds_audit.md)

Mader's seven-connectivity theorem and Dirac's neighbourhood inequality
apply to the hypothetical contraction-critical host. The additional
exclusions of $H_2$ and $H_0$ in Kawarabayashi–Toft §2 (I) use the
absence of a $K_{4,4}$ minor, an extra hypothesis in that proof.
Rolek–Song Lemma 1.6 and Theorem 1.8 give the general statements used
here. [Rolek–Song](https://arxiv.org/pdf/1606.05507) ·
[Kawarabayashi–Toft, §2](https://doi.org/10.1007/s00493-005-0019-1)

When the centre and all five neighbours are interior to the disk, every
link edge joins consecutive neighbours in the planar rotation. A chord
of that order would give a triangle with vertices on both sides inside the
disk, separating the host after deleting the triangle and both apices.
The same argument prohibits a separating four-cycle wholly inside the disk.
The census leaves **four** subgraphs of the cyclic order, all complete
five-cycles. Boundary-neighbour edges in the actual host may run outside
the disk. The general outerplanar table applies whenever the literal
host link is outerplanar. The four cyclic types apply to the interior
case regardless of external boundary chords.

| Type in cyclic order | Spanning template | Additional information |
|---|---|---|
| `A0 A0 D D D` | Exact $H_2$ | Middle $D$ vertex has disk degree at least 7. Both outer $D$ vertices have disk degree at least 6. |
| `A0 A2 D D A1` | Exact $H_3$ | Both $D$ rim vertices have disk degree at least 6. At least two of them and the apices together have host degree at least 9. |
| `A2 A2 A1 A1 D` | $H_0$ supergraph | No additional bound from the exact-template theorems. |
| `A2 A2 D D D` | $H_0$ supergraph | No additional bound from the exact-template theorems. |

Dirac also applies at neighbouring vertices in a minimum host. A
chordless cyclic order of six planar neighbours precludes disk degree
six in $A_1$ or $A_2$, since the host neighbourhood would contain
an independent triple. Likewise $A_0$ cannot have disk degree seven
or eight there, since the cyclic order has independent sets of sizes
three and four respectively.

### Exact flat witnesses

Here a nonvacuous torus contains a vertex of planar degree five.
The SAT census uses simple torus triangulations with chordless cyclic
links, avoiding spurious short wrapped triangles in the local tests.
The weak profile has the requested degree floors and the degree-five
centre tests. The full profile also applies Dirac's inequality at every
vertex of the triangulation, counting its apex contacts. The census
enumerates unlabelled embedded graphs of minimum degree at least five
with Sulanke's `surftri` 0.989, then solves the exact marking SAT instance
on each chordless triangulation with at least one vertex of degree five.
The witness checker also verifies all triangle codegrees and the absence
of literal $K_6$ in the apex augmentation. [Sulanke's generator and
completeness method](https://tsulanke.pages.iu.edu/graphs/surftri/) ·
[Published generator counts](https://tsulanke.pages.iu.edu/graphs/surftri/counts.txt)

| Order | Generated | Chordless | With degree 5 | Weak SAT | Full Dirac SAT |
|---:|---:|---:|---:|---:|---:|
| 7–11 | 1, 4, 24, 112, 511 | 0 | 0 | 0 | 0 |
| 12 | 2,285 | 1 | 0 | 0 | 0 |
| 13 | 9,854 | 3 | 2 | 1 | 0 |
| 14 | 41,874 | 30 | 29 | — | 0 |
| 15 | 175,130 | 345 | 344 | — | 0 |
| 16 | 725,608 | 3,648 | 3,644 | — | 1 |

The [13-vertex minimum](flat_weak_minimum.json) has two degree-five,
nine degree-six and two degree-seven vertices. Both degree-five links
have the one-sided $H_0$ pattern. The [16-vertex full minimum](flat_witness.json)
has eight degree-five vertices in $D$ and eight degree-seven vertices in
$A_1\cup A_2$. All its degree-five links have the two-sided $H_0$
pattern, and $D$ induces a matching. These are minima within the stated
chordless toroidal model. A [six-site translation motif](flat_lifted_minimum.json)
attains the full-profile minimum for periodic plane triangulations, by
the equality calculation and a separate lower bound on translation
cells. Its size-six quotient identifies distinct neighbours in a local
star. The verifier takes a 96-site simple cover before applying the
cyclic-link tests. [Translation-cell lower bound](curvature.md#minimum-translation-cell-size)

For the 16-vertex witness, repeat its $4\times4$ pattern on the integer
lattice and take the square of side $4k$. Shave the three corner
triangles cut off by diagonals. The resulting disk has chordless perimeter
$16k-3$ and $(4k+1)^2-3$ vertices, with the local stars retained at
every interior vertex. Each edge of the lift changes either coordinate
by at most one. A triangle or four-cycle enclosing a lattice vertex would
have coordinate spans at most two and could enclose at most one such
vertex. That vertex would have degree at most four, which is impossible.
Thus the lift also avoids short separating cycles. There can be no
discharging weights giving a uniform area/perimeter bound from these
local rules, because the explicit plane disks violate every such bound.

A second flat family has cubic $D$ and degree-six vertices in $D$.
A working colouring reduction handles that family's same-type band
contacts using two disjoint Kempe paths in a proper-minor colouring.
For the square-grid witness, an independent finite check gives ten
six-vertex recolourings covering all 3,732,480 normalised boundary
assignments. This rules out the intact two-layer neighbourhood of
the square-grid witness in a minimum host. Both reductions use
specific incident edges beyond the degree-five link.
[Diamond construction and working reduction](diamond_tiling.md) ·
[Square-grid recolouring certificate](square_recolour.md)

A separate curvature calculation classifies equality in the chordless
toroidal model. All vertices outside $D$ have degree seven and the
number of degree-five vertices equals their number. No face lies
entirely outside $D$. The $D$ vertices are degree-five vertices of the
two-sided spindle type, or belong to diamonds with both middle vertices
degree five and both outer vertices degree six. The diamond reduction
handles pure-diamond equality under the proper-minor colouring
hypotheses. Mixed configurations and stability near equality remain
open. [Working discharging calculation](curvature.md)

## Reproduce

Run from the repository root.

```sh
probe=active/experiments/hc7_rung1_disk_probe
uv run python3 "$probe/neighbourhoods.py" | diff - "$probe/neighbourhoods.md"
uv run python3 "$probe/verify_fan.py"
uv run python3 "$probe/flat.py" --verify "$probe/flat_weak_minimum.json"
uv run python3 "$probe/flat.py" --verify "$probe/flat_witness.json" --disk-side 80
uv run python3 "$probe/flat.py" --verify "$probe/flat_lifted_minimum.json"
uv run python3 "$probe/flat.py" --dirac --lifted --min-order 1 --max-order 6
uv run python3 "$probe/diamond_tiling.py"
uv run python3 "$probe/square_recolour.py"
```

To replay the torus minimum checks, build `surftri` from the author's
source using `cc -std=gnu89 -O3 surftri.c -o surftri` and keep the
bundled `genus1.alpha` beside the executable. The source and its data
are external dependencies for the census. The three witness checks
require only the repository dependencies. [Source archive](https://tsulanke.pages.iu.edu/graphs/surftri/downloads/surftri.0.989.tgz)

```sh
uv run python3 "$probe/flat.py" --surftri "$SURFTRI" --min-order 7 --max-order 13
uv run python3 "$probe/flat.py" --surftri "$SURFTRI" --min-order 7 --max-order 16 --dirac
```

Build and run the native oracle with `CADICAL_INCLUDE` pointing to the
CaDiCaL headers and `CADICAL_LIBRARY` pointing to its static library.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -I"$CADICAL_INCLUDE" \
  "$probe/transfer.cpp" "$CADICAL_LIBRARY" -o transfer
for family in fan rect ann tetra; do
  uv run python3 "$probe/families.py" "$family" --samples 40 | ./transfer
done
uv run python3 "$probe/families.py" disks --samples 6 | ./transfer
uv run python3 "$probe/families.py" flat --samples 64 | ./transfer
./transfer fan
```

`REL` reports port states, pair orbits and extending pairs. `CHAIN`
reports length, order, separate class and degree checks, failing proper
trace orbits, number inspected for criticality and whether a critical
trace was found. `DISK` reports order, separate class and degree checks,
number of tested boundary traces or orbits, failures, number inspected
for criticality and whether a critical trace was found.
