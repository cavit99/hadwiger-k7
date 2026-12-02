# Cold re-audit of the projective-plane tangle elimination

**Verdict — GREEN on the pinned manuscript.** Theorems A and B pass the
separate internal audit. The final pass confirms all six local corrections
at lines 31, 40, 41, 79, 100 and 134. The corrected prose and citations
introduce no errors, typos or broken links. The pinned finite cuff
checker passes.

## Revision and exact diff

Audited 2 December 2026 on `feature/hc7-n1-final-audit`, at
`e191b30c63957065317e14b18dd2de4a43832412`. All manuscript line
numbers refer to this revision.

| Pinned file | SHA-256 |
| --- | --- |
| [Manuscript](hc7_projective_plane_tangle_elimination.md) | `9dad335ada0d35e64da69de63923f779e5c0db37f71f38d6a2fdef129b8bdc47` |
| [Finite checker](../active/experiments/hc7_n1_tangle_probe/verify_cuff_model.py) | `b715eedb71545e6c4501e08313ba3fc23bdea558ab4ea0492fb74e518a3aa590` |

The final pass compared the manuscript at
`e430bcf63ef920551d80c50de04eafbeacd8798e` and the pinned revision. The
path-limited `git diff --no-ext-diff --no-color` had six additions and six
deletions and SHA-256
`df9a292f88b283a77305a4d4fafd4c898c39fcd1180b112f58cf5d82ac68a3bb`.
The preceding full audit, preserved in `0da1a02`, checked the proof and
checker against the working proof and its audit. Its findings on the
unchanged mathematics carry forward here. The final pass checked all six
edits in context and reopened the primary sources cited on the changed
lines.

GREEN means the inference or finite claim was checked. AMBER means the
pinned wording or locator needs a local correction with the repair
specified here. RED means an unresolved gap or false mathematical inference
in the theorem chain.

## Verdicts by claim

| Manuscript lines | Verdict | Finding |
| --- | --- | --- |
| 3 | **GREEN** | The two surfaces permit intermediate parallel edges, with simple host and target graphs. |
| 13–27 | **GREEN** | Component and contact bounds, all three marked quotient arguments and the model lift. |
| 29–33 | **GREEN** | At line 31, removing the open star leaves a Möbius band with the five-cycle link as its boundary and the entire $K_5$ in the band. Each rim edge can be pushed into the band with its endpoints fixed. |
| 37–43 | **GREEN** | The hypotheses, metrics and nesting checks carry forward. Line 40's pp. 13–15 cover the radial setup, metric and Theorems 5.1–5.2. Line 41's pp. 16–17 cover the feasibility setup and condition, and p. 17 contains Theorem 5.8. |
| 45–55 | **GREEN** | Fixed terminals, edge-identity lift, minimality and the pathwidth obstruction. |
| 57–65 | **GREEN** | Cleared rim, both freeness checks, topological feasibility and rooted $K_5$. |
| 67–75 | **GREEN** | Exact nested-zone parameters, common-neighbour cuts, degree count and diameter bound. |
| 79 | **GREEN** | The new locator covers model-dependent conformity on pp. 32–33, the statement of Theorem 28 on p. 33 and its proof on pp. 35–36. |
| 81–96 | **GREEN** | Extension parameters including the zero cases, apex coverage, literal witnesses and the exterior clearing. |
| 98–100 | **GREEN** | Depth, minimisation, restriction and the separation outcome pass. At line 100, $Q$ lies outside the surgery regions and every exterior chord with both ends in $\Omega'_i$ keeps its original drawing. Rim vertices in $U_i\cap V_i$ go into $A_1$, removing their incident chords from $G[W]$. |
| 102–106 | **GREEN** | Compatible disk gluings, embedding of the entire induced graph and three-contact bound, using surviving edges as specified at line 106. |
| 110–112 | **GREEN** | Noncircular thresholds, $N_2$ exclusion and the contradiction on $N_1$. |
| 116–120 | **GREEN** | Robust projective mesh, unique nonplanar component and the tangle axioms. |
| 5, 122–124 | **GREEN** | Theorem A follows with the separation lift and the representativity consequence. |
| 7, 126 | **GREEN** | Theorem B follows from Theorem A through the subdivision and minor lift. |
| 130–132 | **GREEN** | Two-apex test, one-apex obstruction, and the double-wheel freeness example. |
| 134–140 | **GREEN** | Line 134 names the four triangles correctly. The neighbours $124$, $235$ and $316$ attach along the three sides of face $123$ and yield the stated rim $1,4,2,5,3,6$. The pinned finite checker confirms the opening and cuff model. |
| 142–146 | **GREEN** | Scope of single enlargements, unbounded width examples and the limits of the spherical conclusion. |

## Findings carried forward from the full audit

| Item | Verdict on the revision | Re-audit result |
| --- | --- | --- |
| 1. Line 3 and LT locator at 41 | **GREEN** | The multigraph qualification is exact. The locator now covers both pages of the feasibility material and identifies the theorem's page. |
| 2. Lemma 3, lines 47, 53 and 55 | **GREEN** | The contraction lift now preserves individual parallel edges. The hitting argument uses all $(t+2)^2$ unions. The underlying simple graph has the requisite singular $X$–$Y$ linkage and unchanged pathwidth. |
| 3. Proposition 5, line 71 | **GREEN** | The parameters run from $d_0+1$ to $d_0+113$. The first open zone contains the whole closed $d_0$-ball, with 15 intervening cycles and final radius $d_0+115$. |
| 4. Proposition 6, lines 90–92 | **GREEN** | $2\le t\le t_a$, the actual count $n\le b$, and both zero cases are explicit. The extension and clearing bounds use the fixed upper bound $b$. |
| 5. Proposition 6, lines 98–100 | **GREEN** | The unnumbered depth definition and Definition 19 are correctly cited. The pair of node counts strictly decreases and changing lens sides preserves both counts for every candidate grounded cycle. |
| 6. Proposition 6, lines 98–106 | **GREEN** | The surviving-rim qualification at line 100 agrees with the edge ownership and with line 106's quantification over edges of $G[W]$. The disk gluings, induced embedding and contact bound follow. |

## 1. Components and the annulus

**Lemma 1.** The unused vertex in $W$ certifies a genuine separator
$N_G(D)$. Seven-connectivity gives $|N_G(D)\cap A|\ge4$. Contract
only selected components with the same apex neighbourhood $U$. For
$|U|\ge6$, six marks and six hubs give five mixed bags and two
singletons. For $|U|=5$, the marked quotient of $G-U$ is connected.
A shortest path over all pairs of marks contains no third mark. Split
it at an edge and use the remaining four marks with four hubs, plus the
unused hub.

For $|U|=4$ use 98 marks. A cut of size at most two in the quotient
separating marks would lift to a cut of at most the same size in
$G-U$: for each deleted mark, restore its original component on
the shore with at least half its undeleted neighbours and instead
delete the at most one minority neighbour. Marks have no edges
between their preimages. The resulting bound contradicts
three-connectivity. Menger now gives a theta through two chosen marks
and a two-fan from the third to it if needed. A path in the theta
between the fan ends can use both theta ends, including when a fan
end is itself a theta end.

If the first cycle omits fewer than three marks, it contains at
least 96. A bypass with three marks on each open arc suffices. In
its absence, the contacts of any off-cycle component all lie within
the third marked vertex on either side of a fixed contact, an interval
with at most seven marks. The chosen indices $0,16,\ldots,80$ have
cyclic spacing at least 16. For each of the three pairs, trim a path
between the two open arcs avoiding the pair to consecutive contacts
on opposite arcs. The short arc bypasses exactly one chosen mark
and at most one other interior mark. The three short arcs are
disjoint. Contacts from two such arcs have more than seven marks
between them in each direction, so their paths cannot share an
off-cycle component. Replacing the three arcs leaves at least 90
marks and omits the three bypassed marks. Three cyclic intervals
containing marks, three omitted marks paired with hubs, and the
unused hub give seven bags. Expanding the marked components within
their own bags preserves the model. Thus there are at most 97
components per neighbourhood class and the asserted number of contacts.

**Lemma 2 and the rooted bounds.** The ten specified faces give two
incidences at every edge, connected cycle links and Euler characteristic
one. Remove the open star, retain the boundary and push the five rim
edges into the Möbius band. Relabel its five marked vertices to realise
any requested order. A cap vertex joined to all roots would turn a
disk-rooted $K_4$ into a planar $K_5$ minor or a band-rooted $K_6$
into a projective-planar $K_7$ minor, contrary to the simple Euler
bounds and minor closure.

**Lemma 3.** In the minimum-edge multigraph, the cycle-edge contraction
leaves both terminal sets and the annulus intact. A shared linkage
edge contracts within one path. If an endpoint is off the linkage,
no two paths coalesce. Cycles retain at least $t$ vertices because
they still separate the two terminal sets. In lifting a solution,
only one object in each family uses the merged vertex. Keep the
original endpoint at a common surviving edge incidence. If two
common incidences lift to different endpoints, both objects use the
old contracted edge. A formerly singleton intersection cannot split
into disjoint choices of the two endpoints, since the lifted cycle
still separates the lifted path's terminals. These cases preserve
both disjoint families and each path intersection, including with
parallel edges. Minimality then gives a spanning linkage sharing
no edge with the nest.

A same-cycle excursion outside the inner disk and without intermediate
cycle contacts can replace one arc of that cycle. Exactly one choice
gives an enclosing cycle by mod-two crossing parity, and the other
cycles are avoided. This drops at least one edge off the linkage.
For a maximal contact triple $i+1,i,i+1$, the pocket avoiding the
rest of $C_i$ has no terminal. A linkage edge entering it from the
bounding arc has to leave through the same cycle, a forbidden excursion.
If both directions go outwards, their first returns give a larger
triple through $C_{i+2}$. At the last cycle the direction towards
the inner terminal must return. Thus rerouting through the empty arc
drops edges off the nest. Each final suffix ascends strictly, and
an earlier excursion reaching $C_j$ supplies two disjoint
transversals through $C_2,\ldots,C_{j-1}$. At $j\ge t+4$ this
gives $t+2$ disjoint transversals with the $t$ final suffixes
and $t+2$ disjoint cycles. All their cross-pair unions are connected
and pairwise intersect. Using fewer than $t+2$ vertices misses
both a cycle and a transversal, hence their union.

The original spanning linkage is singular, as a different
fixed-terminal linkage omits at least one edge outside the nest.
A distinct linkage after simplification lifts to a distinct one in
the multigraph. Pathwidth depends on vertex adjacencies, so dropping
parallel copies is harmless. The intervals of bags meeting the
unions must have a common bag with at least $t+2$ vertices,
contradicting the $t+1$ bag-size bound of DKW Lemma 5.1.
The last $s$ cycles start at $C_{t+4}$ and are orthogonal.

## 2. Rooted projective minors and the bounded exceptional set

**Metric and nesting.** In the common radial drawing, the DT
strict walk-length convention can add at most one to the LT
distance, with truncation at the tangle order. A doubled radial
spoke bounds the distance between incident vertices and faces.
For incidences of an edge, the loose bound four also covers
repeated corners. Apply LT 5.2 to the small side comprising that
edge and its ends, with all vertices in the other side. The
witnessing radial disk contains the radial face of the edge and
its boundary, including the endpoints and incident face markers.
Its at most two primal vertices give DT distance at most three.
For a previous request $t$, the open zone has radius $t+2$,
and the boundary is within $t+6$ using incidence. A request
$t+7$ puts the whole previous closure strictly inside. Disk-side
uniqueness gives inclusion on $N_1$. On $S_0$ fix the side
using a point of a far edge, outside both closures at the chosen
order.

**Lemma 4.** Lemma 3 needs exactly fifteen intervening cycles for
$t=s=6$. The starts are inside the innermost new cycle $C$.
Clear $C$, preserving its rim, at cost $4\lambda+2$. Each
prefix meets the retained drawing at its first contact alone,
and the six orthogonal paths give disjoint tails that do not
re-enter the cleared disk. If a small side of order at most four
contains the five contacts, one tail is disjoint from its separator.
Its first edge gives a radial witness disk by LT 5.2 and its whole
tail stays there. One of the five outer cycles misses this radial
cycle. The tail crosses that outer cycle, so the radial cycle is
outside it and its disk contains the whole inner disk. This uses
the unique disk side on $N_1$. Its radial edges are in unchanged
faces, and in the original metric $x$ and the tail terminal then
have distance at most five. The terminal is outside a zone
containing the closed $d_0$-ball with $d_0\ge5$. This proves
freeness of the five contacts.

A path from $u_1$ to the endpoint of a far edge has edge-distance
steps at most eight. The first crossings of levels $\eta+20$
apart have overshoot at most seven. Even allowing two incidence
shifts of four and the metric conversion, the chosen faces are
sufficiently separated. The margins also put each marked edge
farther than two from both path ends. An order-at-most-one small
side containing an edge's endpoints contains that edge, and LT 5.2
then supplies a disk with at most one primal contact. The path
crosses its boundary at most once. Thus one endpoint of the path
would belong to the disk with the edge, giving distance at most
two. The ten edge pairs are free.

A disk inside the cleared face can meet the rim at precisely the
five marked vertices. Each of the ten edge disks lies on one
incident side and meets the drawing only at the edge ends. All 11
closed disks are disjoint, with 25 distinct contacts. Cap the
template band by the first marked disk and cut the ten edges
through ten separate marked disks. The five resulting stars have
disjoint disk neighbourhoods meeting the marked disks just at
the chosen contacts. A surface homeomorphism carries the marked
disks to the actual ones. Move disks along arcs away from the
others, and match marks by boundary maps extended in collars.
The $K_5$ labels can follow the realised cyclic direction at
the five-contact disk, and two marks on a circle can be matched
in either direction. LT 5.8 supplies connected pieces with exactly
their prescribed contacts. The ten edges witness all clique
adjacencies, the prefixes add the five roots, and the sixth
start stays in the cleared interior.

**Proposition 5.** The order threshold includes the DT rooted
$K_6$ threshold $d_0$, so an apex cannot have six pairwise
$d_0$-separated neighbours. At most five balls cover each apex
neighbourhood. Use the same centres for all pairs assigned to
that apex. The 17 requests give the strict inner containment
and fixed outer radius recorded above. With six paths, the unused
sixth root can be assigned to one of the two apices when their
own edge is absent. Otherwise Menger gives at most five vertices
to separate the group from its rim. Each deleted component is
internal and has no neighbours off its deleted set outside that
separator. Compute these deletions in the original $F$, then
take their union. This preserves all original $F$-neighbours
of surviving vertices outside $S$, even for overlapping zones,
and eliminates all common-neighbour groups there.

The degree sum is at least
$6(|V(F_0)|-|S|)+x$, where $x$ counts vertices outside $S$
with no apex neighbour, and is at most $6|V(F_0)|$. Thus
$x\le6\sigma$. The original centres at radius $\lambda$ cover
both the deleted vertices and the apex neighbours, and at most
$7\sigma$ singletons suffice for the rest. The adjacency graph
of nonempty assigned classes is connected. Adjacent centres
have distance at most $2\lambda+4$. Adding the endpoint
radii gives the displayed loose diameter bound. A far edge
has full-order distance and is within four of an endpoint.
This yields a fixed strict order bound.

## 3. Extensions, literal conformity and vortex surgery

**Extensions and retained graph, lines 79–96.** A distinguished
cell is a $1$-vortex in DT's path-count convention. Lemma 32
covers whole societies, including non-boundary neighbours of
non-major apices. The deletion numbers $a(K_7,S_0)=3$ and
$a(K_7,N_1)=1$ follow from the $K_4$ and $K_6$ embeddings
and the corresponding Euler bounds. Thus there are at most two
major apices in either case. The Lemma 32 proof starts at
$t=2\varphi$ with $\varphi$ chosen at least one. Its spacing
is $f(t)$ and the number of representatives is at most
$b=k_0+42a$. After $j<n$ extensions their spacings are at
least $f(t)-j(12t+2)$. This pays both types of distances in
Lemma 35, keeps unprocessed representatives out of the $3t$-zone,
and leaves more than $2R+10$. The fixed recurrence bounds the
maximum depth at every stage and the initial order pays every
$12t+2$ loss. An initially assigned nearby cell has already
been absorbed or its distance has not increased, so Lemma 35(5)
absorbs it at the appropriate step. The construction stops before
the triangle cleanup and retains every unchanged cell. If $n=0$
there are no distinguished societies or non-major apex neighbours
off $A_0$. If $b=0$ there are no apices either. In both cases
the literal skeleton argument applies with no surgeries.

A vertex inside an unchanged cell could attach only to the cell's
at most three boundary vertices and the at most two major apices.
The high-order skeleton has a vertex outside that cut. Hence
seven-connectivity forbids such an interior. Each unchanged linked
cell therefore is a clique on its contacts, with actual edges
uniquely allocated to cells. The model relevant to Proposition 6
is the cellwise one in DT's construction. Its witness for each
retained cell edge is the literal edge. The Lemma 35 clearing
keeps those witnesses, and each subsequent literal clearing
restricts their set. For an ambient separation of order below
the final order, the witness allocation gives a skeleton separation
of at most the ambient order by taking the model bags hit by the
ambient separator. Any additional isolated-vertex placements with
the same edge allocation give the same orientation below the order.
Restrict the witness equalities through the successive clearings
to obtain the final equality for the inclusion of $Q$. This
works for the specified tangle on the sphere as well as on
$N_1$.

Requests $2+7j$, $0\le j\le s$, give $R=4+7s$.
Overlapping closed disks would give a boundary vertex in both
closures, including the containment cases on the sphere. Its
distance via the two centres is at most $2R+8$, excluded by
the spacing. Clearing these disjoint outer disks keeps all their
rim edges. Disjointness leaves the atoms of later disks intact
and their distances cannot increase. The total loss is at most
$b(4R+2)$. The resulting $Q$ is connected and cellular and
is disjoint from all later cuts.

**Tightness in the literal collar, lines 98–100.** The distinguished
society is one cell. Each collar edge is assigned one lens,
including rim lenses on the inside. A grounded cycle around a
genuine vortex consists of literal collar edges because grounded
cycles use no vortex edge. Its trace differs from its literal
cycle only in thin edge collars fixing the cycle nodes. Changing
lens sides crosses no other node or vortex, preserving the open
and closed node sets for every candidate and the nesting of
disjoint cycles. This permits one comparison class before and
after restriction to the final rim. A cell with at most three
contacts can be retained directly. The depth equality follows by
enlarging disjoint segments to complementary intervals in one
direction and trimming each DT path at consecutive boundary
contacts across the split in the other direction. The trimming
preserves disjointness.

With $s\le\theta_*/2$, the inward replacement in the proof of
TW Lemma 28 lies in the old disk, keeps the vortex inside and
misses the other cycles. The replacement therefore remains
nested. Every retained node was in the old closed disk. Removing
an old boundary node reduces its closed count. If the counts
tie, the bypassed arc is one literal edge, so simplicity forces
an internal node on the detour. It moves from the open disk
to the new boundary and reduces the open count. The new nest
is strictly smaller by the pair ordering. This also covers the
single-edge bypass case not justified by a decrease of the
closed count alone. A smaller nest in the restricted society
is eligible in the original collar by edge ownership and trace
invariance. The asserted $\theta_*$-tightness follows. The
nest length, depth and $18\le\theta_*$ match Lemma 31. Since
$S_{18}$ contains $K_7$, its separation alternative applies
with order at most $12\theta_*(18-1)$.

**Assembly and contacts, lines 100–106.** The edge ownership at
both rims keeps exterior chords outside even if both ends lie
on the rim. The separation puts every rim vertex in $U_i$.
Any rim vertex also in $V_i$ is removed into $A_1$, together
with all other separator vertices. Hence every *surviving* rim
vertex is in $U_i\setminus V_i$ and occurs on the boundary of
the vortex-free rendition, in the inherited order. A disk
homeomorphism can match these nodes to their positions, with
reflection if required. Outside edges having both endpoints
retained, including exterior chords, keep their original drawing.
The strict $V_i$-shore has no remaining neighbour outside it
after the separator is deleted: the old exterior attachments
were in the rim in $U_i$, and the separation excludes edges to
the strict $U_i$-shore. Thus every edge of $G[W]$ is either
retained outside or in one of the retained disks. Local edges
among at most three nodes can be drawn in each separate open
cell. This draws the entire induced graph without moving $Q$.
The other components off $A_1\cup W$ stay inside individual
cells, with at most three neighbours in $W$. The proof includes
a small distinguished cell retained as a single cell. The
separator sizes give $a_1(a)$, and Lemma 1 gives
$u_1(a)=291\cdot 2^{a_1(a)}$.

## 4. Global deductions and examples

**Lemma 7.** If arbitrarily fine meshes became planar after at
most $b$ vertex deletions, fix the number of deletions along a
subsequence and let their positions converge. An embedded $K_5$
can be moved off the finite limit set. Choose its vertex disks
and disjoint edge arcs with positive clearance from forbidden
incidences and the limit set. The 1-skeleton of the union of
closed mesh triangles meeting any of these connected compact
sets is connected. For sufficiently fine mesh the intended
incidences survive and no unwanted ones appear. Trim each
edge path and assign its interior to one endpoint bag to obtain
a $K_5$ minor after deletion. Uniqueness follows since a
nonplanar connected projective drawing contains a one-sided
simple cycle. Otherwise its embedding lifts to the sphere
using the trivial image of its fundamental group. Two one-sided
cycles in $N_1$ cannot be disjoint. Every separator hits at
most its size in model bags, and the unique nonplanar component
after deleting those indices lies in one strict shore. For
three separations delete their union of at most $3(\Th\eta-1)$
indices. The new nonplanar component lies in the chosen component
for each earlier deletion, so its model misses all three small
sides. Each small side individually omits vertices.

**Theorem A.** Both bounds on deletions are fixed before $h$,
then the nondecreasing $\varphi$, then DT's $\alpha$ and
ambient order. The Klein-bottle theorem eliminates $N_2$.
On $N_1$ the connected component $F$ containing the cellular
$Q$ is cellular, since a connected extension subdivides its
disk faces. An $F$-normal noncontractible noose is $Q$-normal,
so Theorem 24 supplies respectful order at least $h(a)$ for
$F$. All edges at $F-T$ belong to $F$ or reach $A_1$.
Proposition 5 gives the contradiction.

For a host having the fixed mesh minor, the mesh tangle must
therefore use a sphere arrangement. At $S=A_1\cup T$, the
small side cannot be the $W$-side. In the deleted host its
literal witness allocation would give a small side containing
every edge of $Q$, contrary to DT Lemma 16. Lifting the deleted
tangle puts the same strict shores in the host separation.
Changing assignments on $S$ alone cannot reverse orientation,
since the two supposed small sides and the small separator
side would cover the host. The mesh definition now locates its
nonplanar component in $W\setminus T$, contradicting planarity
of $G[W]$. DT Theorem 23 supplies the uniform representativity
threshold for the fixed $P$, including for noncellular
input drawings.

**Theorem B.** The underlying simple linked skeleton is a host
minor by combining the rooted cell models along corresponding
contacts. The respectful order on either nonspherical surface
bounds representativity. Subdivide each edge once to get a
simple drawing with the same representativity. A normal noose
through a subdivision vertex can slide the contact to an original
endpoint and then split at repeated points. At least one
constituent is noncontractible, and it uses at most the
original number of contacts. A minor bag of $P$ containing
only subdivision vertices would consist of one degree-two
vertex, impossible at minimum degree three in $P$. Retaining
original vertices in each bag therefore keeps it nonempty and
connected after suppression. A witness at a subdivision vertex
lifts to the original edge, since the other endpoint of its
subdivided edge lies in that bag. Thus $P$ would lift to the
host on $N_1$. This argument is independent of the conformal
model selected for the arrangement. The same bridge underlies
the inherited $N_2$ exclusion. A minimum host is seven-chromatic
by vertex minimality and satisfies Mader's contraction-critical
hypothesis. It excludes the $K_7$ exception.

**Examples and scope.** In $K_2\vee H$, deleting at most six
vertices either leaves a universal vertex or deletes at most
four vertices of the five-connected $H$. At least five bags
of a $K_7$ model would miss both apices, contradicting planarity.
Four colours on $H$ and two on the apices suffice. Two-apex
planarity is minor-closed by deleting bags meeting the apices,
so it excludes a mesh robust against two deletions. The
one-jump example has degree sum $6n-4$. Deleting one vertex
of a graph of minimum degree seven would leave minimum degree
at least six, which is impossible on $N_1$. In the double-wheel
example a $K_7$ model in the triangle sum would restrict to
one side, using adhesion edges for excursions and adjacencies
between adhesion bags. Neither side permits it. The projective
base is five-degenerate by Euler and the cap admits the stated
four colours, with matching colours on the facial triangle.
The order-three disk separation is small on the cap side even
at high representativity, so a prescribed five of the hub's
six rim neighbours are not free.

The cuff's hexagon is the boundary of the central triangle
plus one attached triangle on each of its three sides. The
even chords connect the seventh bag, and the odd chords restore
the three deleted edges between odd bags. The cycle and matching
give its remaining adjacencies. In the wheel variant, the
three crossings each concern one odd chord and the intervening
even spoke. The outer projective core supplies the other rim
edges, giving the six rim singletons and centre. The cited
facial-square and shallow-grid examples concern sufficient
configurations. For Hegde–Thomas, the relevant types in the
projective example are 1, 3 and 5: remove a jump endpoint, a
split vertex, or the jump endpoint of the conforming double
split, respectively. This supplies a deletion only in the
enlargement. Successive applications can reuse its local witness.

In the cylindrical examples the end-row degrees are five,
interior-row degrees six and cap degrees at least five.
A short cycle avoiding caps lifts to the strip with bounded
disk of horizontal span at most two. With $i\ge3$ interior
vertices and $b\le4$ boundary vertices its interior degree sum
is at most $(3i-6)+(3i+b-3)<6i$, a contradiction. With
$i=1,2$ every interior vertex has at most $b+i-1\le5$
neighbours. A short cycle through a cap uses at most one other
intermediate rim or next-row vertex and bounds one or two
triangles on one side. The Brinkmann–McKay criterion gives
five-connectivity. The square grid has the row/column-union
bramble of hitting number $m$, proving the width claim by
tree Helly. Theorem 21 can request the higher order before
cleanup, which then occurs on the sphere with at most two major
apices. The recursive clique-sums in Theorem 12 have virtual
edges and require a separate lift. The existing logarithmic
bound concerns minimum hosts. A constant bound and the
six-colouring conjecture remain open.

## 5. Finite verification

The pinned [cuff checker](../active/experiments/hc7_n1_tangle_probe/verify_cuff_model.py)
was run with

```sh
UV_CACHE_DIR=/tmp/hadwiger-k7-uv-cache uv run python3 active/experiments/hc7_n1_tangle_probe/verify_cuff_model.py
```

It printed `PASS: K6 triangulation, hexagonal opening and K7 cuff model`.
It checks edge incidence, vertex links, the opened rim, the model
bags and their pairwise adjacencies. The negative tests remove
one specified odd chord or one specified matching edge and
invalidate the displayed bags.

**Independent $S_{18}$ check, GREEN.** Use rows $0,\ldots,17$
and columns modulo 72. In row zero add the two chords in each
block $4j,\ldots,4j+3$ as in TW Definition 1. For $j$
modulo 18 take a bag $Q_j$ with row-zero columns
$4j-2,4j+1,4j+3,4j+4$ and row-one columns $4j-2,\ldots,4j+1$.
These are disjoint connected bags. Row-one edges join consecutive
bags and a crossed chord joins $Q_j$ to $Q_{j+2}$.
For $q$ modulo 3 let $A_q$ be the union of
$Q_{6q},Q_{6q+2},Q_{6q+4}$ and $B_q$ the union of the
next-indexed three bags. To supply the three missing
$A_qB_{q+1}$ adjacencies, assign row-two columns
$24q+16,\ldots,24q+22$ to $A_q$ and the next six columns
to $B_{q+1}$. The disjoint intervals attach to their own bags
and the edge between the intervals gives the adjacency.
Use all of row three for the seventh bag. A separate Python
check under `uv` built the exact product and crossed edges,
tested disjointness and connectivity of the seven bags, and
checked all 21 adjacencies.

## 6. Primary-source verification

The preceding full audit downloaded and hashed the PDFs and checked the
theorem statements, definitions and proofs listed below. The final pass
rechecked the Liu–Thomas and Dvořák–Thomas locators and Thilikos–Wiederrecht
Lemma 31 against those sources. Page numbers are printed page numbers
unless indicated otherwise.

| Primary source | Downloaded PDF SHA-256 |
| --- | --- |
| [Dvořák–Thomas, arXiv:1401.1399](https://arxiv.org/pdf/1401.1399) | `31f30c66e1d1ba3a687db8837546fe9dc614322e3b2e1479300a15fa9d94b368` |
| [Liu–Thomas, Excluding Subdivisions of Bounded Degree Graphs](https://thomas.math.gatech.edu/PAP/exclsubdbded.pdf) | `636fe832bbb83d274f8cedfbb0d043412acb19ee89105710cfa3580dca44b6ae` |
| [Diestel–Kawarabayashi–Wollan, The Erdős–Pósa property for clique minors in highly connected graphs](https://www.math.uni-hamburg.de/home/diestel/papers/EP_clique.pdf) | `cd5bb85a509e6be5bfbdcf634c70ee5c39cde26ab549d32634841d5414a358be` |
| [Thilikos–Wiederrecht, arXiv:2207.04923v4](https://arxiv.org/pdf/2207.04923v4) | `730abfc29474deec0832411f3fd95933e91d433810c9c5f98477bf347d657447` |
| [Robertson–Seymour, Graph Minors X](https://web.math.princeton.edu/~pds/papers/GM10/paper.pdf) | `4c5305859c04b69972caa989bcedfbd7bb457f0349cebbed9196e3468faf2a0e` |
| [Robertson–Seymour, Graph Minors XVI](https://web.math.princeton.edu/~pds/papers/GM16/paper.pdf) | `1f804bd8ff701a5ae99702635b3a5d8f1bf3cfcbd89710179e61be2660d550d7` |
| [Robertson–Seymour, Graph Minors XVII](https://web.math.princeton.edu/~pds/papers/GM17/paper.pdf) | `3725393a697044d3598362389986057c782a01d4fd11e85c936c79abdb1e156a` |
| [Hegde–Thomas, Non-Embeddable Extensions of Embedded Minors](https://thomas.math.gatech.edu/PAP/disks.pdf) | `1ea3880a8dbe9b6ce18df581e0e0798bde93d017a5796265e9e87565b2b1ee9d` |
| [Brinkmann–McKay, Construction of planar triangulations with minimum degree 5](https://users.cecs.anu.edu.au/~bdm/papers/min5paper_sc.pdf) | `53da3a047fe7df4824aa0abce5fe77565d245ae52126a45047031e65f9984d4d` |
| [Mader, Göttingen scan of Math. Ann. 175](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0175/PPN235181684_0175.pdf#page=264) | `3f6ee72230966ba9189f0797470b9860d903b88ffdc7751e76c1d28cf2a2af54` |

### Dvořák–Thomas

| Exact location | Verified wording, hypotheses and use |
| --- | --- |
| p. 19, separation and tangle axioms, Lemma 16 | Edge-disjoint subgraphs cover the graph. The order is the size of the vertex intersection. The second member of an oriented separation is large. For order at least 2 a small side cannot contain every edge, even if the large side has isolated vertices. The surrounding text says membership depends on the edge allocation. |
| p. 20, deletion | For `\|Z\|<θ`, the tangle in `G−Z` has order `θ−\|Z\|`. The antecedent in the PDF literally has `Z⊆V(A∩B)` after writing `A=A′−Z`, `B=B′−Z`. The unprimed expression is a source typo. The original separator must contain `Z`, as stated in Robertson–Seymour (8.5). |
| pp. 21–24, segregation, tangle centrality, `p`-vortex, skeleton | Societies are edge-disjoint and share only contacts. A cell has at most three contacts. The vortex bound uses all disjoint paths across each split into two contiguous intervals. Centrality forbids the large side from being a subgraph of a society. The graph of the cell cliques may have parallel edges. |
| p. 29, Theorem 23 | Input is any graph “drawn in Σ” with representativity above the threshold, and `Σ` is nonspherical. No cellularity hypothesis is present. The target graph must be drawable in the same surface. |
| p. 30, Theorem 24 | On a nonspherical surface at representativity `θ`, the unique tangle of order `θ` has every normal noose of fewer than `θ` contacts oriented towards the complement of its disk. Respectfulness conversely implies representativity at least the order there. |
| pp. 31–32, radial graph, distance and Lemma 26 | Vertices represent themselves, face atoms map to their face marker and edge atoms to the radial face containing them. The minimum restraint index uses walk length **strictly less** than `2ℓ`, with `ℓ<θ`; otherwise truncate at `θ`. The following illustration claiming `2n` for a chain of quadrangles has an off-by-one under the printed strict definition. Lemma 26 gives an edge at distance **equal** to the order from every atom in a 2-cell drawing, including either a vertex or a face. The statement allows `θ≥1`; the manuscript works at large order. |
| p. 32, Theorem 27 | 2-cell embedding, respectful tangle at least `θ₀`, an embeddable target and a partial injective assignment with all pairs at distance at least `θ₀`. It gives that particular rooted minor. |
| pp. 32–33, model-dependent conformity and linked cells | A root bag and edge witness come from each linked cell's rooted clique model. The induced ambient tangle consists of the separations whose witness allocation agrees with an orientation of the skeleton tangle, and must be contained in the specified ambient tangle. |
| pp. 33, 35–36, Theorem 28 and proof | `k,p` precede any positive nondecreasing `φ`, then `θ>α`. The output uses `𝒯−A`, a surface excluding the fixed minor, the 2-cell embedding, a respectful conformal tangle of order at least `φ(\|A\|)`, and pairwise face spacing at least `φ(\|A\|)`. The proof uses `k=max(q,1)`, `p=2p₀+2`, and a distinguished cell if there is no non-cell vortex. It constructs the slope from the arranged portrayal and asserts conformity in the context of the linked-cell model specified just before the theorem. The distance/extension argument in Lemma 35 uses the same model with witnesses outside the extended society. Lines 94 and 112 use the cellwise model in that construction. In the p. 36 discussion the first of the two face-intersection branches has an apparent omitted negation. Its `Σ₀` disk is the no-cuff case, while the next branch uses the I-arc of the one-cuff case. GM XVII (6.3)–(6.4) confirms these distinct cases. |
| pp. 37–38, `a(H,Σ)`, representatives and Lemma 30 | `a(H,Σ)` is the minimum vertex deletion size to the surface. A major apex sees at least `2\|E(H)\|` small linked cells whose representatives are `2φ`-separated. With at least `a(H,Σ)` major apices, the rooted-minor lift forces `H`. The proof's `B−H` is a source typo for `H−B`. A contact to the interior of a linked cell is assigned to a boundary bag covering the contact vertex. |
| pp. 38–39, Lemmas 31–32 | Lemma 31 clusters at most `n>0` centres with a positive nondecreasing spacing function and preserves prescribed distant centres. Lemma 32 bounds the representatives by **at most** `k+2a\|E(H)\|` and the major apices by `a(H,Σ)−1`. The cell-apex coverage is at distance `<t`; the representatives themselves are spaced `≥f(t)`. The proof explicitly ranges over any society containing a neighbour of a non-major apex. |
| p. 40, Lemmas 33–34 | For `2≤t≤θ−3` obtain an open `(t+2)`-zone containing all atoms at distance `<t`. A zone's radius bound applies to atoms in its open disk; boundary atoms require the incidence estimate. Clearing with `θ≥4t+3` yields the unique order `θ−4t−2` respectful tangle conformal via inclusion. Atom distances decrease by between zero and `4t+2` when old atoms are contained in the corresponding new atoms. |
| pp. 41–44, extension construction and Lemma 35 | `p≥1`, `t≥2`, `φ≥18t+20p+2`, centrality, all unchosen cells linked, designated `p`-vortices, a 2-cell drawing and the order-`φ` conformal tangle. Both kinds of specified inter-site distances are strictly greater than `12t+2`. The extension gives depth `3t+4p`, order `φ−12t−2`, distance loss at most `12t+2`, retained centrality, and absorption of linked cells at distance `≤t`. The printed set in (3) is `S′∖{s′}`. Unchanged cells keep their arrangement and the new face is bounded by the actual cycle. |
| pp. 44–46, Lemma 36, proof of Theorem 21, and statements pp. 9, 24 | Lemma 36 runs the extensions first, obtaining full non-major apex coverage, then coalesces disks selected using triangles for Theorem 21(ii). Theorem 21's proof picks positive nondecreasing bounds over the permitted surfaces and feeds its requested order into Theorem 28. Its apex bound is the one in Theorem 21(i). Theorem 12 instead produces clique-sums of almost embedded pieces with bounds on the vortices, majors and triangle faces. |

The original Robertson–Seymour statements independently verify the
two delicate source interfaces. Graph Minors X (6.1), printed p. 170,
uses agreement on the specified model edge set. Its (8.5), printed
p. 177, places `W` in the separator of the **original** separation.
Graph Minors XVII (6.3)–(6.4), p. 14 of the author PDF, specify the
small cut-off portrayal regions for same-cuff normal I-arcs and
normal O-arcs in redundant central portrayals, respectively. These
underlie the cases used in DT's slope construction. [Graph Minors X](https://web.math.princeton.edu/~pds/papers/GM10/paper.pdf) · [Graph Minors XVII](https://web.math.princeton.edu/~pds/papers/GM17/paper.pdf)

### Liu–Thomas

| Exact location | Verified wording, hypotheses and use |
| --- | --- |
| §3, p. 7, freeness | There is no separation in the tangle of order strictly less than the set's size with the set contained in the small side's vertex set. Contact vertices in the separator count as on the small side for this definition. |
| §5, pp. 13–15, metric and Theorem 5.1 | Radial drawings use one marker in each face and one spoke per corner, with vertices alternating with primal graph edges. The distance uses half the length of the shortest witnessing closed walk of length `<2θ`. Equal atoms are at zero and no witness gives `θ`. Thus for distinct atoms `d_DT=min(θ,m_LT+1)` with a common tangle and corresponding radial drawing. Theorem 5.1 certifies the metric on atoms of a 2-cell drawing. |
| p. 15, Theorem 5.2 | For a separation below the order in a 2-cell drawing with at least one edge, a side is small exactly when every edge is in a tangle-selected disk of a radial cycle whose primal vertices all lie in the separator. A radial cycle with `h` primal contacts has length `2h`. This gives the bound `h` in LT and at most `h+1` in DT. Parallel radial spokes can form a 2-cycle, so both the up-to-four-contact and up-to-one-contact uses in Lemma 4 are covered. |
| p. 16, Lemma 5.7 | From a `λ`-zone and order at least `λ+8`, obtain a `λ+7`-zone whose cycle is disjoint from the first cycle. Its proof uses neighbourhoods of the first boundary's vertices. The manuscript's DT proof gives strict inclusion using the different metric and explicit incidence bound. |
| pp. 16–17, topological feasibility and Theorem 5.8 | The ambient surface is connected, including `N₁`. The drawing is 2-cell. The closed disks are pairwise disjoint and meet it exactly in their boundary vertices. The total contact bound is `z`, the order and pairwise distances of disk-interior regions are at least `θ≥z`, and the contacts of each disk are free. For contact groups `Z_j`, feasibility means disjoint disks `D_j` with `D_j∩(⋃Δ_i)=Z_j` as actual point sets. The resulting connected subdrawings are disjoint and meet the contacts exactly in `Z_j`. There is no 3-connectivity, simplicity or facial-cycle condition. The setup begins on p. 16. Both the explicit feasibility condition and the theorem appear on p. 17. |

[Liu–Thomas, §§3 and 5](https://thomas.math.gatech.edu/PAP/exclsubdbded.pdf)

### Diestel–Kawarabayashi–Wollan

The definition on p. 9 makes a singular `X`–`Y` linkage spanning and unique
among `X`–`Y` linkages. The exact bound in Lemma 5.1 is path-width at most
`|𝒫|` for a graph containing it. The proof uses bags of size at most
`|𝒫|+1`. Lemma 5.4, pp. 9–11, uses a linkage inside a union of graphs of
which one is plane, and allows choosing a different outer terminal set.
Lemma 5.4 supplies the rerouting strategy. Manuscript Lemma 3 proves the
fixed-terminal version used here. [Diestel–Kawarabayashi–Wollan, §5](https://www.math.uni-hamburg.de/home/diestel/papers/EP_clique.pdf)

### Thilikos–Wiederrecht, version 4

| Exact location | Verified wording, hypotheses and use |
| --- | --- |
| Definition 1, p. 5, §1.3 p. 6, §3.4 pp. 40–42 | `S_k` is `C_{4k} □ P_k`; in cyclic one-based positions `4i−3,4i−2,4i−1,4i` at the first path vertex, add the two diagonals, for `1≤i≤k`. Section 1.3 explicitly states `K₇` is a minor of `S₁₈`. Definition 46 identifies the boundary blowup of a plane `K₄` with triangular outside face as `K₇`. Lemma 47 gives a function `g(t,s)` for cylindrical-grid blowups with Figure 15, rather than a numerical formula for `g`. The explicit branch sets above check the precise `18` and the disjoint blocks independently of the figure. |
| Definitions 12–14, pp. 13–15 | Disks have disjoint interiors and can intersect only in vertices; every open edge is in a disk interior. Nodes are the vertices in no disk interior, the contacts of a cell are its boundary nodes, and at least four contacts makes a vortex. A disk rendition has precisely the society vertices as nodes on its boundary, with the prescribed cyclic order as one of its two directions. |
| Proposition 17 and following depth paragraph, pp. 16–17, Definition 19 p. 18 | There is no Definition 17. The numbered item is the Flat Wall Proposition. The depth definition is the unnumbered transaction paragraph, and Definition 19 specifies the society of a vortex by the disk order, up to reversal. Depth is the maximum size of a linkage of boundary paths between disjoint segments, with no internal boundary vertices. Trimming shows exact equivalence to the DT bound convention. |
| Definitions 22–23, p. 20 | In a cylindrical rendition only the designated cell may be a vortex. A grounded cycle uses at least two cells and no vortex edge. Traces select a side at a two-contact cell and avoid the third contact at a three-contact cell. The traces of the disjoint grounded cycles bound strictly nested closed disks containing the indicated connected set. |
| Definitions 25–26, pp. 22–23 | The outer cycle has exactly the society boundary vertices. For tightness require either a hitting set of size at most `θ` for outer-to-vortex paths, or a subdisk containing the vortex with boundary only at nodes. The subdisk option requires a disjoint linkage of size equal to its boundary node count, at least `θ`, and the induced boundary society has depth at most `3θ`. |
| Theorem 27, p. 23 and proof p. 25 | For nonnegative integer `r,p`, the wall threshold is `49152p²⁴r+p^(10⁷p²⁶)`. It gives a grasped `K_p` model or the second outcome of Proposition 24 with the displayed tightness parameter `p^(10⁷p²⁶)`. The manuscript uses the inward replacement in the local proof. |
| Lemma 28, pp. 24–25 | `θ≥2`, positive integer `s≤θ/2`, a rendition of the nest about the vortex, depth at most `θ`. Either tight or a smaller `s`-nest in the society. The source lexicographic vector counts nodes in each disk. The inward rerouting is valid here with the manuscript's additional open-count tie-break. Changing which side of an edge lens carries the trace preserves the minimisation in the literal collar for the reasons checked above. |
| Lemma 31, p. 26, proof pp. 36–37 | Positive `t≤θ`, `θ`-tight rendition, nest length at least `12t²+c` for a universal positive `c`, depth at most `θ`. Either a shallow vortex grid of order `t`, or an at-most-`12θ(t−1)` vertex separation `(U,V)` with `V(Ω)∩V⊆U∩V`. The graph with a vortex-free disk rendition is exactly `G[U∖V]` with `Ω` restricted to `U∖V`. The separator is removed before taking this graph. The output drawing has its surviving contacts in the inherited cyclic order. |

[Thilikos–Wiederrecht, version 4](https://arxiv.org/html/2207.04923v4)

### Other cited sources and inherited results

- **Robertson–Seymour, line 138.** Ingredient 4 on printed p. 2
  describes adding the distance-two boundary edges to a plane graph
  and reports that the resulting graph can have a `K₇` minor. This is
  an existential illustration. The exact finite cuff model is checked
  separately above. [Graph Minors XVI](https://web.math.princeton.edu/~pds/papers/GM16/paper.pdf)
- **Hegde–Thomas, line 142.** Theorem 2.1 on p. 8 takes weakly
  four-connected `G,H`, a `G` minor in `H`, and a disk system of `G`
  without a locally planar extension into `H`. Its output is a minor
  isomorphic to one of enlargements 1–10. The operation definitions in
  §§1–2 and the relevant 1, 3 and 5 cases give the deletion check in
  §4 of this audit. [Non-Embeddable Extensions of Embedded Minors](https://thomas.math.gatech.edu/PAP/disks.pdf)
- **Brinkmann–McKay, line 144.** The separating-cycle criterion is on
  p. 2. The stated implication applies to a simple planar triangulation
  of minimum degree five after excluding separating 3- and 4-cycles.
  [Construction of planar triangulations with minimum degree 5](https://users.cecs.anu.edu.au/~bdm/papers/min5paper_sc.pdf)
- **Mader, lines 7 and 126.** Definition 1 on p. 243 specifies
  `n`-homomorphism-critical graphs in his contraction order. §3 Satz 6
  on p. 249 gives seven-connectivity for `n≥7` with exception `S(7)`,
  the complete `K₇` by the p. 243 notation. This exception is excluded.
  A minor-minimal host satisfies the contraction-critical hypothesis.
  The two printed pages were read from PDF pages 258 and 264.
  [Über trennende Eckenmengen in homomorphiekritischen Graphen](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0175/PPN235181684_0175.pdf#page=264)
- **Repository dependencies, lines 112, 118, 126, 130, 142, 146.** The
  [Klein-bottle proof](hc7_klein_bottle_tangle_elimination.md)
  and [its adjacent audit](hc7_klein_bottle_tangle_elimination_audit.md)
  supply the `N₂` exclusion, the original multigraph bridge, a mesh
  approximation precedent and the one-jump barrier. The permitted
  surface list follows from the toroidal `K₇` and its extension to
  every orientable positive genus and nonorientable genus at least
  three, together with the exclusion of `N₂` where applicable. The
  [minimum-host input](hc7_surface_precolouring_and_treewidth.md#1-hosts-and-scope-of-the-wall)
  and [logarithmic bound](hc7_unconditional_log_treewidth.md)
  have the stated scope. The [spherical frontier](../active/hc7_rung2_vortex_nest_working.md#6-exact-outstanding-obligation-and-verdict)
  states the additional obligation for a constant bound. The four
  cited audited results (including the spherical piece input in the
  Klein-bottle barrier) match the source hashes in their adjacent audits.
