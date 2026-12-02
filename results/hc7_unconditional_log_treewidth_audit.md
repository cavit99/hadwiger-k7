# Independent reconstruction audit of the adjacent-apex disk and treewidth arguments

**Verdict: GREEN.** Audit date 2 December 2026. This is a separate internal
audit. All claims in the pinned revision reconstruct. Proposition 4.2
now proves the coefficient $7$ for the original clique-sum pieces. The
padding conclusion and the verification statement now match the scope
of the construction and the finite checks.

## Revision and verdicts

Audited Git revision `147c4292f5517f3fe5123e3a0494c92f8e98e9b7`
on `feature/hc7-rung1-audit`. Line numbers refer to that revision.

The first reconstruction at `7c38f23b3427934122dcb534e91aff5326647219`
was YELLOW. I reviewed the complete diff. It changes only the proof file,
at the status line, the closing sentence of the padding paragraph,
Proposition 4.2 and the verification statement. The checker and all four
pinned dependencies are byte-identical to those in the first audit.

| Pinned file | SHA-256 |
|---|---|
| [Audited source](hc7_unconditional_log_treewidth.md) | `35018e9267fa47893a8629ba2db8f802b5f5019c7239a7dee4c3741387a88f86` |
| [Discharging checker](hc7_rung1_discharging_check.py) | `e2476542a51a1804881f0c352a4b66beaba093902929ad08d2feb049c51aec17` |
| [Surface arguments](hc7_surface_precolouring_and_treewidth.md) | `14e9c400ad0f1548a8810e840c9c06e2dd9c334c4b0568736ad7c364b39323b1` |
| [Surface audit](hc7_surface_precolouring_and_treewidth_audit.md) | `93d03606d811263e2272116f2972c7902802bb65b3c30915ad57f4ce4de2c353` |
| [Aligned near-clique theorem](hc7_degree7_aligned_near_k7_model.md) | `51bd2cf191f848a398a1a4aee711ef0c4d36c747468ce9613b9514cbc56cd060` |
| [Aligned near-clique audit](hc7_degree7_aligned_near_k7_model_audit.md) | `9bce4bfd2fc72321e76166705c699723bb0365de422b3ba68e4b09cddafbbae3` |

| Claim | Lines | Verdict | Decisive check |
|---|---:|---|---|
| Status and audit reference | 3 | **GREEN** | The relative link resolves to this separate internal audit. |
| Theorem 1 | 11–86 | **GREEN** | Only host edges incident with the interior enter the rotation and contraction arguments. All payments have a disjoint source and fit the stated budgets. |
| Corollary 1.1 | 89–92 | **GREEN** | The enlarged absolute constant and inherited drawing meet every hypothesis of Theorem 1. |
| Proposition 2.1 | 96–98 | **GREEN** | Every single deletion retaining the boundary cycle breaks the obstruction to the fixed trace. |
| Icosahedral padding and scope | 100 | **GREEN** | The cap extends each required deletion witness. The fixed boundary size and unbounded obstruction order establish the qualified conclusion. |
| Rooted contraction and compression | 102–105 | **GREEN** | Parity controls the only length-sensitive root assignments. Ordered-root minor well-quasi-ordering applies within each exact trace class. |
| Disk-Kempe barrier | 107 | **GREEN** | The exterior vertex joins the two disk components and prevents a switch of just one with the exterior fixed. |
| Theorem 3 | 111–132 | **GREEN** | Suppression preserves leanness. The linkage aligns both adhesions without identifying vertices within either retained shore, including when the adhesion is empty. |
| Proposition 4.1 | 138–146 | **GREEN** | The allowed surfaces and major-apex counts follow from the embeddability tests and Theorem 12(a) and (e). |
| Proposition 4.2 | 148–171 | **GREEN** | Theorem 12(d) controls off-boundary vertices of the adhesion. Boundary degree incidences cover all possible interior deficits. |
| Checker script and verification boundary | script 11–151, source 173–175 | **GREEN** | The finite enumeration and rational tests pass. The source gives the forwarding capacity and boundary accounting as part of the written proof. |

## 1. The adjacent-apex disk bound

**Host inputs.** A six-colouring of a vertex deletion and a fresh colour give
$\chi(G)=7$. The complete graph on seven vertices is excluded. Mader's
§3, Satz 6, p. 249 gives seven-connectivity for this contraction-critical
host. The exact terminology and exception were checked against the original
in the pinned surface audit. The publisher preview did not expose the
original text for this audit. The contraction-critical formulation is also
stated in Lafferty–Liu–Rolek–Yu, Theorem 1.1. Proposition 4 of the pinned
surface proof bounds the common neighbours of *each* host triangle by three.
For $w\in D=N_G(a)\cap N_G(b)$, apply this to $abw$ to obtain
$|N_G(w)\cap D|\le3$, including vertices on $C$. The other input is the
aligned theorem's degree-one exclusion. A leaf $p$ of the complement of a
degree-seven neighbourhood, with neighbour $q$, is adjacent in the host to
the five other roots. Their rooted $K_5$ model avoids $p,q$ and the
degree-seven centre. The singleton centre and $\{p\}$ complete a $K_7$
model. [Mader, original article](https://link.springer.com/article/10.1007/BF02052726)
· [Contraction-critical formulation, Theorem 1.1](https://arxiv.org/html/2509.07144v1#Thmtheorem1)

**Lines 19–25, triangles and rotations.** Every edge of $P$ with an
interior end is an actual edge of $G$, and all host edges from the interior
are represented in $P$ except those to $a,b$. Fix $v\in I$ and an edge
$xy\in E(G)$ between two disk neighbours with at least one of $x,y$ in
$I$. The Jordan triangle $vxy$ consists of three host edges. Its bounded
open region lies in the open disk. In particular, if $v,x\in I$ and
$y\in V(C)$, the region can meet $C$ in its closure only at $y$.
The same reasoning when all three corners are interior excludes any
enclosed spoke ending on $C$. A point of $C$ away from the triangle has
a neighbourhood reaching outside the disk and lies on the unbounded side
of the triangle.

If an interior vertex lies strictly inside the triangle, any host edge from
it to a vertex outside the triangle is either drawn in $P$, where it would
have to meet the triangle, or goes to $a,b$. In $G-\{v,x,y,a,b\}$ there
can be no edge leaving the vertices strictly inside. There are at least two
surviving boundary vertices on the other side. Artificial edges of $C$ are
irrelevant to this host cut, and omitted host chords with both ends on $C$
have no endpoint in the bounded open region. Seven-connectivity gives a
contradiction. If $x,y$ are nonconsecutive at $v$, the corner sector inside
the triangle contains the start of a spoke. That spoke can only end strictly
inside, since its other end differs from the two side endpoints and edges
cannot cross. This proves the rotation assertion. It also shows that the
bounded side of each such triangle is a face, since there is no interior
vertex and simplicity precludes any additional edge between its three corners.

For an independent $r$-set of neighbours, contract the star at $v$,
six-colour the proper minor and restore the $r$ leaves in the image colour.
This colours $G-v$, because the leaves are independent and all their edges
to vertices outside the star survive in the quotient. At most
$1+d_G(v)-r$ colours occur at the neighbours of $v$. Thus $r\ge
d_G(v)-4$ is impossible and $\alpha(G[N_G(v)])\le d_G(v)-5$.
For a clean vertex there is at most one boundary neighbour, so *all* edges
of $G[N_P(v)]$ are covered by the rotation argument. This graph has
independence number at least $\lfloor d(v)/2\rfloor$. At a single of
disk degree six this is $3>2=d_G(v)-5$. At a null of disk degree seven
or eight it is $3>2$ or $4>3$, respectively. The initial floors
$5,6,7$ follow from minimum host degree seven and the number of apex
neighbours. The improved clean floors are seven and nine for singles
and nulls.

**Lines 25–34, the four rows.** A clean double of disk degree five has host
degree seven. A missing edge of the cyclic rim makes the rim a bipartite
spanning subgraph of a five-vertex path, with an independent triple. Hence
the rim is an induced $C_5$ in $G$, and all five wheel triangles are
facial in $P$. The omissions of either apex form a clique in this cycle
by the independent-triple bound. Exactly one omission gives degree one
in the neighbourhood complement, since $ab$ is an edge. Thus each
apex omits an edge or omits nothing. Two empty omission sets give five
double neighbours of $v$, contrary to Proposition 4. The remaining
possibilities up to cycle symmetry and apex exchange are equal edges,
overlapping distinct edges, disjoint edges, and an edge paired with the
empty set. Their double, single and null counts are $(3,0,2),(2,2,1),
(1,4,0),(3,2,0)$. Conversely, each local type meets the stated filters.
A rim vertex has complement degree at least two from the other rim vertices,
and an independent triple would require either three rim vertices, two
nonadjacent omissions of one apex, or both adjacent apices. The Row 1
designated triangle and the Row 2 four-clique agree with the definitions
of exact $H_2,H_3$. For Row 3 the labelled $H_4$ pentagon is
$0,2,5,6,4$, with apices $1,3$ omitting $46,25$ on the rim,
respectively. Adding $13$ gives the stated topology. No other
degree-seven classification is needed. [Exact $H_2,H_3$ definitions](hc7_h2_h3_degree_and_path_bounds.md)
· [Labelled $H_4$ strip](../barriers/hc7_degree7_three_kempe_models.md)

**Lines 36–38, simultaneous star contractions.** Let $u$ be any interior
degree-five neighbour of a clean interior degree-five $v$. Both are double
and have host degree seven. For the neighbours $x,y$ of $u$ on $v$'s
induced rim, $ux,uy$ are actual edges and $xy$ is a host nonedge. This
uses the rim at $v$ only. Even when $u$ has several boundary neighbours,
at most one of $x,y$ can be on $C$. Some apex $t$ omits a rim edge.
That edge avoids $u$, and its two adjacent ends cannot both be $x,y$.
Choose an omitted end $z$ outside $\{u,x,y\}$. Then $vz,vt$ are actual
edges, and $tz$ is a host nonedge, including if $z$ lies on $C$.
Neither apex is a rim vertex. Thus $\{u,x,y\}$ and $\{v,t,z\}$ are
disjoint connected sets. In a six-colouring of their contraction, restore
$x,y$ and $t,z$ in their respective image colours. The only pairs in
$G-\{u,v\}$ with coincident images are the two host nonedges. Every other
host edge of that graph has adjacent images, so the lift is proper there.
The six neighbours of $u$ other than $v$ contain $x,y$, giving at most
five colours. After colouring $u$, the six neighbours of $v$ other than
$u$ contain both pairs and use at most four colours. Adding the colour of
$u$ still leaves a colour for $v$. The contradiction excludes the pair
regardless of $s(u)$.

**Lines 40–74, discharging.** The boundary cycle connects $P$, since any
component of $G[I]$ without an edge to $C$ would be a component of
$G-\{a,b\}$, which is connected. Every degree in $P$ is at least two.
A face walk of length one requires a loop, and one of length two requires
parallel edges or immediate reversal at both ends of a single bridge.
Neither is possible. Euler's formula and the outer face of length $c$
give $2|E(P)|\le6|W|-2c-6$. The actual degree sum is
$2|E(P)|=2c+R+6|I|+X-p$, so $X+R\le2c-6+p$, as in (1).

A nonclean degree-five vertex gets one unit from its own boundary
incidences. A clean one gets respectively $2(1/2)$,
$2(1/4)+1/2$, $4(1/4)$, or $2(1/4)+1/4+2(1/8)$ in the four rows.
In Row 4 the double vertices form a path. For an interior double donor
$w$ of one of those payments, the adjacent-pair exclusion gives
$d(w)\ge6$. Its host double neighbourhood, with boundary doubles counted,
contains at most three vertices, so at least three disk neighbours can
share the forwarded charge. If $w$ is a middle donor, its three double
neighbours are the recipient and the two ends of the path. Both ends are
adjacent to the recipient. An interior end therefore cannot also be a
clean degree-five recipient, and a boundary end is ineligible by
definition. The middle payment $1/4$ exhausts the load of $w$.
If $w$ has only end payments, one recipient and its middle donor are
distinct double neighbours of $w$ and adjacent to each other. The latter
is ineligible as a recipient for the same reason, even if on $C$.
At most two of the three double neighbours can therefore demand $1/8$
each. These alternatives give load at most $1/4$ total and at most
$1/12$ per non-double disk neighbour.

For a single or null $w\in I$, let $k$ be the number of its clean
degree-five neighbours. The two triangular faces at any such neighbour
$v$ on either side of $vw$ make the positions flanking $v$ at $w$
neighbours of $v$ in $G$. Thus none can be another degree-five interior
recipient. In particular $k\le\lfloor d(w)/2\rfloor$. When $w$ is
single it is on the rim edge omitted by its missing apex, for each
recipient $v$. The other end $u$ of that edge is outside $D$.
The facial triangle $vwu$ forces $u$ into a position consecutive to
$v$ at $w$. This uses the clean rotation at $v$ and the fact that
the triangle is a face. It holds if $s(w)\ge2$ and if $u$ lies on
$C$. Indeed $v,w$ are interior, so all triangle edges are genuine and
the corner of the face at $w$ is empty. Every such $u$ occupies a
nonrecipient position ineligible for forwarding. One position is
consecutive to at most two of the $k$ recipients. With $d(w)=7$ and
$k=3$, at least two of the other four positions are thus unavailable
for forwarding.

| Interior payer | Upper bound for direct and forwarded payments | Available budget |
|---|---:|---:|
| Single, $d=6$ | $3/4+3/12=1$ | $s/2\ge1$ |
| Single, $d=7,\ k=3$ | $3/4+2/12=11/12$ | $11/12$ |
| Single, $d=7,\ k\le2$ | $2/4+5/12=11/12$ | $11/12$ |
| Single, $d\ge8$ | $(d+2k)/12\le d/6$ | $11(d-6)/12$, since $9d\ge66$ |
| Null, $d=7$ | $3/2+4/12=11/6$ | $11/12+s/2\ge23/12$ |
| Null, $d=8$ | $4/2+4/12=7/3$ | $22/12+s/2\ge34/12$ |
| Null, $d\ge9$ | $(d+5k)/12\le7d/24$ | $11(d-6)/12$, since $15d\ge132$ |

The use of $s/2$ in the low degrees follows from the improved clean
floors. The bounds using $d-k$ increase with $k$, as needed in the
$k\le2$ case. For a boundary incidence, its unique interior endpoint
determines the source of its payment.

1. A nonclean degree-five recipient charges at most $1/s\le1/2$ to
   that incidence. It cannot be an interior double relay.
2. A clean degree-five recipient has exactly one boundary incidence if it
   has any. A null or single boundary neighbour supplies $1/2$ or $1/4$.
   A boundary double on the Row 4 path pays $1/4$ as middle or $1/8$
   as end. These roles are exclusive for this edge. No relay is used for
   a boundary donor.
3. An interior double of degree at least six can relay to a non-double on
   $C$, at most $1/12$, and has no degree-five receipt or single/null
   allowance on the incidence.
4. An interior single or null can spend at most $1/2$ of the incidence
   allowance when nonclean. Payments relayed to that interior vertex come
   through interior edges, and its direct payments go to interior recipients.

In particular the same boundary vertex may serve several other recipients
on separate incidences. The intermediate double donor's payment is charged
only to its final payers. Summing gives $p\le11X/12+R/2$. Substitution
in (1) gives $X/12+R/2\le2c-6$, as in (2).

**Lines 76–86, order.** With $A=I\setminus D$, its degree-six vertices
each use at least two boundary incidences, and each remaining vertex
contributes at least one to $X$. Thus $|A|\le X+R/2$. The degree sum
over $A$ is at most $3R+7X$, since $d\le7(d-6)$ for $d\ge7$.
Each interior double has at least two neighbours outside $D$ in $P$.
The edges counted at interior double vertices that run to $A$ count at
most $\sum_{A}d$ and those running to $C$ count at most $R$.
Consequently $2|I\cap D|\le7X+4R$. These inequalities give
$$
 |W|\le c+\tfrac92X+\tfrac52R
       \le c+54(X/12+R/2)
       \le 109c-324 .
$$
The inequalities also cover $c=3$, for which $X=R=0$ and both
interior classes are empty.

## 2. Compatibility of Corollary 1.1

Postle–Thomas Theorem 3.17 allows any marked set $T$ with the stipulated
type-345 lists. The application in the surface Theorem 3 uses lists of
size at least five after marking and temporarily enlarging the lists on
common neighbours. Its conclusion persists upon enlarging $\beta$.
The one-apex and nonadjacent-apex thresholds remain at most
$B(g+|T|)$ for $B=\beta(\beta+1)$. The adjacent-apex estimate retains
its stated form. Corollary 3.2 uses the same enlarged $B$ for its
large-disk test and the geometric shrinkage rate $1-1/B$ of nested
disks. A larger fixed $B$ changes only the absolute constant in the
depth and treewidth estimates. [Postle–Thomas, Theorem 3.17](https://thomas.math.gatech.edu/PAP/hyperbolic.pdf)
· [Dvořák–Thomas, Lemmas 9–10 and §1.4](https://arxiv.org/pdf/1401.1399)

The disk of Corollary 3.2 is bounded by a simple cycle of the original
embedded part, possibly using edges absent from the host. Interior
vertices avoid $X_i$ and its embedded neighbours, so an adhesion meeting
such a vertex and contributing an exterior neighbour cannot meet $X_i$.
This is precisely where the vortex-edge issue of the earlier proof of
Proposition 4.2 is avoided.
A host edge from the interior either inherits the drawing or has one of
the two actual adjacent major apices as its exterior endpoint. Removing
all host boundary-to-boundary edges keeps these inherited edges. Adding
the drawn cycle creates the simple graph $P$ and does not put any
removed host chord into its interior. These are exactly the hypotheses of
Theorem 1. At $\beta\ge11$, the alternative $|W|>B|C|\ge132|C|$ is
incompatible with $109|C|-324$. No minimum-degree
condition beyond the one for a minimum host remains.

## 3. The strip, padding and rooted compression

**Lines 96–98.** Draw the two fans on opposite sides of the path. The two
hub colours force the interior path alphabet to be $\{1,2\}$, and the
endpoint assignment has the wrong parity. Removal of an interior
vertex or of a path edge leaves path pieces each with at most one
prescribed endpoint. Removal of a spoke at $x_i$ frees its hub's colour
at $x_i$, and each portion on either side of $x_i$ can alternate
from its prescribed endpoint. These single deletions cover every proper
subgraph retaining the outer cycle. For a contact curve in the
normal-curve sense, bow each outer edge's arc towards the strip in a
thin collar, keeping exactly the four contacts and all nonboundary
edges on the disk side. The four cycle edges then lie on the other side,
and their precoloured endpoints already satisfy them. This gives the
contact version of the deletion-critical example. Postle–Thomas
Theorems 2.15 and 3.17 require the relevant list hypotheses, and
Dvořák–Postle Theorems 1–2 have finite local hyperbolicity hypotheses.
The strip is a direct example under the stated mixed lists.
[Postle–Thomas, Theorems 2.15 and 3.17](https://thomas.math.gatech.edu/PAP/hyperbolic.pdf)
· [Dvořák–Postle, Definition 1 and Theorems 1–2](https://arxiv.org/pdf/2010.01634)

**Line 100.** In the side-four lattice the original vertices have a single
neighbour along each original incident edge, hence degree five, and no pair
of old vertices remains adjacent. New vertices in the interior of an
original face have degree six. A noncorner vertex on an original edge
has two neighbours along the edge and two additional neighbours from
each adjoining face, so again degree six. The three positive barycentric
triples specified in the draft are pairwise adjacent by unit transfers
and form an elementary triangle strictly inside one original face.
Removing its open face leaves all three edges and hence preserves all
degrees. One can choose $h_3x_ix_{i+1}$ for $i=1,\ldots,m-1$ as
the distinct attachment faces. The identified corners only gain disk
neighbours, each interior path vertex acquires at least one new disk
neighbour, and the new double vertices have no double neighbour,
including at the three glued corners. Thus the disk meets the numerical
floors $5,6,7$ and its double graph is a path plus isolated vertices.
The bad trace persists on the strip.

After deleting an interior $x_i$, colour the two surviving path pieces
using $1,2$ and keep the hub colours $3,4$. All surviving corners of a
cap have colours in $[4]$. Their edges survive both puncturing and
gluing, except those incident with the deleted vertex, so any two
survivors are adjacent and differently coloured. A four-colouring of the
unpunctured sphere assigns distinct colours to its corner triangle.
A permutation of $[4]$ matches all surviving corners. The new singles
can all use this palette, as can the doubles. Colours 5 and 6 occur
only at the apices in this witness. An arbitrary proper corner trace
using colours outside $[4]$ is outside this permutation argument.
In particular no proper trace can give the same colour in $\{5,6\}$
to two surviving corners, because their edge remains. The deletion
witness restricts to every subgraph omitting $x_i$, proving the
unbounded certificate lower bound. A cap's three corners and the two
apices separate its internal vertices from the rest, giving a cut of
order at most five in the augmentation. The revised conclusion follows
from the fixed boundary size of four and the unbounded lower bound
$m-1$ for subgraphs witnessing the failed trace under the basic degree
floors $5,6,7$ and the mixed lists. [Robertson–Sanders–Seymour–Thomas,
four-colour theorem](https://www.lix.polytechnique.fr/~werner/PI-4C/robertson.pdf)

**Lines 102–105.** The six roots are six distinct vertices. The two hub
colours need not differ in an arbitrary root assignment. After normalising
the apex colours to $5,6$, the allowable alphabet on the interior path
is $[4]$ minus the hub colours. For an assignment proper on the root
edges, if that alphabet has at least three members, any prescribed path
endpoints extend when there is at least one interior vertex. Colour along
the path and avoid the last endpoint's colour at the last interior vertex.
For an alphabet of size two, a path endpoint outside it imposes no colour
restriction there. Thus length matters only when both endpoints are in
the two-letter alphabet. In that case alternation gives exactly a parity
condition. Contracting two edges with interior ends preserves the root
adjacencies, the lists on the remaining interior path and this parity.
Contracting one reverses the condition, changing the full trace as
witnessed by the bad assignment of Proposition 2.1.

Graph Minors IV defines a root march as an ordered list of distinct
vertices. Its proof of (1.5) uses simulation by taking a subgraph retaining
the root march and contracting to the ordered rooted target. Its (5.3)
gives a comparable pair in every infinite sequence at bounded treewidth
for this simulation. Fixing the number of roots and the exact six-colour
trace gives a subclass of that well-quasi-ordering. Choose a minor
minimal member of the subclass below a given patch, minimising order and
then the number of edges. The minimal rooted types are an antichain up to
isomorphism, hence finite. There are at most $2^{6^r}$ exact traces, so
the maximum order of all these minimal types is finite. The rooted minor
model keeps each root in a separate branch set and any extra vertices in
that branch set lie inside the patch. Glue it to the exterior, retaining
all exterior edges, including any genuine edges between roots kept by
the exterior. The glued graph is a host minor, so its $K_7$ models
lift by composing the models. A colouring restricts to a root assignment
in the unchanged patch trace, and the corresponding original patch
colouring glues to the fixed exterior. Strict order decrease makes this
a proper-minor reduction. The bound is for fixed root count and width.
[Robertson–Seymour, Graph Minors IV, (5.3) and proof of (1.5)](https://web.math.princeton.edu/~pds/papers/GM4/paper.pdf)

**Line 107.** Inside the cycle the two $1$–$2$ components containing
leaves are the respective leaf–boundary edges. In the host both are
joined through the exterior vertex of colour 1. Switching the component
at $c_0$ in the disk makes $c_0$ colour 1, so it conflicts with that
fixed exterior vertex. The stated colouring and the obstruction to this
lift are both valid.

## 4. The explicit bounded-treewidth order bound

**Lines 116–120.** Bellenbaum–Diestel Theorem 3 gives a finite decomposition
of minimum width satisfying (T4′) for the specified equal-sized subsets
of two bags, including two subsets of one bag. When adjacent bags
$B_x\subseteq B_y$ are contracted to $B_y$, the tree-decomposition
axioms persist. For an old neighbour $t\ne y$ of $x$, running
intersection gives $B_t\cap B_y=B_t\cap B_x$. These are all the
reattached edges. For two surviving bags, if their old path used $xy$
as its only known witness of adhesion less than $k$, that path also used
an edge $tx$ on the smaller-bag side. Its adhesion is contained in
$B_x$, which is the adhesion of $xy$. The new edge $ty$ keeps the
smaller witness. This works with equal bags and with the surviving
larger bag as a path endpoint. A deleted leaf was on no such path.
Iteration preserves leanness and leaves incomparable incident bags.
I used the original Bellenbaum–Diestel Theorem 3 for (T4′). Thomas's
original finite theorem is historical context for the linked formulation.
[Bellenbaum–Diestel, Lemma 1, (T4′) and Theorem 3](https://www.math.uni-hamburg.de/home/diestel/papers/LeanTDs.pdf)
· [Thomas, finite case](https://thomas.math.gatech.edu/PAP/finitemenger.pdf)

For a child edge the two unions of bags meet exactly in the end bag
intersection, and no host edge crosses the two exclusive shores.
The extension sets are subsets of the proper six-colourings on the
*whole parent bag*, so can be compared even if the two adhesions differ.
There are at most $M=2^{6^{W+1}}$. Duplicate sets permit deletion of one
exclusive child shore. It is nonempty because its child bag has a vertex
outside its parent. In the proper minor's six-colouring, the intact
sibling witnesses the same parent-bag colouring in its extension set.
The deleted shore can then be coloured compatibly.

**Lines 122–128.** Along an interval with all adhesions at least $k$,
apply (T4′) to the outermost two order-$k$ adhesions, using the parent
of the first edge and the child of the last. The first adhesion is
contained in the root-side union of each intermediate edge, and the
last is contained in its child-side union. Every linkage path therefore
meets every selected adhesion, even if an endpoint is already in it.
Each order-$k$ adhesion is saturated by a different vertex on each
of the $k$ disjoint paths. Zero-length paths are allowed. Equal
ordered extension sets on edges $e<f$ follow from the bound
$2^{6^k}\le M$.

For a path oriented from the first adhesion, its unique vertex on
$S_e$ must precede its unique vertex on $S_f$ unless they coincide.
A distinct vertex of $S_f$ on that path lies in $R_e\setminus L_e$,
because $L_e\cap R_f=S_e\cap S_f$ by running intersection. It cannot
be reached before the path crosses $S_e$. After the unique crossing of
$S_e$ a path segment headed to $S_f$ cannot re-enter $L_e$.
Before its unique crossing of $S_f$ it cannot enter $R_f$, by the
corresponding separation with the last endpoint on the child side.
The case of a shared endpoint gives a zero-length segment and fixes
that same vertex on both sides. Thus contracting the selected segments
identifies at most one vertex of each of $L_e,R_f$ in each disjoint
branch set. Both retained graphs are injectively represented and their
edges survive. The other edges and vertices can be discarded. A
positive-length segment gives strict order decrease. If all lengths
are zero, saturation gives $S_e=S_f$. The child bag of $e$ has a
vertex outside its parent, and hence outside $L_e$. This bag is on
the root side of $f$, so if that vertex also belonged to $R_f$ it
would belong to $S_f=S_e$, a contradiction. It is deleted. The same
proof works at $k=0$ with empty adhesions and no linkage segments.

The minor's six-colouring yields the same ordered tuple on both
adhesions. The far extension set is the near one, so the tuple
extends over $G[R_e]$ and glues to $G[L_e]$. Hence an interval
of minimum adhesion $k$ contains at most $M$ edges of exact
order $k$. Between them and at the ends lie at most $M+1$
intervals of minimum adhesion at least $k+1$. This gives
$L(k)\le M+(M+1)L(k+1)$. From $L(W+2)=0$, descending induction
gives $L(k)+1\le(M+1)^{W+2-k}$. Counting bags level by level yields
the displayed $H$ and $N(W)$. Graph Minors XX (1.1) independently
implies finiteness for the minor antichain of $K_7$-minor-free minimum
hosts. Neither argument lifts a colouring from one fixed small minor to
arbitrary larger hosts. [Robertson–Seymour, Graph Minors XX, (1.1)](https://web.math.princeton.edu/~pds/papers/GM20/GM20.pdf)

## 5. The surface propositions

**Lines 138–146, Proposition 4.1.** The two oriented face families on
$\mathbb Z/7\mathbb Z$ have opposite incidences along every edge
of steps $1,2,3$. The link at $0$ is the cycle
$1,3,2,6,4,5,1$, and translations give the other links. This is a
connected orientable closed triangulation of Euler characteristic
$7-21+14=0$, hence a torus. Ringel–Youngs, p. 439, record Heawood's
torus map with seven pairwise adjacent countries. Handles or crosscaps can be
added in a disk disjoint from the graph, and $S_1\mathbin{\#}N_1=N_3$.
Euler's bound excludes embeddings of $K_7$ on $S_0$ and $N_1$.
On $N_2$ an embedding would have to be cellular. To see this, cap a
regular neighbourhood of the embedded connected graph. For each
component of its complement with $b$ boundary circles and capped
Euler genus $g'$, the difference between the ambient and capped
neighbourhood Euler genera includes $2(b-1)+g'$. Each term is
nonnegative and vanishes only for a disk. Euler genus below two
is impossible for $K_7$, so every term would vanish. The edge count
then forces every face to be triangular. Lawrencenko–Negami Corollary 2
excludes a six-connected triangulation common to the torus and Klein
bottle, and $K_7$ is six-connected. Franklin's publisher page did
not supply readable full text. The independent primary corollary suffices.
[Ringel–Youngs, p. 439](https://www.pnas.org/doi/pdf/10.1073/pnas.60.2.438)
· [Franklin, publication record](https://onlinelibrary.wiley.com/doi/abs/10.1002/sapm1934131363)
· [Lawrencenko–Negami, Corollary 2](https://www.academia.edu/19073894/Constructing_the_Graphs_That_Triangulate_Both_the_Torus_and_the_Klein_Bottle)

In Dvořák–Thomas Theorem 12, (a) excludes surfaces on which the forbidden
graph embeds, (b) bounds the number of apices, (c) specifies the
almost-embedding, (d) makes every embedded triangle facial and (e)
bounds the major apices by $a(K_7,\Sigma)-1$. A major apex in the
piece has a neighbour in the embedded part outside the vortex boundary
set. The parameter counts deletions from $K_7$. It is three on the
sphere since $K_5$ is nonplanar and $K_4$ planar. It is one on $N_1$
and $N_2$ since the antipodal quotient of the icosahedral drawing
embeds $K_6$ on $N_1$, and the drawing persists after adding a
crosscap. In the quotient each vertex's five neighbours belong to
distinct antipodal pairs, giving the complete graph on the six pairs.
Thus the major-apex bounds are two and zero as stated. Null-surface
pieces have empty embedded part. [Dvořák–Thomas, §1.2 and Theorem 12(a)–(e)](https://arxiv.org/pdf/1401.1399)

**Lines 148–154, the original clique-sum tree.** A binary sequence of
clique-sums admits a tree of the original pieces. At each binary sum,
the joining clique on either side lies in some original piece of that
side and is complete there before deletions. Induct on the binary sum
expression. A clique cannot meet both exclusive shores of an earlier
sum. All its edges on the chosen shore were present there before that
sum, including those inside the adhesion, so induction applies. Joining
the two chosen pieces preserves the connected subtree of occurrences of
each identified vertex. Every host edge comes from an original piece.
Deleting a tree edge therefore gives two bag unions that intersect
exactly in its adhesion, with no host edge joining their exclusive
shores. This holds even if the union of several adhesions covers a
piece, since the cut is taken at a single tree edge.

If both ends of a host edge lie in $G_i$ and another piece supplies the
edge, the occurrence subtrees of both ends contain the tree path to
that piece. The first adhesion is complete in $G_i$, so the edge
belongs to $G_i$. For $z\in V(F)\setminus X$, every piece edge incident
with $z$ is embedded. The almost-embedding puts $z$ outside all
vortices, and Proposition 4.1 excludes major apices. This proves the
claimed lower bound on $d_H(z)$ by its actual host neighbours in the
piece, even if the sums deleted some edges. [Dvořák–Thomas, §§1.2–1.3
and Theorem 12](https://arxiv.org/pdf/1401.1399)

**Line 156, the facial-triangle argument.** If a piece clique $K$ lies
in $V(F)$ and contains two off-$X$ vertices $z,z'$, then $zz'$ and
both edges from each other member of $K$ to these two vertices lie in
$F$. The resulting $|K|-2$ triangles are distinct. Under Theorem 12(d)
each bounds a 2-cell face, and distinct triangles through $zz'$ use
different sides of that edge. There are only two sides, on either
surface. Thus $|K|\ge5$ permits at most one vertex off $X$. The proof
uses only edges incident with $z,z'$. All other clique edges may be
supplied by vortices. [Dvořák–Thomas, Theorem 12(d)](https://arxiv.org/pdf/1401.1399)

**Lines 158–163, the two adhesion cases.** If $d_H(z)<7$, minimum
host degree seven supplies a host neighbour outside $V(G_i)$. Follow
the tree path to an original piece supplying this edge and let $K$
be its first adhesion. The edge's exterior end lies on the far
exclusive shore by running intersection. The vertex $z$ lies in $K$,
so all other members of $K$ are its neighbours in $G_i$ and hence
in $F$. If $V(G_i)=K$, then $V(G_i)=V(F)$ and its order is at least
five by nondegeneracy. The facial-triangle argument leaves just $z$
off $X$, giving $|X|\ge4$ and the desired inequality directly. This
resolves the entire piece whenever this case occurs for any deficient
vertex.

Otherwise $V(G_i)\setminus K$ supplies a vertex on the near exclusive
shore. Now $K$ really separates the host, so $|K|\ge7$. Its other
members are all in $X$, with at least six actual edges from $z$ in
$H$. Since $d_H(z)<7$, the deficit is exactly one. Choose one of these
edges for each deficient vertex. The chosen edges are distinct because
they have different off-$X$ endpoints. Their $X$-endpoints contribute
distinct degree incidences even when several coincide at the same
vertex. Every other off-$X$ vertex already has degree at least seven.
Thus the full degree sum is at least $7|V(F)\setminus X|$, including
when there are no deficient vertices.

**Lines 165–171, Euler bound.** For each connected component of $H$,
cap the boundary of a closed regular neighbourhood to get a cellular
drawing on a closed surface of Euler genus at most that of the given
surface, by the genus calculation above. The components of order one
or two satisfy the bound directly. In a larger component, a facial
walk of length two would require parallel edges or a single edge
traversed twice with immediate reversal at both ends. The latter
requires both ends to have degree one and makes a two-vertex
component. Simplicity also rules out length one. Hence $3F_{\rm faces}
\le2|E|$ and Euler characteristic at least zero gives $|E|\le3|V|$.
The component inequalities sum, regardless of connectivity or whether
the original drawing was cellular. This proves
$$
 7|V(F)\setminus X|\le2|E(H)|\le6|V(F)|.
$$
Subtracting $6|V(F)\setminus X|$ gives $|V(F)\setminus X|\le6|X|$,
so $|V(F)|\le7|X|$. For $X=\varnothing$ this forces $F$ to be empty.
The original summands and all host edge deletions have been retained
throughout the argument.

The first audit identified two risks in the superseded proof. A
redundant $K_2$ summand can encode deletion of a diagonal from a plane
pentagon. Also, a star embedded with its six leaves on one vortex
boundary can be completed to a piece clique by putting the six-leaf
clique entirely in that vortex. The revised proof uses the original
pieces in both adhesion cases and counts only clique edges that have
an endpoint off the boundary. Both issues are resolved.

## 6. Checker and verification boundary

I reran the pinned script with its assertions enabled at the new revision.

~~~sh
UV_CACHE_DIR=/tmp/hadwiger-k7-uv-cache uv run python3 results/hc7_rung1_discharging_check.py
~~~

~~~text
PASS: 4 clean degree-5 rims, exact rational discharging (d<=200 + asymptotic), |W|<=109|C|-324
~~~

The rim loop considers all $2^5$ spanning subgraphs of a specified
cycle and all $4^5$ apex markings. It represents exactly the apex edge,
the marked apex-to-rim edges and the chosen rim edges. The independence
test is correct because the existence of an independent set of size
$r$ implies one of every smaller size. The complement degree is
$6-d$ on seven vertices, and counting double marks applies the local
consequence of Proposition 4 at $v$. Rotation, reversal and apex
exchange cover the relevant symmetries. A separate enumeration by
pairs of apex omission masks and direct tests of all independent
triples gave 35 labelled survivors, distributed as $5,10,10,10$
among Rows 1–4. All have a full rim. The assertions also check the
four exact rational recipient sums. These are bounded local
enumerations.

The degree loop checks the rational allowances for degrees through
200, every enumerated $s$, and $0\le k\le\lfloor d/2\rfloor$.
It uses a valid sharper bound $\lceil k/2\rceil$ on the number of
other unavailable positions at a single vertex, conditional on the
facial argument above. The high-degree assertions test the constants
in the two monotone affine inequalities. Their application for all
higher degrees follows from the displayed slopes in the written
proof. The last assertions check the four scalar comparisons in
the order bound.

Lines 173–175 now describe the finite classification, the four receipt
sums, the conditional payer bounds and the final scalar comparisons.
The script inserts the Row 4 payments $1/4,1/8$ and uses $1/12$ as
the forwarding rate. Theorem 1 establishes the relay capacity,
boundary-incidence accounting and the graph-theoretic inequalities
leading to (1) and (2). The revised passage attributes each step to its
actual proof and matches the checker as run.
