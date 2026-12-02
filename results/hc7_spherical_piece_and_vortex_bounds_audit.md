# Independent reconstruction audit of the spherical piece and vortex bounds

**Verdict: GREEN.** Audit date 2 December 2026. This is a separate internal
audit of the pinned proof. All ten claims reconstruct. Proposition 4.1 now
covers the intact ring in the one-cap deletion case. Proposition 4.2 now
bounds the diameter of the merged faces on both surfaces.

## Revision and verdicts

Audited Git revision `dc0674b555a5b5023bccaf0d9140c67f38cb2a32`
on `feature/hc7-thmA-audit`. Line numbers refer to that revision.

The first reconstruction at `c6e6b1880b73e077e775a0533e09c89ea72325a9`
was YELLOW. I reviewed the full diff. It changes only lines 127 and 134
of the proof file and resolves both findings. The six pinned dependency
files are byte-identical to those in the first audit.

| Pinned file | SHA-256 |
|---|---|
| [Audited source](hc7_spherical_piece_and_vortex_bounds.md) | `a10f0d328a087130366346f4ac16ea6ca7c0a17bfb5424e8eb303a017ea3d326` |
| [Unconditional logarithmic treewidth](hc7_unconditional_log_treewidth.md) | `35018e9267fa47893a8629ba2db8f802b5f5019c7239a7dee4c3741387a88f86` |
| [Unconditional logarithmic treewidth audit](hc7_unconditional_log_treewidth_audit.md) | `9b33d1718ab92061df4346ef7a3eb9d60f692edf4fce11369286b9c1ed98e2d1` |
| [Surface arguments](hc7_surface_precolouring_and_treewidth.md) | `14e9c400ad0f1548a8810e840c9c06e2dd9c334c4b0568736ad7c364b39323b1` |
| [Surface audit](hc7_surface_precolouring_and_treewidth_audit.md) | `93d03606d811263e2272116f2972c7902802bb65b3c30915ad57f4ce4de2c353` |
| [Aligned near-clique theorem](hc7_degree7_aligned_near_k7_model.md) | `51bd2cf191f848a398a1a4aee711ef0c4d36c747468ce9613b9514cbc56cd060` |
| [Aligned near-clique audit](hc7_degree7_aligned_near_k7_model_audit.md) | `9bce4bfd2fc72321e76166705c699723bb0365de422b3ba68e4b09cddafbbae3` |

| Claim | Lines | Verdict | Decisive check |
|---|---:|---|---|
| Lemma 1.1 | 15–55 | **GREEN** | The empty wheel wedge fixes both corners at a payer. The two-star contraction works with a non-clean neighbour, and each payment has an available source. |
| Theorem 1 | 57–81 | **GREEN** | The first adhesion is complete in the original piece. Clause 12(d) applies to the actual embedded triangles, and both apex cases give the stated coefficient. |
| Corollary 1.2 | 83–85 | **GREEN** | The allowed surfaces and the coefficient seven on the two nonorientable surfaces follow from the pinned propositions. |
| Theorem 2(1) | 89–90, 95–99 | **GREEN** | Minimum host degree and the surface edge bound give the stated inequality. |
| Theorem 2(2) | 91–93, 101–103 | **GREEN** | Uncrossed triangle sides prevent every edge of the full drawing from joining opposite open sides. |
| Theorem 3(1) | 107–111 | **GREEN** | Figure 6 supplies the three crossings and a seven-bag model. Theorem 27 takes the required partial injection and the external paths restore the deleted edges. |
| Theorem 3(2) | 109, 113–117 | **GREEN** | Splitting the one affected projective-plane bag forces complementary triangular faces of a $K_6$ triangulation, with too few face-sides for its remaining faces. |
| Proposition 4.1 | 121–130 | **GREEN** | The intact ring connects to the surviving cap through the opposite ring. The other deletion cases and both obstructions reconstruct. |
| Proposition 4.2 | 132–134 | **GREEN** | The halved mesh bound controls each merged face. A chain of face closures containing a test curve fits in one coordinate disk on either surface. |
| Proposition 4.3 | 136–144 | **GREEN** | The grid model and the forced trace reconstruct. At $h=1$ the quotient colouring agrees with the trace via the quotient map. |

## 1. Surface adjacent-apex discharging

**Host inputs.** Vertex deletion gives $\chi(G)=7$. Mader's Satz 6 gives
seven-connectivity for a noncomplete seven-contraction-critical graph, so
$\delta(G)\ge7$. The bound $|V(G)|\ge13$ used in Theorem 2 also follows as
in the pinned surface proof, Theorem 2. Otherwise Gallai's Satz (E2.1) makes
the seven-critical graph a nontrivial join with factor chromatic numbers
summing to seven. Each factor has a clique minor of its chromatic order by
the established cases through six. All cross contacts are present. I
checked Mader's original Definition 1 and Satz 6 on pp. 243 and 249 and
Gallai's statement and the definition of decomposability on p. 373.
[Surface proof](hc7_surface_precolouring_and_treewidth.md) ·
[Surface audit](hc7_surface_precolouring_and_treewidth_audit.md) ·
[Mader, Satz 6](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0175/PPN235181684_0175.pdf#page=264) ·
[Gallai, Satz (E2.1)](https://real.mtak.hu/201455/1/cut_MATKUTINT_8_3_1963_pp373_-_395.pdf)

Two further inputs have precisely the required scope. Apply the common
neighbour bound of the pinned surface Proposition 4 to each triangle
$abw$ for $w\in D=N_G(a)\cap N_G(b)$. It gives
$|N_G(w)\cap D|\le3$ in the whole host, including any vertices of $T$.
The aligned near-clique proof excludes a leaf of
$\overline{G[N_G(v)]}$ when $d_G(v)=7$. Indeed, if $p$ is a leaf with
neighbour $q$ in that complement, $p$ sees the other five roots in $G$.
The aligned rooted $K_5$ on those five roots avoids $p,q,v$, so the
singletons $p,v$ finish the $K_7$ model.
[Surface Proposition 4](hc7_surface_precolouring_and_treewidth.md#4-what-deletion-transversals-and-rooted-models-force) ·
[Degree-seven complement exclusion](hc7_degree7_aligned_near_k7_model.md#the-nonisolated-complement-is-two-connected) ·
[Aligned audit](hc7_degree7_aligned_near_k7_model_audit.md)

**Lines 21–25, rotations and degree five.** For $v\in I$, every host
neighbour is in $N_P(v)\cup\{a,b\}$ because the graph deletes only edges
within $T$ and all other exterior contacts are forbidden. The initial
degree floors in $P$ are $5,6,7$ for double, single and null vertices.
An edge between two neighbours of $v$ survives in $P$ whenever one
endpoint is in $I$. The triangle hypothesis then places its two spokes
consecutively at $v$. At a clean vertex all neighbour-pair edges meet
that test, so $G[N_P(v)]$ is a spanning subgraph of the cycle of rotation
positions. Contracting $v$ with an independent set of $r$ neighbours and
restoring the leaves in the image colour gives a proper colouring of
$G-v$. The neighbours then use at most $1+d_G(v)-r$ colours. For
$r\ge d_G(v)-4$ this extends to $v$, so $\alpha(G[N_G(v)])\le d_G(v)-5$.
The rotation cycle gives an independent set of size $\lfloor d(v)/2\rfloor$.
This excludes clean singles of degree six and clean nulls of degrees
seven and eight.

A clean degree-five vertex $v$ is double and has host degree seven.
Deleting any edge from its possible neighbour cycle gives an independent
triple, so the graph on its five neighbours in $P$ is the full cycle $Q$.
Each wheel triangle has at least two corners in $I$. The asserted empty
side at $v$ must be the wedge between the consecutive wheel spokes. Its
opposite sector contains the other three spokes. The same empty side
makes the two triangle edges consecutive at each rim corner. These
local statements suffice, including for a noncellular drawing.

The vertices of $Q$ missed by one apex form a clique, since two
nonadjacent omitted vertices together with that apex would be an
independent triple in $N_G(v)$. A singleton omission would give a
leaf in the complement because $ab$ is an edge. Thus each apex omits
an edge or nothing. At least one omission is nonempty by the bound of
three on $v$'s double neighbours. Equal, intersecting and disjoint
omitted edges give $(3,0,2)$, $(2,2,1)$ and $(1,4,0)$ respectively.
One omitted edge and one empty omission give $(3,2,0)$ with the double
vertices consecutive along the complementary three-vertex path of $Q$.

**Line 27, two stars.** If $u\in I$ of degree five is adjacent to the
clean degree-five $v$, then $u$ also has host degree seven and sees both
apices. Its two neighbours $x,y$ on $Q$ are nonadjacent in $G$, since
the clean neighbourhood induces $Q$ in the host. An apex $q$ omitting an
edge misses some $z\in V(Q)\setminus\{u,x,y\}$. The omission avoids $u$,
and $\{x,y\}$ cannot itself be the omitted edge. The stars with centres
$u,v$ and leaves $x,y$ and $q,z$ are connected, disjoint and have
independent leaf pairs. Every edge between restored leaves of distinct
stars, or between a restored leaf and an untouched vertex, is represented
in the quotient. Its six-colouring therefore restores $G-\{u,v\}$
properly. The six neighbours of $u$ other than $v$ use at most five
colours because $x,y$ repeat. The six neighbours of $v$ other than $u$
use at most four because $x,y$ and $q,z$ are disjoint repeating pairs.
Colour $u$ first and $v$ second. This uses the cleanliness of $v$ only.
Even if $s(u)\ge2$, all four star edges and both independent leaf pairs
have already been checked.

**Lines 29–39, payments.** A recipient with $s(v)\ge2$ uses its own
boundary incidences at rate at most $1/2$. For a clean recipient the
four neighbourhood types each supply one unit under the stated rules.
If a double donor in $I$ occurs on a clean recipient's cycle, the
two-star argument gives it degree at least six. It has at least three
non-double neighbours in $P$ by the global bound on its double neighbours.
When it is a middle donor its three double neighbours are already the
recipient and the two ends of the recipient's double path. These ends
cannot be clean degree-five recipients by the two-star argument. If it
is only an end donor, any recipient also accounts for a distinct middle
vertex in the donor's double neighbourhood. That middle vertex is
ineligible as a recipient because it is adjacent to the clean degree-five
vertex. There can be at most two end payments. The donor therefore
forwards at most $1/4$ in total and at most $1/12$ per
non-double neighbour. A donor on $T$ is charged only on its edge to
the relevant clean recipient or its interior forwarding donor.

At an interior non-double payer $w$, the two wheel triangles along each
recipient spoke $wv$ put $v$'s two rim neighbours at the positions
immediately before and after $v$ in the rotation at $w$. Neither can be
another recipient, since each is adjacent to $v$ in $P$. Thus $k$
recipient positions are pairwise nonconsecutive and $k\le\lfloor d/2\rfloor$.
For a single payer, each recipient has a wheel edge from $w$ to the
other vertex missed by the same apex. Its position is non-double and
immediately adjacent to that recipient position. One position serves at
most two recipients. At $d=7,k=3$ this gives two distinct non-double
positions among the four positions left. Each is consecutive to a
recipient. The two positions can be separated from each other. Only
two of the four positions can therefore carry a forwarded payment.

For singles the general cost bound is $k/4+(d-k)/12$. At $d=6$ this
is at most $1\le s/2$. At $d=7$ the sharpened bound for $k=3$ is
$3/4+2/12=11/12$, and for $k\le2$ the general bound is at most
$2/4+5/12=11/12$. For $d\ge8$ the general bound is at most
$d/6\le11(d-6)/12$. For nulls the general bound is
$k/2+(d-k)/12$. At $d=7,8$ it is at most $11/6,7/3$ respectively,
covered by $11(d-6)/12+s/2$ since $s\ge2$. For $d\ge9$ it is at
most $7d/24\le11(d-6)/12$. A boundary edge is charged at most
$1/2$ and only by the role of its one interior end, which may be
a non-clean recipient, a clean recipient, a forwarding double donor
or a non-double payer. Edges with no charge contribute zero. This
gives $p\le 11Y/12+R/2$.

**Lines 41–54, counting and Euler's inequality.** For $L=I\setminus D$,
a vertex of degree at least seven uses one unit of its excess towards
$|L|$ and at most seven units per unit of excess towards its degree.
A degree-six vertex of $L$ has at least two boundary incidences. Thus
$|L|\le Y+R/2$ and $\sum_{L}d\le7Y+3R$. Each double in $I$ has at
least two neighbours in $L\cup T$. Count its edges to $L$ by
$\sum_L d$ and its edges to $T$ by $R$. This gives
$2|I\cap D|\le7Y+4R$ and hence $|W|\le t+9Y/2+5R/2$.

For a connected embedded component $C$, cap the boundary circles of a
closed regular neighbourhood of $C$. This yields a cellular embedding
with Euler genus $g_C\le g$. In fact, a complementary component with
$b$ boundary circles and capped Euler genus $g'$ contributes
$g'+2(b-1)$ to $g-g_C$, by additivity of Euler characteristic under
gluing along circles. For $|V(C)|\ge3$, a facial walk has length at least
three. A walk of length two would be a parallel pair or one edge
immediately reversed at both ends, which would force both ends to have
degree one. Loops are absent. Euler's formula with $3f\le2e$ gives
$e(C)\le 3|V(C)|-6+3g_C$, also for trees and components with bridges.
For $g=1$ the bound $e(C)\le3|V(C)|-3$ holds for components of
order one or two directly and sums to $e(P)\le3|W|-3$. For $g=2$ the
component bound $e(C)\le3|V(C)|$ holds also for those small components and
sums to $e(P)\le3|W|$. On the sphere, join disjoint plane drawings of the
components by bridges, each edge joining vertices of distinct
components. The resulting simple connected graph has order $|W|\ge3$,
so $e(P)\le3|W|-6$. Thus in all three cases
$2e(P)\le6|W|+6g-12$.

Every edge of $P$ incident with $T$ has its other end in $I$, so
$R=\sum_T d$. The minimum degree five on $I$ gives
$\sum_I d=6|I|+Y-p$, with no deficit other than the degree-five
vertices counted by $p$. Substitute into the Euler bound and cancel
$6|I|$ to obtain $Y+R-p\le6t+6g-12$. The payment bound gives
$Y/12+R/2\le6t+6g-12$. Since $54/12=9/2$ and $54/2\ge5/2$,
\[
 |W|\le t+54(Y/12+R/2)\le325t+324(g-2).
\]
At $g=0$ the constant term is $-648$.

## 2. The spherical piece and the uniform bound

**Lines 63–71, original pieces and adhesions.** Dvořák–Thomas §1.3
allows deletions of adhesion edges when forming a clique-sum. A binary
sum expression nevertheless gives a tree of original pieces. Any
clique in a partial sum lies on one side of its last sum because no
edge joins exclusive shores. All of that clique's edges were present
on the chosen side before the sum, so induction places the clique in
an original piece. Join the two chosen pieces at each binary sum.
Running intersection follows because the vertices shared by the two
side trees are precisely those identified at that sum. Cutting one
tree edge leaves two bag unions whose intersection is its adhesion.
No host edge joins their exclusive shores since every host edge is
supplied by an original piece. If the ends of a host edge lie in
$V(G_i)$ and the supplying piece is elsewhere, both ends lie in the
first adhesion along that path and are adjacent in $G_i$.

In §1.2 the vertex intersection of the embedded part with a vortex is
exactly the vortex boundary. Hence a piece edge within $W$ incident
with an off-$X$ vertex must be embedded. For $z\in U$, follow an edge
$zz_0$ with $z_0$ outside the piece to an original piece supplying it.
Its first adhesion $K$ contains $z$, and $z_0$ lies on the far
exclusive shore. Completeness of $K$ in $G_i$ makes every other member
adjacent to $z$. The only possible members outside $W$ are major apices,
of which there are at most two by Theorem 12(e) and $a(K_7,S_0)=3$.
If $K$ is proper in $V(G_i)$ its near exclusive shore is also
nonempty. Seven-connectivity then gives $|K|\ge7$ and
$|K\cap W|\ge5$. If $K=V(G_i)$, the cut argument is unnecessary and
nondegeneracy directly gives $|K\cap W|=|W|\ge5$.
[Dvořák–Thomas, §§1.2–1.3 and Theorem 12](https://arxiv.org/pdf/1401.1399)

Clause 12(d) concerns every triangle of the embedded part in the
specified almost-embedding. If $z,z'$ are distinct off-$X$ vertices of
$K\cap W$, their common edge and the two spokes to each third member
of $K\cap W$ belong to $F_i$. At least three distinct embedded triangles
through the same chosen copy of $zz'$ would each have to occupy a face
side of that edge. There are two such sides. In a simple representative
$H$ obtained by keeping an actual embedded edge for each pair, each
triangle still uses three fixed edge representatives of $F_i$. The
construction in Dvořák–Thomas Lemma 22 already suppresses parallel
edges in its embedded graph before applying (d). No step uses a
vortex-only edge, a virtual facial edge or an arbitrary drawing of an
abstract simple graph. Cuff interiors are disjoint from the embedded
drawing by §1.2. A cuff introduced in a face leaves the open face of
$F_i$ empty of $F_i$ and thus leaves its local empty wedges available.
In the whole-piece case the same argument gives
$|W\setminus X|\le1$ and $|X|\ge4$, hence $|W|\le2|X|$.
[Dvořák–Thomas, §1.2, Theorem 12(d) and Lemma 22](https://arxiv.org/pdf/1401.1399)

**Lines 71–81, bipartite count and the two branches.** In the proper
adhesion case, each $z\in U$ has at least four distinct neighbours of
$K\cap W$ in $X$. Count each edge of $B$ once at its $U$ end. The upper
bound holds for each component separately. Orders one and two have
at most zero and one edges. In a component of order at least three
a length-two face is impossible by the immediate reversal argument,
and bipartiteness excludes odd facial walks. Thus $4f\le2e$,
including for the three-vertex path, whose unique face has length four.
Euler's formula gives $e\le2n-4$. Summing yields
$4|U|\le e(B)\le2(|U|+|X|)$ and $|T|=|X|+|U|\le2|X|$.

Every edge of $P=G[W]-E(G[T])$ meets $W\setminus T$, so the same
embedded representatives give its spherical embedding. From
$I=W\setminus T$ the only host edges leaving $W$ go to major apices.
With at most one apex the five-list reduction of the pinned surface
Theorem 3 gives $|W|\le\beta |T|$. With two nonadjacent apices it gives
$|W|\le\beta(\beta+1)|T|$. In the latter reduction, lists for equal
apex colours have size at least five everywhere. If the small
subgraph for those lists omits a common neighbour, contracting the
length-two path through it identifies the apices, preserves the
small subgraph and the marked set $T$, and a quotient colouring
lifts with equal apex colours. Otherwise the small graph for the
different-colour pattern retains the entire equal-colour witness and
marks all common neighbours before relaxing their lists. In both
patterns the exterior and the colours on $T$ are retained. Above the
stated threshold a proper minor would therefore six-colour the host.
Postle–Thomas Theorem 3.17 applies to the arbitrary marked set $T$,
including the empty set, and to lists of size at least five.
[Surface Theorem 3](hc7_surface_precolouring_and_treewidth.md#3-a-surface-reduction-that-lifts-ordinary-colourings) ·
[Postle–Thomas, Theorem 3.17 and the type 345 definition](https://thomas.math.gatech.edu/PAP/hyperbolic.pdf)

With two adjacent apices the chosen embedded copy of every triangle of
$P$ is a triangle of $F_i$. In particular, each triangle has at least
two vertices of $I$ since $T$ is independent in $P$. Its open facial disk
supplies a common empty side in the inherited local rotations. Lemma 1.1 gives
$|W|\le325|T|-648\le650|X|-648<650|X|$. The bound with $C_0$
follows in both branches and nondegeneracy forces $X\ne\varnothing$.

**Lines 83–85, other surfaces.** By Theorem 12(a), the allowed surfaces
are precisely the possible surfaces from the pinned Proposition 4.1.
The seven-vertex torus triangulation gives all larger orientable genera
and nonorientable genera at least three after adding handles or crosscaps.
The sphere and projective plane fail the Euler edge bound for $K_7$.
On $N_2$ equality would give a cellular triangulation, excluded by
Franklin or Lawrencenko–Negami Corollary 2 applied to this six-connected
torus triangulation. The $K_6$ projective embedding, for example the
antipodal icosahedral quotient, gives $a(K_7,N_1)=a(K_7,N_2)=1$.
Thus there are zero major apices there. In the proper adhesion case
of pinned Proposition 4.2, every off-$X$ vertex of embedded degree
below seven has a host neighbour outside the piece. The first adhesion
then gives six embedded neighbours, all in $X$. One incidence at $X$
per such vertex covers its deficit, so
$7|W\setminus X|\le2e(H)\le6|W|$. The whole-piece case gives
$|W|\le|X|+1$ directly. Consequently $|W|\le7|X|$ on either
surface, and $7\le C_0$. A null surface has empty embedded part and
cannot occur here.
[Pinned Propositions 4.1–4.2](hc7_unconditional_log_treewidth.md) ·
[Lawrencenko–Negami, Corollary 2](https://www.academia.edu/19073894/Constructing_the_Graphs_That_Triangulate_Both_the_Torus_and_the_Klein_Bottle)

## 3. Bounded-crossing hosts

**Lines 95–99.** The graph after deleting the $b$ edges keeps all $n$
vertices. Its embedding gives $2(e(G)-b)\le6n+6g-12$, whether
or not the drawing is cellular. Since $2e(G)\ge7n$, subtracting
$6n$ gives $n\le2b+6g-12$.

**Lines 101–103.** With $W=V(G)\setminus Z$, every crossed edge
belongs to one of the at most $k$ crossing pairs. The set $T$ of
their endpoints has size at most $4k$, even if some pairs share
an edge or endpoints. Removing all edges with both ends in $T$
removes every crossed edge, giving the stated embedded $P$ on
$W$ with $|W|\ge11$. The only exterior vertices are the deleted
ones. For zero or one vertex or a nonadjacent pair, the reduction
checked in §2 gives $|W|\le\beta(\beta+1)(4k+g)$, and adding $|Z|$
gives the first bound in (2).

For adjacent $a,b$, let $\Delta$ be a triangle of $P$ and take
a disk it bounds by contractibility. Its open interior and the
open complement of the closed disk are the two sides. An edge
of the full $G-Z$ between vertices on opposite sides would have
to meet $\Delta$. An edge cannot go through a third vertex of
the drawing, and every edge of $\Delta$ is uncrossed in the
full drawing. This applies also to a crossed $T$–$T$ edge excluded
from $P$. Thus if both open sides contained vertices, deleting
the three corners and $a,b$ would disconnect $G$, contrary to
seven-connectivity. On the vertex-empty side an extra edge of
$P$ would have to join two corners, which simplicity excludes.
The side is therefore empty in each local rotation. This works
also when the vertex-empty side is the complement of the disk.
Lemma 1.1 gives $|W|\le325|T|+324(g-2)$, hence
$|V(G)|\le1300k+324(g-2)+2$.

## 4. Exterior-path thresholds

**Lines 107–111, crossing template and rooted model.** I inspected
the middle drawing in Figure 6, on printed p. 353. It has thirteen
vertices. The only crossings are between the two thick edges at each
of the upper, lower-left and lower-right crossings. Each of the six
thick edges is a separate two-vertex branch set, and the top vertex
$t$ is the seventh. Here is an explicit contact check. Call the
horizontal and vertical thick edges $A,B$ at the upper crossing,
$C,D$ at the lower-left crossing and $E,F$ at the lower-right
crossing. Subscripts $1,2$ denote left to right or top to bottom.
The six contacts from $t$ go to $a_1,b_1,c_1,d_2,e_2,f_1$.
The other contacts can be read as follows.

| First bag | Witness edges to later bags |
|---|---|
| $A$ | $a_1b_2,\ a_1c_1,\ a_1d_1,\ a_2e_1,\ a_2f_1$ |
| $B$ | $b_2c_2,\ b_2d_1,\ b_2e_1,\ b_1f_1$ |
| $C$ | $c_1d_1,\ c_2e_1,\ c_2f_2$ |
| $D$ | $d_2e_2,\ d_2f_2$ |
| $E$ | $e_1f_1$ |

This gives all 21 contacts. The three crossings lie in disjoint
disks whose boundaries cut the two local arcs in alternating points.
Replace any zero, one or two such disks by Möbius bands. Two parallel
transverse arcs in a Möbius band have alternating endpoints on its
one boundary circle. A boundary homeomorphism therefore restores the
two local connections without a crossing. The ambient surface becomes
$S_0$, $N_1$ or $N_2$ and $q=3,2,1$ crossings remain. At each remaining
crossing use two fresh subdivision vertices on one strand, one on
either side of the crossing, and delete the intervening segment.
The template $J$ embeds on the resulting surface. It has exactly
$2q$ distinct marks and reinserting the $q$ deleted edges gives a
subdivision of the graph in the figure.
[Bokal–Fijavž–Mohar, Figure 6 and Proposition 6.1](https://www.sfu.ca/~mohar/Reprints/2006/BM06_SiamJDM20_Bokal_CrossingNumber.pdf)

Dvořák–Thomas Theorem 27 fixes a single threshold for the chosen
surface and embeddable target $J$. The source's $\theta_0$ and $d_0$
can both be taken at least that threshold and at least three. The
theorem requires a $2$-cell drawing of the ambient core, a respectful
tangle of at least that order and a partial injective map from the
target to the core whose images are pairwise separated in the tangle
metric by at least the same threshold. It needs only embeddability of
the target. Assign the $2q$ marks to the $2q$ distinct endpoints of the
given paths according to the pairs of deleted segments. The rooted
model in $H$ has disjoint bags and no path interior meets any such
bag. Assign each path's interior to one of its endpoint bags and
use its last edge as a witness to the other bag. This retains
disjointness between paths and all the old witness edges. A path of
length one already gives the witness edge. The resulting model is
of the restored subdivision, and therefore gives a $K_7$ minor.
The optional $N_2$ target $K_7-e$ is embeddable there, as recorded in
Davies–Pfender §1.
[Dvořák–Thomas, §2.4 and Theorem 27](https://arxiv.org/pdf/1401.1399) ·
[Davies–Pfender, §1 and Theorem 1.2](https://arxiv.org/pdf/1911.02666)

**Lines 113–117, fewer paths.** Suppression of an internal
degree-two vertex preserves the existence of a $K_7$ model. If a
witness system uses that vertex, it cannot be a singleton bag because
six other bags would need to touch it. Within a nonsingleton bag,
its two incident edges can be bypassed by the suppressed edge
when both stay in the bag. When only one stays in the bag, deleting
the vertex leaves the bag connected and the suppressed edge carries
any outside contact that used it. Thus it suffices to consider added
edges. In the planar case, for each added edge omit one of the bags
it meets, if any. The surviving at least five bags and their witness
edges use only the planar graph. This would give $K_5$. On $N_2$ the
zero-edge obstruction is the exclusion of $K_7$ by embeddability
and minor closure, as checked in §2 above.

For $N_1$, fix disjoint branch-set spanning trees and one witness
edge between every pair for a putative model in $F+uv$. If $uv$
is absent from this system, contraction gives $K_7$ in $F$. If it
is a witness, omit it and contract the trees, giving $K_7-e$ in $F$.
Both have more than $3\cdot7-3=18$ edges. The remaining possibility
is that $uv$ lies in one tree. Remove it, split that tree in two,
keep just the chosen witnesses, and contract the eight resulting
trees in $F$. The six untouched bags give a $K_6$ and the two
new vertices $w_1,w_2$ have neighbourhoods that partition its
vertices, one witness per old pair. Keeping just the chosen
edges gives exactly $15+6=21$ edges and no $w_1w_2$ edge. If an
extra $w_1w_2$ edge were retained it would violate the bound
$3\cdot8-3=21$. For either $w_i$, degree at most two would leave
at least 19 edges on seven vertices after deleting it, again
impossible. Both degrees are therefore three.

This simple connected eight-vertex graph is nonplanar since
$21>3\cdot8-6$. Capping its regular neighbourhood in $N_1$ gives
Euler genus exactly one, so it gives a cellular embedding there.
Euler's formula gives 14 faces, and all their boundary walks are
triangles since $2e=42=3\cdot14$. At a degree-three vertex its
three distinct incident triangular faces form a disk fan whose
boundary is the triangle on its three neighbours. The two fans
have disjoint vertex sets since the neighbourhoods are disjoint
and the centres are nonadjacent. Delete their centres and the six
spokes. This leaves a cellular $K_6$ triangulation of $N_1$
with ten faces, including the two faces on the complementary
triples. The six within-triple edges have twelve face-sides.
The two named faces use six of them. Each of the eight other
triangular faces uses at least one of the remainder since a
triangle has two vertices in some triple. Each side belongs to
only one face incidence, so eight incidences are required and only
six remain. This proves the projective-plane
one-edge obstruction.

The universal obstructions also give sharpness under the tangle
metric hypothesis. Here is an independent way to arrange far
contacts if required. On a fixed surface put an $m$-by-$m$ plane grid
in a closed square in a chart and choose the required distinct
contact points away from it. Extend to a triangulation and refine
it, retaining the grid rows and columns as subdivided paths and
the contacts as vertices. Fix a cover by coordinate disks of
diameters smaller than the distance between the top and bottom
grid rows, between the two extreme columns and between any two
contacts. These distances can be kept fixed as $m$ grows. For
arbitrarily large $\theta$, take $m\ge3\theta$ and triangulate so
finely that the union of $2\theta+1$ consecutive overlapping
face closures has diameter smaller than a Lebesgue number of
the cover. Each coordinate disk misses one extreme row and one
extreme column, hence misses one whole union of a row and a column.

Orient each separation of order less than $\theta$ towards the
side containing a row–column cross disjoint from the separator.
A set of fewer than $m$ vertices misses some row and some column,
and these crosses pairwise meet, so the orientation is well
defined. Three small sides miss a cross avoiding the union of their
three separators, and each small side misses a vertex. This
defines a tangle. A normal curve of fewer than $\theta$ contacts
lies in a single chart disk by the same small-mesh argument as in
§5 below. The disk it bounds within that chart is the tangle's
inside, since the chart misses a whole row–column cross. The
tangle is therefore respectful. A radial restraint witnessed by
a walk of fewer than $2\theta$ edges also lies in one chart, since
each radial edge lies in a face closure. The insides of its cycles
lie in that chart by the same argument, so a restraint and all
its insides cannot contain two distinct contacts. The contacts
are at tangle distance $\theta$, and are nonadjacent by the mesh
bound. Adding the prescribed $q-1$ disjoint pairs as edges thus
gives sharp examples even with arbitrarily large tangle order
and distances. The fine mesh makes face-width arbitrarily large
on $N_1,N_2$. On the sphere there are no noncontractible curves.
[Dvořák–Thomas, §2.4, respectful tangles and the radial metric](https://arxiv.org/pdf/1401.1399)

## 5. Explicit barriers

**Lines 125–130, Proposition 4.1.** The displayed two-ring graph
has a spherical embedding with the cap faces $ua_ia_{i+1}$ and
$v b_i b_{i+1}$ and the annular faces $a_ia_{i+1}b_i$ and
$a_ib_{i-1}b_i$. These lists exhaust its triangles. Every vertex
has degree five, so the connectivity is at most five. For a
deletion set of size four, if both caps survive, each ring joins
its cap and one of the edges of either five-edge matching between
rings survives. If $v$ is the only cap deleted, every surviving
$a$ joins $u$. If all three other deletions are in the $a$-ring,
the entire $b$-cycle survives. Its $a$-neighbourhood is the full
$a$-ring, so it connects to $u$ through either surviving $a$-vertex.
Otherwise every surviving $b$-component is a proper ring path.
For a path of size $s=1,2,3$, disconnecting it from $u$ requires
deleting its two distinct $b$-boundary vertices and $s+1$ distinct
$a$-neighbours. For $s=4$ it takes one $b$-vertex and all five
$a$-vertices. Each count exceeds the available three deletions
off $v$. This exhausts the one-cap case.

If both caps are deleted and each ring loses one vertex, both rings remain
connected and a matching edge survives. If two deletions are in one
ring, every surviving vertex of that ring has a neighbour on the
intact ring. This closes the third deletion case. Checking all
four-vertex deletions suffices for smaller sets as well, since a
smaller separator with two surviving vertices on opposite sides
could be extended to four while preserving them. Thus
$\kappa(I_{12})=5$.

In the join, any surviving apex joins all remaining vertices.
If both apices are deleted with at most four vertices of $I_{12}$,
the remainder is connected. Deleting the apices and the five
neighbours of one icosahedral vertex disconnects the graph, so
$\kappa(G_{14})=7$. The count of edges is $30+24+1=55$.
Deleting the apices of a putative $K_7$ model loses at most two
bags, leaving a planar $K_5$ model, which is impossible.

For the cuffs, deleting $ua_0$ merges its two incident triangular
faces into the quadrilateral with boundary $u,a_1,a_0,a_4$.
Its interior has room for a disk meeting the drawing precisely at
$u,a_0,a_1$ and carrying their vortex with the edge $ua_0$.
Choose the other disks in the faces $v b_0 b_1$, $a_2 a_3 b_2$
and $a_4 b_3 b_4$. The disks may be taken strictly within their
assigned open faces except for the three vertex contacts. Their
contact triples are disjoint and exhaust the twelve vertices.
One or two crosscaps can be installed in a small disk in the
remaining part of the quadrilateral away from the first cuff.
Every surviving embedded triangle keeps its original triangular
face, and the apices have no neighbours off the four cuffs.
The two apices form a connected set with attachments at all
four cuffs. Each individual cuff has fewer than the four distinct
contacts required for a same-cuff cross. The bound $e\le3n$ on
$N_2$ excludes an embedding of the full graph.

For any choice and cyclic order of seven society vertices,
a separation $(A,B)$ of order at most three with the society
vertices in $A$ has $B\setminus A=\varnothing$, by connectivity.
The graph on $B$ has at most three vertices and can be drawn in
a disk with its overlap on the boundary. This is the hypothesis
of rural four-connectivity in Kawarabayashi–Norine–Thomas–Wollan
§3. If there were no cross, their Theorem 3.1 would give a disk
embedding, impossible since $55>3\cdot14-6$. Two vertex-disjoint
crosses have eight distinct ends, so exactly one cross can be
packed. Capping the boundary of a Möbius band gives $N_1$, where
$55>3\cdot14-3$ forbids even an unordered embedding of the graph.
[Kawarabayashi–Norine–Thomas–Wollan, §3 and Theorem 3.1](https://arxiv.org/pdf/1203.2192)

**Lines 132–134, Proposition 4.2.** In the barycentric subdivision
of a simplicial triangulation the vertices of any triangle are a
three-element chain of faces of the preceding triangulation, hence
the triangle is facial. The face mesh tends to zero in the fixed
compact metric, by uniform continuity of the triangulation map.
Choose adjacent triangular faces with four distinct vertices, or
two such pairs in disjoint disks on $N_1$, and delete the common
edge of each pair. The resulting core is cellular and all the
surviving triangles keep their faces.

Line 134 now takes the diameter of each closed triangle strictly
below $\varepsilon/[2(r+1)]$. The closure of a merged face is
the union of two closed triangles meeting along the deleted edge.
By the triangle inequality through a common point, its diameter
is at most the sum of the two diameters, strictly less than
$\varepsilon/(r+1)$. The same estimate holds for unchanged faces
and for each of the two disjoint merges on $N_1$.

Cut a test curve at its at most $r$ intersections with the graph.
The resulting arcs lie in at most $r+1$ successively intersecting
face closures, since consecutive arcs share a cut point. Zero
intersections require only one face. The diameter of the union is
at most the sum of the face diameters, strictly less than
$\varepsilon$. A coordinate disk contains the union by the
Lebesgue-number property, so the curve is contractible. This
gives face-width greater than $r$ on either surface.

The annular grid has cycles of length at least four, with spokes
at $r$ aligned positions using only matching edges between successive
cycles. It has no triangles. For $r=1$ it is one cycle and the one
radial column has no inter-ring edge.
Place it inside the merged face and draw the joining bridge from
a corner to its outer ring. The bridge creates no cycle, and the
modification is wholly in the nontriangular face apart from its
corner. Thus all triangular faces of the embedded part persist.
Four distinct alternating contacts on the inner ring allow two
new diagonal edges, a cross whose paths have empty interiors.
The grid alone fits in a disk. After putting a Möbius band in
its inner face, the two new edges are the parallel transverse
arcs described in §4, so this block is projective-planar. Both
the projective-plane and the Klein-bottle core exclude $K_7$
minors by minor closure. The joining edge is a bridge, so any
$K_7$ model would lie on one side in the minor sense. If usable
bags occupy both exclusive shores without a spanning bag, the
bridge provides at most one cross-shore adjacency. If one bag
contains the bridge and meets both shores, the other six bags
must be on the same shore, and the spanning bag can be trimmed
to that shore with all its required contacts. Applying this
argument to each joining bridge proves the two-collar version
on $N_1$ as well.

**Lines 140–144, Proposition 4.3.** Each ring vertex that is
interior to the full disk has two ring neighbours, at least
one inward neighbour and seven outward neighbours. The latter
are its two shared children and five private children. The
centre has nine neighbours. The only triangles are those of
the initial wheel or of one consecutive annulus. One inner
edge has just its shared child as a common outward neighbour.
An adjacent pair on the outer cycle of an annulus can meet an
inner vertex only as two consecutive children in its fan.
These are exactly the listed faces. Each annulus multiplies
the ring length by six, giving $9\cdot6^{j-1}$ vertices on $R_j$.

Choose $r+1$ vertices of $R_{j_0}$ in cyclic order. Following a
private child from each at every subsequent ring preserves both
disjointness and cyclic order. In each of the $r+1$ rings from
$j_0$ to $j_0+r$, assign to each chosen vertex except the last
the ring interval starting there and ending just before the
next chosen vertex. Assign the last chosen vertex its singleton.
These are disjoint connected bags. Consecutive bags on a ring
touch, and consecutive rings are linked column by column by the
chosen parent–child edges. Ignore the unused wrap-around arc.
This is an $(r+1)$-by-$(r+1)$ grid model. For $r\ge1$ its treewidth
is at least $r+1$, so the same lower bound holds for $D_h$ as
soon as $h\ge j_0+r$.
[Bodlaender, Lemma 88](https://cgi.di.uoa.gr/~sgk/teaching/GT/Bodlaender98-bt.pdf#page=37)

For the colouring extension, each shared child can avoid both
parent colours. Each private block has five available colours
distinct from its parent. At most one of them is excluded at
the first position and at most one at the last. Choosing the
first and then the last leaves at least four and three choices
respectively, even if the same colour is forbidden at both ends.
Both shared children already avoid the parent colour. The other
three colours fill the middle without repetition, giving a
proper colouring of the next ring and of all inter-ring edges.
Downward induction from a fixed $R_h$ therefore forces each
vertex of $R_1$ to recover its original colour, since its
five private children use all five alternatives.

For (1), choose a proper colouring of the nine-cycle with all
six colours, for example $1,2,3,4,5,6,1,2,3$ in order. The
trace extends in the centre deletion and forbids every colour
at the centre when it is restored. For (2), an independent
$J$ has at most four vertices. Assign them colour 6 and assign
five distinct vertices outside $J$ the five distinct other
colours. The partial colouring is proper, and the unassigned
vertices can be coloured sequentially since each has at most
two coloured ring neighbours. The ring uses all six colours.
Propagate and force the trace as before. After contraction the
only new vertex has colour 6. Its surviving neighbours are
former neighbours of the centre outside $J$, of colours 1–5,
or former neighbours of a vertex of $J$, which already avoided
6 in the propagated colouring. All other adjacencies keep
their colours. When $h=1$ the boundary itself meets the star.
The claimed extension is agreement at each boundary vertex
with the colour of its image under the quotient map, including
all vertices of $J$ mapped to the colour-6 vertex. This is
well defined even if several boundary vertices are identified.
For $h\ge2$ the quotient fixes the entire outer ring.

## Verification boundary

The verdicts concern the exact source and dependency hashes above.
The geometric and colouring checks are written reconstructions using
the cited external inputs. The repository index check and report
generation passed with a temporary Git index containing this audit.
The real index omits this untracked report, so its link from the pinned
source is flagged there. I inspected the regenerated target context.
