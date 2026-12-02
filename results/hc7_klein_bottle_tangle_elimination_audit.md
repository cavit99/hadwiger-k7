# Independent reconstruction audit of the Klein-bottle tangle elimination

**Verdict — GREEN.** Audit date 2 December 2026. This is a separate
internal audit of the pinned proof. All claims reconstruct. Theorem 2
transfers the high-representativity minor through a simple subdivision
of the cell skeleton. Proposition 4 constructs a loop-free quotient
including the empty-forest case. Proposition 5.3 states the disjointness,
convergence and mesh-preservation hypotheses used by its proof.

## Revision and verdicts

Audited Git revision `5a48e1cd6fc26d75aa39f51b09f0c95f1fde72b0` on
`feature/hc7-n2-audit`. Line numbers refer to the pinned proof.

The first reconstruction at `a79c15a008296d77baa2ae2f5af254ad361d5882`
was YELLOW. I reviewed the complete revision diff. It changes only
lines 76, 78, 91, 114 and 116 of the proof, and resolves the three
findings. All six pinned dependency files are byte-identical to
those in the first audit.

| Pinned file | SHA-256 |
|---|---|
| [Audited source](hc7_klein_bottle_tangle_elimination.md) | `4c029084eb8b6426c23790abfca7a4d7a2ceb673c28048f4b2ea339b8c8a290f` |
| [Surface precolouring and treewidth](hc7_surface_precolouring_and_treewidth.md) | `14e9c400ad0f1548a8810e840c9c06e2dd9c334c4b0568736ad7c364b39323b1` |
| [Surface precolouring and treewidth audit](hc7_surface_precolouring_and_treewidth_audit.md) | `93d03606d811263e2272116f2972c7902802bb65b3c30915ad57f4ce4de2c353` |
| [Unconditional logarithmic treewidth](hc7_unconditional_log_treewidth.md) | `35018e9267fa47893a8629ba2db8f802b5f5019c7239a7dee4c3741387a88f86` |
| [Unconditional logarithmic treewidth audit](hc7_unconditional_log_treewidth_audit.md) | `9b33d1718ab92061df4346ef7a3eb9d60f692edf4fce11369286b9c1ed98e2d1` |
| [Spherical piece and vortex bounds](hc7_spherical_piece_and_vortex_bounds.md) | `a10f0d328a087130366346f4ac16ea6ca7c0a17bfb5424e8eb303a017ea3d326` |
| [Spherical piece and vortex bounds audit](hc7_spherical_piece_and_vortex_bounds_audit.md) | `d5a65d7528c2607c7230bb458d116d3bf6a924ab7061c6f0ccead4e3e53500fd` |

| Claim | Lines | Verdict | Decisive check |
|---|---:|---|---|
| §2, flat mesh, disk system and Koman templates | 18–28 | **GREEN** | The quotient is simplicial and the minimal-cut argument works. Both templates and the trimming reconstruct on the unchanged mesh used in §3. |
| Lemma 3, excluded types | 32–43 | **GREEN** | The original definitions of all seven excluded types fail on a facial triangular disk system. |
| Lemma 3, Type 1 | 45–51 | **GREEN** | Distinct limits allow marked bags. At a common limit the separating lattice coordinate gives disjoint paths with alternating ends. |
| Lemma 3, Type 3 | 53 | **GREEN** | A non-conforming split supplies four alternating neighbours and the rays omit the replaced vertex. |
| Lemma 3, Type 5 | 55–65 | **GREEN** | Both prescribed face cuts force the six needed contacts, for all nine pairs of block sizes. |
| Theorem 1 | 12, 69–73 | **GREEN** | Theorem 2.1 applies. The bridge drawings fit simultaneously in the corresponding faces, and the degree condition violates Euler's bound. |
| Theorem 2 | 14, 76–78 | **GREEN** | The simple subdivision preserves representativity, and the mesh minor lifts through the linked cells into the host. |
| Proposition 4 | 83–97 | **GREEN** | The empty-forest bound covers $h=0,1$. The retained edges give a loop-free quotient and preserve every constraint used in the colouring lift. |
| Proposition 5.1 | 104–108 | **GREEN** | Contracting the added edge would give a cellular triangulation with two link cycles at one vertex. |
| Proposition 5.2 | 110–112 | **GREEN** | The deletion bound is uniform in the original triangulation. Compactness gives uniform resistance to bounded deletions in the Klein mesh. |
| Proposition 5.3 | 114–116 | **GREEN** | The stated alternating paths, uniform convergence and unchanged mesh give disjoint template bags and valid restoring paths. |

## 1. The flat mesh and the reserved paths

The glide reflection conjugates the horizontal translation to its
inverse. Hence every group element has the stated normal form, and direct
evaluation distinguishes the integer pairs. If $b\ne0$, the vertical
displacement alone is at least $\sqrt3$. If $b=0$, a nonidentity element
translates by a nonzero integer, with length one attained. The action is
properly discontinuous since only finitely many pairs $(a,b)$ can move
one compact set to meet another. The rectangle
$[-1/2,1/2]\times[0,\sqrt3]$ has its vertical sides joined by translation
and its horizontal sides joined by reflection, giving the Klein bottle.
Horizontal translation is by $j e_j$. The reflection sends $e_j$ to
$-e_j$ and $f_j$ to $f_j-e_j$, and the glide's translation part is
$j(2f_j-e_j)$. It follows that both generators preserve the lattice
and its unit-edge tessellation.

For $j\ge4$, the closed star of a lattice vertex lies within radius
$1/j$ of that vertex and injects into the quotient, since its diameter
is at most $2/j<1$. This rules out loops and parallel edges by looking
at lifts from a common vertex. It also gives the six distinct neighbours
and the six-cycle link with its cyclic order. A three-edge closed walk
around a triangle lifts to a walk whose endpoints would be deck
translates at distance at most $3/j<1$. The lift closes, and a
unit-edge triangle in the triangular lattice is elementary. The two
distinct faces at an edge give (D1), the link supplies the cyclic
consecutive-edge condition (D2), and two different facial triangles
sharing two vertices share exactly their edge, as required in (D3).
[Hegde–Thomas, §1, (D1)–(D3)](https://thomas.math.gatech.edu/PAP/disks.pdf)

The minimal-cut proof also works in the generality stated at line 22.
If $S$ is an inclusion-minimal cut, restoring any $s\in S$ connects
every component of the deletion, so each component has a neighbour
in the link of $s$. Any path in that link avoiding $S\setminus\{s\}$
lies in one component of the deletion. Thus at least two link
vertices must be removed, and they cannot be consecutive. For a cut
of order at most three this means that all three vertices of $S$ are
pairwise adjacent, with the other two nonconsecutive in the link at
each of them. Their triangle is therefore nonfacial, contrary to the
hypothesis. The mesh is connected as a quotient of the lattice and
has at least seven vertices already in one closed star.

**Koman's drawing.** Table 13 on printed p. 37 gives $c_2(K_7)=1$,
where the section is explicitly about the Klein bottle. In the upper
left of Figure 5 on p. 38, identify antipodal points separately on
both polygonal boundary components of the annulus. The outside boundary
gives $12,23,34,14$, and the inside gives $56,57,67$. The other edges
are $13,24$, the ten edges $15,16,17,25,26,27,35,36,37,45$, and
$46,47$. These are the 21 pairs of labels. The uncircled intersection
at the bottom is the crossing of $17$ and $46$, which have four
distinct ends. Deleting one strand gives the marked $K_7-e$. Removing
a small crossing disc gives four distinct degree-one terminals in
alternating order, with the two original strands restored by
joining the two opposite pairs. The identifications on the annulus
give a Klein bottle, so an initial homeomorphism puts the templates
on $M$. [Koman, §2.2, Table 13 and Figure 5](https://dml.cz/bitstream/handle/10338.dmlcz/142231/ActaCarolinae_010-1969-1_3.pdf)

Distinct marked points can be moved to distinct destinations along
arcs avoiding the other marks, using disc-supported moves along the
arcs. If a destination is occupied, first move the mark there to
an unused point. A closed coordinate disc can be shrunk, moved along
a chain of coordinate charts and expanded at its destination.
A cyclic-order-preserving boundary adjustment extends across a
collar. The terminal labels can be read in the orientation supplied
by transport, since reversing their order leaves the relation of
being opposite unchanged. These operations require only local
orientations. They can also be carried out for several disjoint
discs and points, shrinking the moving discs and avoiding all
already placed sites.

For mesh approximation, take small disjoint closed vertex discs and
compact edge arcs with ends in the interiors of the corresponding
discs. Trim the embedded edges short of their original ends so that
the trimmed arcs are pairwise disjoint. An arc avoids every
unrelated disc. All these separations have positive distance.
For connected compact $B$, the closed mesh triangles meeting $B$
have connected union of their one-skeleta. Indeed, triangles from
different components cannot even meet at a vertex. Their closed
unions would induce a partition of $B$ into nonempty disjoint
closed subsets. A vertex selected this way is within the maximum
face diameter of $B$, which is at most $1/j$ on the flat mesh.
An arc that meets a vertex disc gives a common mesh triangle and
therefore a shared vertex in the two approximations. A vertex of
the mesh lying in a chosen disc belongs to its approximation.
Trim the path for each edge at its last visit to the first bag
before its first visit to the other. Add its interior to the
first bag and keep the last edge as a witness. The compact
separations preserve disjoint bags and all earlier witnesses.

For the reserved paths of lines 28 and 45–65, fix the disc of radius
$2r$ and extend the cut-open template's terminal edges down to
radius $r$. Each terminal disc can be small enough to miss the other
three incoming segments. Trim the template edge arc to enter its
terminal disc from larger radius and stop strictly inside the
disc at a point still of radius greater than $r$. Thus every selected
template arc has positive separation from the incoming segments,
including the one approaching its own terminal. The other bags
and all template arcs have positive separation from a fixed smaller
central disc. The split vertices of Types 3 and 5 replace original
vertices tending to the centre. Their entire original stars are in
the central disc for large $j$, so the selected mesh bags and witness
paths use only unchanged vertices and edges. The translated or
truncated lattice legs of §3 approach their intended segments
uniformly outside the shrinking central neighbourhood. It follows
that the reserved paths avoid every old bag except their own two
terminal bags, and avoid the old edge paths. Each of their endpoints
lies in the appropriate bag for large $j$. Trim between the last
visit to the first terminal bag before the first visit to the other.
The two trimmed paths are still vertex-disjoint. Assigning their
interiors as above restores a subdivision as a minor. In another
application involving splits or deletions, the same argument needs
the template support to survive in the enlarged graph.

## 2. All ten enlargements

I compared the definitions in §1, items 1–7 and (S1)–(S2), and §2,
items 8–10. For a split the old neighbours are partitioned into
blocks of size at least two, and the two new vertices are adjacent.
Conformity requires exactly two split disks at the cut and requires
them to meet only at the old vertex. For a disk system the paper
gives the equivalent contiguous-interval test and the corresponding
four-neighbour alternation test for non-conformity.

| Type | Primary definition in operational form and consequence on the mesh |
|---|---|
| 1 | Add an edge between non-confluent vertices. Since every mesh edge is facial and each disk is a triangle, this is a jump between nonadjacent vertices. |
| 2 | For four vertices in cyclic order on one disk, add the diagonally paired edges. A mesh disk has three vertices. |
| 3 | Make one non-conforming split. Four neighbours alternate between its blocks. |
| 4 | Start with a nonadjacent pair on one disk, split the second vertex conformingly so the first vertex is non-confluent with its designated copy, and join that pair. The initial pair is impossible. |
| 5 | Start with adjacent $u,v$ and their two disks. Split $u$ conformingly along the first disk and $v$ conformingly along the second, with $u_1v_1$ the surviving old adjacency. Add $u_2v_2$. Both splits use the induced disk system at their respective step. |
| 6 | On one disk take $u,v,w$ with $u$ adjacent to neither $v$ nor $w$. Split $u$ conformingly along the disk and add the cross from its two copies to $v,w$ in the specified order. The initial nonadjacencies are impossible. |
| 7 | Begin with nonadjacent vertices on one disk, split both conformingly along it and add the cross on their four cyclic copies. The initial pair is impossible. |
| 8 | Add a new vertex adjacent to an independent nonseparating triple that is pairwise confluent and lies on no common disk. Pairwise confluence already implies adjacency. |
| 9 | Subdivide $xy$ and join its subdivision vertex to $u$. The triple must be nonseparating, with $u$ confluent with both ends but not with the edge and adjacent to neither end. Confluence with either end already gives an adjacency. |
| 10 | On the six-vertex prism subdivide two triangle edges with no common peripheral cycle and join the subdivision vertices. The mesh has degree six and at least seven vertices. |

[Hegde–Thomas, §§1–2](https://thomas.math.gatech.edu/PAP/disks.pdf)

**Type 1.** If the limits of the jump ends differ, put the marked
vertices of $K_7-e$ at those limits and use fixed vertex discs.
The jump supplies the missing edge between the two bags. If both
ends tend to $x$, lift them to a common chart. The cones spanned by
consecutive lattice directions cover the plane and each consecutive
pair is an integral basis. Consequently
$v-u=(ae+bf)/j=((a+b)e-bf')/j$ with $a,b\ge0$ integral and $f'=e-f$.
A zero sum gives equality and a sum of one gives a lattice edge,
so $a+b\ge2$. The two rays of the jump path have first coordinates
at most zero and at least $a+b$ in the scaled basis $(e,f')$ at $u$.
The auxiliary line through $u+e/j$ has first coordinate one.
The inequalities $0<1<2\le a+b$ give disjointness before projection.
The directions $+e,+f',-e,-f'$ are in that cyclic order with a suitable
choice of orientation, clockwise if $f$ has angle $60^\circ$ to $e$
counterclockwise. Each path joins opposite positions. Truncate at the
first vertex at distance at least $r$ from $x$. The excess radius is
at most $1/j$, and the ray origins tend to $x$, so the endpoint
and segment convergence used above follow. All vertices and
lattice-edge segments lie in the lifted chart for large $j$, and
radius less than $1/10$ precludes any deck identification there.

**Type 3.** The cyclic blocks of a conforming split have two
transitions. A non-conforming split has at least four transitions
and hence four alternating neighbours. In the lift those directions
are four distinct rays, whose only possible common point is the
omitted original centre. Attach them in opposite pairs through the
two distinct new vertices. The new split edge is unnecessary.
The same truncation and reserved-path argument apply.

**Type 5.** The first cut separates $v$ from $p$ in the rotation at
$u$. Since $v$ goes with $u_1$, every allowable $u_1$ block contains
$q$ and every $u_2$ block contains $a$. The face later used for the
second cut is consequently the triangle $u_1vq$. At $v$, the first
split simply replaces the neighbour $u$ by $u_1$ in the old rotation.
The second cut separates $u_1$ from $q$, with $u_1$ going to $v_1$.
Here is the full block calculation, suppressing the common coordinate
factor $1/j$. Each row on the left can be followed by every row on
the right.

| Size of first block | $u_1$ block | $u_2$ block | $v_1$ block | $v_2$ block |
|---:|---|---|---|---|
| 2 | $q,v$ | $p,a,-e,-f$ | $p,u_1$ | $q,b,2e,e+f$ |
| 3 | $-f,q,v$ | $p,a,-e$ | $e+f,p,u_1$ | $q,b,2e$ |
| 4 | $-e,-f,q,v$ | $p,a$ | $2e,e+f,p,u_1$ | $q,b$ |

At either step the two cuts lie between disjoint pairs of neighbours.
At the first step both cut faces are triangles. At the second step
the designated triangle is $u_1vq$ and the other cut face is a
triangle using neither $u_1$ nor $q$. The two faces at each split
therefore meet only at the split vertex, as (S2) requires.
Thus in each of the nine combinations, $pv_1,u_1q,u_2a,v_2b$ are
retained contacts. The edges $u_1v_1$ and $u_2v_2$ are respectively
the old adjacency and the jump, giving $p-v_1-u_1-q$ and
$a-u_2-v_2-b$. The four old endpoints and the four new vertices
are all distinct. Reflection across the lifted $uv$ exchanges the
two face choices and reverses the cyclic order, with the same
alternation. This use of reflection is local to the lattice.

In scaled $(e,f)$ coordinates, rays from $p,a,q,b$ respectively have
sets $(0,1+k),(-1-k,1+k),(1+k,-1-k),(2+k,-1)$ for $k\ge0$.
The first two are separated by their first coordinate. Each of
the first two is separated from both remaining rays by the sign
of the second coordinate. The last two have coordinate sum zero
and positive, respectively. None has second coordinate zero, so
they miss $u,v$. Their directions are $60^\circ,120^\circ,300^\circ,0^\circ$
in the same order. Around the enclosing circle the order is
$b,p,a,q$, so $p,q$ and $a,b$ are opposite **in cyclic order**.
The argument needs alternation and allows the two directions of
an individual pair to make an angle other than $180^\circ$.
The local truncation and unchanged mesh argument complete the
model. Compactness and the finite choices of lattice direction
give a subsequence in every hypothetical unbounded sequence of
failures. The contradictions along those subsequences prove a
uniform $j_0$.

## 3. Theorem 1 and Theorem 2

**Theorem 1.** In Hegde–Thomas §1 a weakly four-connected graph is
three-connected, has at least five vertices, and has a side with at
most four edges in every separation of order at most three. In a
four-connected simple graph one exclusive shore of such a separation
is empty, and the corresponding side has at most three vertices.
The mesh and the stipulated host therefore meet the respective
hypotheses of Theorem 2.1, with the facial disk system on the mesh.
The theorem applies when that system has no locally planar extension.
In that case the enlargement conclusion gives the minor by Lemma 3.

If an extension exists, each conforming split is realised in a small
vertex disc by replacing the old star with two stars joined by the
split edge. The two intervals of incident edges attach on the two
sides of this edge. The two cut faces now include the new edge, and
their boundaries and every other face boundary are precisely the
induced cycles. The faces remain discs. Repeat this operation,
then subdivide the edges as required to obtain $S$. The extension
assigns each $S$-bridge to one face and gives a single plane drawing
per face, with all its assigned bridges inside its outer cycle.
Mapping the boundary of each such plane disc to the actual cycle
preserving the order and vertex labels extends over the disc.
The interiors of different faces are disjoint and the bridge
drawings from different faces can meet only in $S$. Together the
bridges exhaust all edges and vertices outside $S$. This embeds
$G$ on the Klein bottle. Finally, cap a regular neighbourhood if
needed to apply Euler's inequality for a simple connected graph of
order at least three on a surface of Euler genus at most two. It
gives $e\le3n$, whereas $\delta\ge7$ gives $e\ge7n/2>3n$.
[Hegde–Thomas, §§1–2 and Theorem 2.1](https://thomas.math.gatech.edu/PAP/disks.pdf)

**Theorem 2 for a simple embedded minor.** Dvořák–Thomas Theorem 25
takes any fixed graph embeddable on the surface and yields a single
respectful-tangle threshold for it. The mesh $T$ of Theorem 1
qualifies on $N_2$. Their Theorem 23 independently supplies a
representativity threshold on each nonspherical surface. Theorem 24
gives the respectful tangle at the actual representativity order,
by choosing the disc side of each shorter normal noose as small.
Conversely, by definition, a respectful tangle of order $t$ excludes a
noncontractible normal noose with fewer than $t$ contacts. Taking the
larger of the thresholds gives both exclusions for simple embedded
minors. The host has the required connectivity and minimum degree by
the hypotheses of Theorem 2 or the pinned minimum-host input.
[Dvořák–Thomas, §2.4, Theorems 23–25](https://arxiv.org/pdf/1401.1399) ·
[Minimum-host audit, Host assumptions](hc7_surface_precolouring_and_treewidth_audit.md#host-assumptions-and-theorem-1)

**Theorem 28 and the cell skeleton.** Theorem 28 permits any positive
non-decreasing function $\varphi$, including a positive constant at
least $\theta=\max(\theta_1,\theta_2)$. It gives a segregation of $G-A$ with
linked cells after omitting the stated societies, and a $2$-cell
embedding of their skeleton with a respectful tangle of order at
least $\varphi(|A|)$, conformal to the original tangle after removal
of $A$. For each linked cell take a boundary-rooted clique model.
Different cells share only boundary vertices. Joining the local
bags having the same root gives disjoint connected bags, and the
local witness edges realise the skeleton in $G-A$. This gives its
underlying simple graph as a simple minor, and realises each
parallel edge if contractions retain multiplicity. Dvořák–Thomas
expressly define $T(\mathcal S)$ as a multigraph below Theorem 20,
where different cells may supply edges on the same boundary pair.
Line 78 keeps this drawing and establishes the threshold for its
simple subdivision before applying the simple-graph minor theorem.
[Dvořák–Thomas, definition after Theorem 20, pp. 23–24, and §2.5, Theorem 28](https://arxiv.org/pdf/1401.1399)

Let $C$ be the loopless embedded cell skeleton on $N_2$, and let
$C^*$ be the simple graph obtained by subdividing each edge once,
with a different new vertex on every edge. The drawing has the same
complementary regions, so it remains cellular. Its representativity
equals that of $C$.
For the direction needed here, take a noncontractible $C^*$-normal
noose with $k$ contacts. At each subdivision vertex it visits,
slide the contact to an original endpoint of that edge. More
explicitly, run the two arms of the noose beside that half-edge,
in their respective incident sectors, to meet at the endpoint
instead. The replacement is homotopic relative to its ends in a
disc neighbourhood of the half-edge, and it meets the original graph
only at the endpoint. The finitely many replacements can be made
in general position off the original vertices, so the result is
a non-null-homotopic closed curve with at most $k$ original
vertex contacts counted with multiplicity. It may have repeated
points. Split it at each repeated point, including repetitions
at a vertex of $C$. At least one resulting simple closed curve is
noncontractible, since splitting expresses the original loop as a
product of loops up to conjugation. That curve is $C$-normal
and uses at most $k$ contacts. The reverse inequality follows
because any $C$-normal noose is also $C^*$-normal.

The respectful order of $C$ bounds the representativity of
$C^*$ from below, and $\varphi\ge\theta\ge\theta_2$ meets the
threshold of Theorem 23 for $T$. To transfer the result from
$C^*$ to the underlying simple graph of $C$, take the
branch sets of its $T$ model and retain the original vertices in
each. A bag with no original vertex would be a single new degree-two
vertex, which cannot witness the six required neighbours of a mesh
vertex. Paths within each bag remain connected after replacing each
subdivided edge by its original edge. If a witness between two bags
has one end at a subdivision vertex, the other original endpoint of
that subdivided edge lies in the subdivision vertex's bag by its
connectedness and its nonempty set of original vertices. This
produces the required adjacency after suppressing subdivisions and
parallel edges. Thus $T\preceq G-A\preceq G$, contradicting Theorem 1.

The permitted-surface restriction transfers from the embeddability
part of the pinned Rung 1 proof because Theorem 28 expressly requires
$K_7$ to be nonembeddable in the arrangement surface. The two cyclic
face families there give a torus embedding of $K_7$, and adding a
crosscap in a disjoint disc gives its embedding in $N_3$. Adding
handles or crosscaps gives all orientable positive genera and
nonorientable genera at least three. This suffices for the restriction
to $S_0,N_1,N_2$. The exclusion applies to the linked
skeleton on $N_2$, leaving $S_0$ and $N_1$ for the arrangements with
the prescribed order. [Permitted surfaces, Proposition 4.1 and its audit](hc7_unconditional_log_treewidth_audit.md#5-the-surface-propositions)

## 4. Proposition 4

Postle–Thomas Theorem 3.17 permits an arbitrary marked subset $S$ of
an embedded graph and a type 345 list assignment. Their five-list case
means at least five colours at each vertex, so both the five-element
lists off $S$ and the full six-element lists are legal. The subgraph
$Q$ contains $S$, has order at most $\beta(g+|S|)$, and every
$L$-colouring of $S$ extending to $Q$ extends to the full graph.
Restriction gives the reverse implication. Properness on edges within
$S$ is guaranteed here by taking the trace from the actual quotient
colouring, which retains every such edge of $G$. The theorem also
allows $S=\varnothing$. When $g=0$ as well, the witness is empty
and its empty colouring extends, in accordance with planar
five-choosability. [Postle–Thomas, §1 and Theorems 3.11 and 3.17](https://thomas.math.gatech.edu/PAP/hyperbolic.pdf)

There are $r+1$ disjoint intervals $(L_i,L_{i+1}]$ and at most $r$
pair counts. Each positive pair count is in at most one interval.
For an empty interval every pair is either low (count $\le L_i$)
or high (count $>L_{i+1}$). Counting the endpoints of $E_0$ and
the common neighbours for each low pair gives
$|S|\le2k+rL_i$. If a vertex outside $S$ sees two different groups,
the pair of these neighbours is low, since a high pair joins
them in the same group. This puts that vertex in $S$, a contradiction.
For each assignment on the $q$ groups the lists therefore omit
at most one colour outside $S$. The union of the witnesses has
$S\subseteq U$ and order at most
$6^q\beta(g+|S|)\le M(L_i)$.

The forest at line 91 has exactly $|Z|-q$ edges. Its stated bound
$\max\{0,h-1\}$ includes the empty edge set. For $h=0$ there are
no groups or connectors and one empty assignment. For $h=1$
there is at most one singleton group and
again no connectors. In both cases $r=0$, the sole interval is empty
of pair counts, and the same construction works. Otherwise a high
forest edge has more than $L_{i+1}\ge |U|+h$ possible connectors
outside $Z$. Removing the at most $|U|$ vertices of $U$ and the
already used at most $h-2$ connectors leaves a choice. Distinct
connectors subdivide a forest, and contracting its components
identifies only the designated group vertices and connectors.

Line 91 keeps all of $G[U]$ and all $U$–$Z$ edges, and retains
only the designated forest edges at each connector. Since $Z$
is independent, the internal edges of each group and its
connectors form exactly the subdivided tree. Its contraction
leaves no loop on $w_j$. Coalescing parallel edges preserves
every adjacency between $U$ and a contracted group.
This gives $|V(G')|=|U|+q\le M(L_i)+h\le M(L_r)+h<|V(G)|$.
The excluded minor condition is inherited and the order decrease
gives a proper minor, hence a six-colouring.

For the lift choose the group assignment from the quotient
colouring itself. Every edge of $Q_\psi$ remains in $G'[U]$,
and each edge from $U$ to $Z_j$ becomes an edge to $w_j$.
Thus the quotient colouring respects the lists of $Q_\psi$.
Extend its trace on $S$ to $F$ by Theorem 3.17. Every edge of $F$,
including those within $S$, is proper. Edges of $E_0$ also have
both ends in $S$ and retain the proper quotient colours. Edges
from $S$ to $Z_j$ retain the proper quotient colours at both
ends. Edges from $V(F)\setminus S$ to $Z_j$ are proper by their
lists. There are no edges inside $Z$. The contradiction gives
the stated $N(g,h,k)$.

## 5. The projective-plane statements

**Proposition 5.1.** In a barycentric subdivision the vertices are
nonempty faces of the previous complex and edges are comparisons
by inclusion. Three pairwise comparable faces form a chain, so
every three-cycle is a face. The mesh tends to zero since on each
Euclidean triangle barycentric subdivision reduces the diameter
by a factor at most $2/3$. A normal noose with at most $r$ vertex
contacts lies in at most $r+1$ successive closed faces, including
the zero-contact case. Their union has diameter at most the sum
of their diameters, less than the chosen Lebesgue number, so the
noose lies in one chart disc. This yields the required
representativity. Choose two fixed distinct points of the surface
and a vertex within one mesh diameter of each. Any path of at
most three edges between these vertices would bring the original
points within five mesh diameters, which fails for sufficiently
fine subdivision. Thus the vertices can be taken at graph distance
at least four. The cut proof gives four-connectivity, and the
pinned one-edge obstruction applies to any projective-planar
base and any one added edge. Euler's formula gives $3n-3$ base
edges, hence $3n-2$ after the jump, excluding an $N_1$ embedding.
[Spherical piece and vortex bounds, Theorem 3(2)](hc7_spherical_piece_and_vortex_bounds.md#3-sharp-metric-separated-exterior-path-thresholds) ·
[Audit of the one-edge obstruction](hc7_spherical_piece_and_vortex_bounds_audit.md#4-exterior-path-thresholds)

The one-edge input covers a jump used inside a branch set as well
as a jump used between bags. In the former case, deleting it from a
chosen branch-set tree and contracting the two remaining trees would
give an embedded $K_6$ and two extra vertices whose neighbourhoods
partition its vertices. The projective-plane edge bound forces both
extra vertices to have degree three, and their deletion leaves two
complementary triangular faces of a cellular $K_6$. The other eight
faces would each need an edge on one of those triples, but only six
such face-sides remain. If the jump is unused or witnesses a contact
between bags, the base would contain $K_7$ or $K_7-e$, respectively,
both excluded by the projective-plane edge bound.

Suppose there were an embedding in $N_2$. The edge $uv$ has no
common neighbour at its ends. Contract it in the surface to obtain a
simple embedded $P'$ with $n'=n-1$ vertices and $3n'$ edges. To see
why capping a regular neighbourhood forces the original embedding to
be cellular, let $b_i$ count the boundary circles of a complementary
component of the neighbourhood and let $g_i$ be its capped Euler
genus. The drop of Euler genus on capping the neighbourhood is
$\sum_i(2(b_i-1)+g_i)$, by additivity of Euler characteristic along
circles. Every term is nonnegative and vanishes only for a disc.
In the capped embedding the simple graph has no facial walk of
length below three, by simplicity and its minimum degree of at
least three. Its edge count forces Euler genus two, equality in
the face-length bound, and $2n'$ triangular faces. The drop
calculation proves the same for the original embedding.

The neighbourhoods of $u$ and $v$ were disjoint and anticomplete,
since an overlap or an edge between them gives a path of length at
most three. Every triangle through the merged vertex therefore
comes from one of the two original stars, and the images of all
old facial triangles are distinct. The original triangulation has
$2n-2=2n'$ faces and no further triangles. Two facial occurrences
of the same triangle would require its two incident edges to use
both rotation wedges between them at each corner, forcing degree
two. Hence every triangle is facial. At the merged vertex their
consecutive-neighbour pairs form exactly the two disjoint original
link cycles. A surface rotation gives a single cyclic link. This
contradiction proves the asserted nonembeddability on $N_2$.

**Proposition 5.2.** The stated deletions of one, two and four
vertices leave subgraphs of $P$. In fact one deletion suffices in
all three cases. For Type 3, delete one copy and identify the
survivor with the original vertex, keeping only its inherited
edges. For Type 5, delete one endpoint of the added jump. The
remaining graph is a subgraph of the conforming double split,
which embeds on $N_1$ by the local disc construction. The Type 1
deletion already uses one endpoint.

For robustness, take a putative unbounded sequence of failures
with at most $b$ deleted vertices. Pass to fixed cardinality and
order the deleted vertices arbitrarily. Compactness of the
corresponding finite product yields convergence with coincidences
allowed. Move the resulting finite set off the drawing of $K_7-e$
by an ambient homeomorphism, then apply the inverse to the drawing.
Choose its approximation discs and arcs with positive clearance
from the limit set. Then all their approximants avoid the deleted
vertices for large $j$. Finally, in a $T_j$ model in $P^+$, at most
one branch set is hit by each vertex in the projective-planarising
set. Deleting those branch sets leaves a model of $T_j-B$ with
$|B|\le4$ in a projective-planar graph. For sufficiently large $j$
this gives the impossible $K_7-e$ minor, since $20>3\cdot7-3$.
The bound on $j$ depends only on the fixed deletion bound, so the
conclusion is uniform even as $P$ varies.

**Proposition 5.3.** The middle drawing in Figure 6 has thirteen
vertices and three crossings. At each crossing the two thick edges
are disjoint as abstract edges. Contract each of the six thick
edges to one bag and take the top vertex $t$ as a seventh bag.
Label the horizontal and vertical thick edges at the upper,
lower-left and lower-right crossings $A,B$, $C,D$, $E,F$,
respectively, with endpoints ordered from left to right or top to
bottom. The contacts from $t$ go to $a_1,b_1,c_1,d_2,e_2,f_1$.
The remaining contacts can be read from the figure as follows.

| First bag | Contacts to later bags |
|---|---|
| $A$ | $a_1b_2, a_1c_1, a_1d_1, a_2e_1, a_2f_1$ |
| $B$ | $b_2c_2, b_2d_1, b_2e_1, b_1f_1$ |
| $C$ | $c_1d_1, c_2e_1, c_2f_2$ |
| $D$ | $d_2e_2, d_2f_2$ |
| $E$ | $e_1f_1$ |

To remove one crossing, replace its small disc by a Möbius band.
Two disjoint fibres of the band, in its interval-bundle
description over a circle, have endpoints in alternating order
on the boundary. Match these to the four ends where the strands
were cut. This leaves a drawing on $N_1$ with precisely two
crossings. At a jump crossing, subdivide one strand on either
side and discard the intervening segment. The retained strand
is now uncrossed and the two new marks can be transported to
any two distinct limit points. At a cross crossing, cut out the
disc and keep four marks, with the two discarded connections
joining opposite positions. The two crossing discs are disjoint
in the original drawing. After cutting, the ambient transport
from §1 applies simultaneously to the retained discs and the
other marked points. This covers two jumps, a jump and a cross,
and two crosses. [Bokal–Fijavž–Mohar, Figure 6 and Proposition 6.1, p. 353](https://www.sfu.ca/~mohar/Reprints/2006/BM06_SiamJDM20_Bokal_CrossingNumber.pdf)

The hypotheses at line 114 now give the two vertex-disjoint paths
of each cross, their opposite pairing and their four unchanged
mesh endpoints. Uniform approach to the incoming segments outside
the shrinking neighbourhood supplies the separation used in §2.
Take each template cut boundary slightly outside its enclosing
circle, in a collar narrow enough to miss the other sites. Draw
the leads inward to the four marks. Each shortened lead arc
ends inside its terminal disc on the outward side of the mark.
Thus all template arcs and all non-corresponding discs have
positive separation from the incoming segments. The template
discs meeting the segments are precisely the corresponding
terminal discs. The shrinkage of the modified regions gives
positive clearance for every template bag and witness path.

For a general triangulation the bound on the distance from any
vertex of $L_j(B)$ to $B$ is its maximum closed-face diameter.
Consequently the positive separations persist at sufficiently
small mesh size. The endpoints of each reserved path land in
the intended bags. Trimming between those bags and retaining
its final edge restores the connection. Distinct defects are
disjoint, so the assignments for one leave those for the other
intact. For a jump the two endpoints land directly in the two
marked bags and the added edge is the witness. The restored
minor is a subdivision of the graph in Figure 6 and therefore
contains a $K_7$ minor.

## Verification boundary

The deductions above are written reconstructions. I inspected
the cited primary statements and rendered and inspected the
original pages containing Koman's Table 13 and Figure 5 and
Bokal–Fijavž–Mohar's Figure 6. The nine Type 5 choices follow
from the two independent three-row block lists. The revised
text incorporates the three repairs verified above.

The repository index requires authored audit links to resolve to
tracked paths. I ran its check and report with a disposable Git index
and object directory containing this audit. The worktree's own index
and tracked files were left unchanged.
