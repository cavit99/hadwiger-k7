# A structural attack on the degree-seven split neighbourhood

**Status. Unaudited working draft, 2 December 2026.** The unrestricted
implication remains open. Every host with a subcubic exterior contains
a seven-clique minor. The planar deletion also gives the minor when the
exterior apex sees the three surviving four-clique vertices. A separate
path-packing theorem allows five arbitrary exterior terminals and restricts
the placement of every literal five-clique in a possible counterexample.

## Hypotheses and the two alternatives

Let $G$ be a finite simple seven-connected graph. Fix a vertex $u$ with
$N(u)=P\mathbin{\dot\cup}D$, where $P$ induces a triangle, $D$ induces
a four-clique and the two sets are anticomplete. Write $C=G-N[u]$,
$M=G-(\{u\}\cup D)$ and $K=\{u\}\cup D$. We identify an induced graph
with its vertex set when taking differences. A set *touches* a vertex
outside it if there is an edge between them. Each $p\in P$ has at least
four neighbours in $C$, and each $d\in D$ has at least three. In
particular $|G|\ge12$.

**Proposition.** No two vertices of $G$ have planar deletion. For every
$r\in D$, with $Q=D-\{r\}$, at least one of the following holds.

1. $H=G-\{u,r,z\}$ is four-connected planar for some $z\in C$.
2. $J=G-\{u,r\}$ has a $K_5$ model each of whose bags meets $P\cup Q$.

**Proof.** Suppose $G-\{a,b\}$ is planar. This graph is five-connected.
A plane graph of connectivity at least four and order greater than four
contains no $K_4$, since an additional vertex in a face of an embedded
$K_4$ is separated by its boundary triangle. If $u$ survives, both
deleted vertices must hit $K$, hence both are in $D$ and the four-clique
$P\cup\{u\}$ survives. If $u$ is deleted, minimum degree five and the
planar edge bound give at least twelve vertices of degree five in the
planar graph. All need the two deleted vertices as neighbours to have
degree seven in $G$. This contradicts $d_G(u)=7$.

Now $J$ is five-connected and nonplanar. It contains an ordinary $K_5$
minor, for example by Lo's Theorem 1.3, which gives a $K_6$ minus one
edge and hence a $K_5$. For any nonempty $X\subseteq C$, its boundary
in $J$, together with $r$, separates $X$ from $u$ in $G$, so its order
in $J$ is at least six. Apply the structural two-triangle theorem to
$J,P,Q$. Both alternatives are allowed. If the first occurs for no
$r$, the second occurs for all four choices.
[Lo, Theorem 1.3](https://arxiv.org/html/2603.27973v1) ·
[Two-triangle theorem and proof](../results/hc7_two_triangle_case_closure.md)

## Two connected sets seen by the five-clique

**Lemma.** The graph $M$ is three-connected. If $U$ consists of one
$p\in P$ and at most two vertices of $C$, is connected in $M$, and
touches all of $D$, then $G$ contains a $K_7$ minor.

**Proof.** After at most two deletions in $M$, some vertex of $P$
survives, and all surviving vertices of $P$ are together. Any other
component lies in $C$ and has boundary of size at most $2+4$ in $G$,
separating it from $u$. This proves three-connectivity.

Two disjoint connected sets in $M$, each meeting $P$ and touching all
of $D$, complete the five singleton bags in $K$. The two sets touch
through distinct vertices of the triangle. If $M-U$ is connected, it
is the second such set alongside $U$, since each $d$ has at least three
exterior neighbours. Otherwise $|U|=3$ and every component of $M-U$
touches each vertex of $U$. Let $B$ contain the surviving $P$ vertices
and choose a different component $X$. Its boundary in $G$ is contained
in $U\cup D$, as it misses $u$. Seven-connectivity implies $X$ touches
every $d$. Take $X\cup\{p\}$ and $B\cup(U-\{p\})$. The first is
connected by its contact to $p$. Each added vertex in the second touches
$B$, and together they carry all the $D$ contacts of $U$.

## A planar deletion with three prescribed apex contacts

**Theorem.** In alternative 1, if $z$ sees every vertex of $Q$, then $G$
has a $K_7$ minor. The theorem allows $z$ to miss $r$ and all of $P$.

**Proof.** Embed $H$ in the sphere. Four-connectivity makes both triangles
facial. Every vertex outside $P\cup Q$ has degree at least five in $H$,
and each such vertex of degree five sees both $r$ and $z$. Let $W$ be the
set of those vertices. Each $p$ has degree at least five in $H$ and each
$q\in Q$ has degree at least four. The planar inequality
$\sum_v(6-d_H(v))\ge12$ therefore gives $|W|\ge12-3-6=3$.

If $z$ sees $p\in P$, take any $w\in W$. The connected set
$\{p,z,w\}$ touches all of $D$, so the preceding lemma applies. This
also repairs the suggested model with singleton $r,z$, which would
require the additional edge $rz$.

Suppose henceforth that $z$ misses $P$. Each $p$ then has degree at least
six in $H$. Write $L=H-Q$. This graph is two-connected. For each
$x\notin Q$, the facial triangle $Q$ is nonseparating in the
three-connected plane graph $H-x$. Indeed, two components off $Q$ would
both attach to all three of its vertices. On the side opposite its face,
a tree through the first component joining the three vertices splits
the disk into regions each incident with at most two, excluding the
second component. The same reasoning gives connectivity of $L$ itself.
Removing $Q$ merges its incident faces into one face of $L$, bounded
by a simple cycle $B$. All exterior neighbours of $Q$ lie on $B$.
Call the disk bounded by $B$ away from $Q$ the inner disk.

**Access from the triangle.** We claim that in $H$ there is a path
from a vertex of $P-B$ to a vertex of $W$, meeting $B$ only possibly
at its last vertex.

To prove the claim, triangulate $H$ on its existing vertices. On the
side of $B$ containing $Q$, triangulate each incident face by a fan
from a vertex of $Q$ on that face. All vertices of $B$ now see $Q$.
In the inner disk, preserve the components off $B$ and their
adjacencies to individual vertices of $B$. For a face with at least
two vertices on $B$, cut off each nonempty run of off-$B$ vertices
by a chord between its two boundary ends. These ends are distinct.
If the same pair bounds two runs, use its chord once. Triangulate the
resulting polygons, omitting any edge already on their boundary. Each
run polygon has only its two ends on $B$ and both already touch the
component of the run. A face with at most one vertex on $B$ can be
triangulated directly. Face boundaries of a three-connected plane
graph are induced cycles, so a required diagonal of an undivided face
is available. Doing one face at a time preserves three-connectivity.
This produces a simple four-connected triangulation $H^*$. Adding $u$
with neighbourhood $P\cup Q$ to $H^*$ gives a five-connected graph,
since it contains the spanning graph $G-\{r,z\}$.

Name the vertices of $Q$ by $q_1,q_2,q_3$. In $H^*$, on the side of
$q_iq_j$ opposite $Q$, denote the third vertex of the incident face
by $t_{ij}$. These three vertices are distinct, since $H^*$ is
$K_4$-free. Following the triangular faces around each $q_i$ gives
three arcs covering $B$, with the $t_{ij}$ as consecutive endpoints.
The vertices of an arc are the outside neighbours of its $q_i$.
An interior vertex of an arc sees only that $q_i$, since every triangle
in $H^*$ is facial. Call these vertices private to their arc.

Consider a chord $xy$ of $B$ in the inner disk. Its ends cannot be on
one arc, since $q_i x y$ would be a nonfacial triangle. Nor can an end
be $t_{ij}$ with the other end private to the third arc, indexed by $k$.
The quadrilaterals $xq_iq_kyx$ and $xq_jq_kyx$ would then have,
on the sides away from the remaining vertex of $Q$, respectively
$t_{ik}$ and $t_{jk}$ strictly inside. In the inner disk these are
opposite sides of the chord. Each quadrilateral bounds a region
containing no surviving $Q$ on that side, so deleting its four vertices
from $H^*+u$ shows it must contain a vertex of $P$ strictly on that side.
There are no vertices between $Q$ and $B$ except those on the two
boundaries, and no cap-side edge between two $B$ vertices except
boundary edges. Thus two members of the literal triangle $P$ would lie
on opposite sides of the chord and could not be adjacent.

Every chord consequently joins private vertices on two different arcs
$i,j$. Take the $x$–$y$ boundary interval containing $t_{ij}$ and no
other corner. The quadrilateral $xq_iq_jyx$ encloses that interval
and its corresponding inner subdisk on the side away from $q_k$.
As above it contains a vertex of $P$ strictly on this side. Since $P$
is a clique, the entire triangle lies in the closed subdisk cut off by
the chord, possibly using $x,y$ or open-interval vertices. If chords
exist, select one with a shortest such interval. An internal chord of its
subdisk boundary would join private vertices of the same two arcs and
cut off a shorter interval, so there is none. In the triangulated disk bounded by $xq_iq_jyx$ each boundary vertex has degree at least
three in that disk, since there is no diagonal and each boundary edge
has an interior facial neighbour. The disk identity
$$
   \sum_{v\ \mathrm{interior}}(6-d(v))
   +\sum_{v\ \mathrm{boundary}}(4-d_{\mathrm{disk}}(v))=6
$$
gives at least two units of positive curvature in the interior. No
vertex of $Q$ lies there, each $P$ vertex has degree at least six,
and each other vertex has degree at least five. Thus some exterior $w$
of degree five in $H^*$ lies in the chosen subdisk or on its boundary
interval, away from $x,y$. Its degree in $H$ was already at least five,
so $w\in W$. If $B$ has no chord, use the whole inner disk instead.
The sphere degree count for $H^*$ supplies such a $w$ in this closed disk.

In both cases the chosen disk has chordless boundary and contains some
$p\in P-B$. Otherwise all three vertices of $P$ would lie on its
boundary. Their edges lie in the inner disk and force the chordless
boundary itself to be $P$. Its interior must be empty since $P$ is
facial and $Q$ lies outside. In the chord case this excludes the $w$
just found. In the whole-disk case $B=P$ would contain none of the
original neighbours of $Q$ outside $Q$. In a triangulated disk with
chordless boundary and nonempty interior, the interior is connected and
every boundary vertex touches it. Indeed, the interior neighbours at
each boundary vertex form a nonempty path in its link, and consecutive
boundary vertices share an interior neighbour. Every other interior
vertex reaches one of these paths on its way to the boundary. This
connects $p$ to $w$ off $B$ in $H^*$, allowing $w$ itself on $B$.
The deliberately preserved component incidences give the claimed path
in the original $H$.

**Retaining a connected complement.** Fix these endpoints $p,w$.
The set $S=Q\cup(B-\{w\})$ is connected, since each $q$ has at least
two neighbours in the original $B$. Among induced $p$–$w$ paths in $H$
avoiding $S$, maximize the orders of their complementary components
lexicographically, listing the $S$ component first and the others in
decreasing order. Such a path exists by the claim and chord shortening.
If another component exists, choose a smallest one $T$ other than the
$S$ component, breaking ties by taking it last. It has at least three
path attachments by three-connectivity. Let $a,b$ be the first and
last. Some vertex strictly between $a,b$ must see another
component, since otherwise deleting $a,b$ separates $T$ and the open path interval
from the other components, by inducedness. Replace the $a$–$b$
subpath by a shortest path through $T$ with interior in $T$. Its
interior has no neighbours on the retained portions beyond $a,b$.
The replacement stays induced (the old $a,b$ were nonconsecutive).
It avoids $S$. All old components except $T$ survive in full, possibly
merging, and one gains an old interior path vertex. Since $T$ was last,
the ordered list increases, a contradiction. Thus the chosen path has
connected complement. This is the nonseparating-path exchange of
[Du, Li, Xie and Yu, pp. 15–16](https://arxiv.org/pdf/2303.12146#page=15).

Trim to the subpath $F$ ending at the first $W$ vertex and starting at
the last preceding $P$ vertex. Restoring the trimmed tails preserves
complement connectivity, since every vertex on the original induced
path has a neighbour outside it by minimum degree four. The only
possible $B$ vertex on the original path was $w$, so $F$ still uses
at most one vertex of $B$. The connected set $B-F$ lies in a
single component of $H-(Q\cup F)$. A second component would already
be separated in $H-F$, as all outside neighbours of $Q$ are on $B$.
Use the five singleton bags in $K$, together with
$$
                      \{z\}\cup V(F),\qquad V(H)-(Q\cup V(F)).
$$
The first is connected through its $W$ endpoint, sees $r$ there and
sees $Q$ through $z$. The second retains a $W$ neighbour of $r$ and
a neighbour of each $q$ on $B$. Both meet $P$, giving their mutual
edge and both contacts to $u$. All contacts are in $G$.

## Six disjoint paths using prescribed exterior terminals

**Working proposition.** Assume the exact split neighbourhood in a
seven-connected graph. Write $C=V(G)\setminus N[u]$. Fix
$0\le k\le3$, a set $I\subseteq D$ of size $k$, and any
$T\subseteq C$ of size $5-k$. Put $D'=D\setminus I$ and
$H=G-(\{u\}\cup I)$. There are $6-k$ vertex-disjoint paths in $H$
with ends in different classes among $D',P,T$. All terminals are ends.
At $k=0$ precisely five of the six paths end in $T$.

**Proof.** For $k=3$, link $P$ disjointly to the three vertices of
$D'\cup T$ by Menger in the three-connected $H$.
For $k\le2$, write $q=5-k$, so $H$ is $(q+1)$-connected.
There are $2q+2$ terminals. Suppose at most $q$ disjoint paths have
ends in different classes. Apply the set-valued Mader path theorem in
[Niu and Zhang, Lemma 3.2](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/DM-2009-Apex.pdf#page=4),
as in the [five-path proof](../results/hc7_split_clique_mader_paths.md).
It gives a deleted set $W$, a partition of $V(H)-W$ into nonempty
sets $Y_i$, and sets $X_i\subseteq Y_i$, with the following properties.

- Writing $w=|W|$ and $s_i=|X_i|$, the cost
  $w+\sum_i\lfloor s_i/2\rfloor$ is at most $q$.
- Every surviving terminal and every vertex adjacent in $H-W$ to a
  different part is in the frontier $X_i$ of its own part.
- Every path between different classes in $H-W$ uses an edge internal
  to some part.

In $H-W$, delete every edge internal to a part. For each class $S$,
let $A_S$ be the union of the resulting components meeting $S-W$.
These sets are disjoint by the last property, and their vertices lie on
frontiers because all other vertices are isolated nonterminals. Every
path in $H-W$ between two different such unions uses an internal
edge of a part. The maximal consecutive visit to that part containing
this edge has two distinct frontier ends. Path ends are in the unions,
and at each other end the path leaves the part. Thus a packing between
different unions has size at most $\sum_i\lfloor s_i/2\rfloor\le q-w$.
The two classes other than $S$ have at least $q+1-w$ terminals left.
Since $H-W$ is $(q+1-w)$-connected, Menger implies
$$
                         |A_S|\le q-w.
$$
The equality $|T|=q$ forces $W\subseteq T$. The size
$|D'|=q-1$ forces $w\le1$, and for $k=2$ the equality
$|P|=q$ forces $w=0$.

Choose a certificate of maximum $w$. Every frontier is nonempty,
since otherwise its terminal-free part is isolated from the surviving
terminals in the connected graph $H-W$. A positive even frontier
has at least two vertices. Move one of them from the frontier and its
part to $W$. The part stays nonempty, the cost stays fixed and all
three conditions persist. A path avoiding the moved vertex retains its
old witness edge. This contradicts maximality, so every $s_i$ is odd.
If $s_i+w+k\le6$, then $Y_i=X_i$. A nonempty interior of $Y_i$
has no neighbour $u$, because every surviving neighbour of $u$ is a
terminal and an interior contains none. Its entire boundary in $G$ lies in
$X_i\cup W\cup I$, a cut of size at most six separating it from $u$.

A singleton frontier therefore gives a singleton part. A terminal of
class $S$ in that part has degree at most
$|A_S|-1+w\le q-1$ in $H$, which is impossible. A size-three
frontier also equals its part, and any terminal in it has degree at most
$2+|A_S|-1+w\le q+1$. Exterior terminals have degree at least
$7-k=q+2$ in $H$, since they miss $u$. For $k\ge1$, a
triangle vertex has degree at least six there, since it misses $I$,
and so cannot lie in a size-three part. Two terminals of the same class
in that part would lower the degree bound by one through double
counting, below the minimum degree of $H$. A vertex of $D'$ and
one of $P$ in that part would likewise lower it by one through their
missing edge. Thus every size-three frontier holds at most one terminal.

For a budget $b=q-w$, a nonsingleton frontier of cost $j$ has size
$2j+1$. Its terminal capacity is at most one for $j=1$ and at most
$2j+1$ for $j\ge2$. All terminals outside $W$ must fit in these
capacities. The following table enumerates partitions of the full cost
and lists the corresponding maximum terminal counts in the same order.
Smaller costs are covered by adding cost-one parts for this upper bound.

| $b$ | Partitions of $b$ into frontier costs | Terminal capacities |
|---|---|---|
| 3 | $3,\ 2+1,\ 1+1+1$ | $7,6,3$ |
| 4 | $4,\ 3+1,\ 2+2,\ 2+1+1,\ 1+1+1+1$ | $9,8,10,7,4$ |
| 5 | $5,\ 4+1,\ 3+2,\ 3+1+1,\ 2+2+1,\ 2+1+1+1,\ 1+1+1+1+1$ | $11,10,12,9,11,8,5$ |

For $k=2,w=0$, budget three cannot fit eight terminals. For $k=1$
and $w=1$, budget three cannot fit nine. For $k=0,w=1$, budget four
cannot fit eleven. It remains to consider $w=0$ and $k=1$ or zero.

If $k=1$, ten terminals and budget four force two frontiers of
size five, both filled with terminals and both equal to their parts.
If a part contains $t\ge1$ vertices of $T$, each of those vertices
has degree at most $4+(4-t)$ in $H$, since $A_T=T$. Its degree
is at least six, so $t\le2$. Each of the two parts consequently has
two vertices of $T$ and three from $D'\cup P$. Choose a triangle
vertex and its part, and denote the numbers from $D',P$ in that
part by $d,p$. Its degree is at most
$4-d+(4-p)=5$, contradicting its degree of at least six.

If $k=0$, twelve terminals and budget five force frontiers of sizes
five and seven, both filled with terminals. The size-five frontier
equals its part. If it contains $t\ge1$ vertices of $T$, each has
degree at most $4+(5-t)$ in $H$, since $A_T=T$. The lower bound
seven gives $t\le2$. Thus some vertex in the part belongs to $D\cup P$.
Choose one. With $s$ terminals from its own class and $\ell$ from the
opposite one there, its degree is at most $4-\ell+(5-s)=4+t$.
It has degree at least six, so $t=2$. Both exterior terminals in
this part attain the upper bound seven. They are adjacent, and have
six common neighbours, namely the three other part vertices and the
three vertices of $T$ in the other frontier. The two exterior terminals
miss $u$, so each has degree seven also in $G$. The six common neighbours therefore form the entire external
boundary of their pair. Deleting them separates the pair from $u$,
contradicting seven-connectivity. This proves the proposition.

## Placement of every literal five-clique

**Working consequence.** In a $K_7$-minor-free host with the exact
split neighbourhood, its literal five-cliques can only be $\{u\}\cup D$,
at most one $D\cup\{x\}$ with $x\in C$, and at most one
$P\cup\{y,z\}$ with $y,z\in C$.

**Proof.** A five-clique through $u$ is its five-clique with $D$.
A five-clique $L$ avoiding $u$ cannot meet both $P$ and $D$.
First suppose it avoids $P$, and put $I=L\cap D$,
$T=L\setminus I$. If $k=|I|\le3$, use the preceding paths as
bags together with the singleton bags at $u$ and the vertices of
$I$. Each bag meets two of the three literal cliques
$\{u\}\cup D,\ \{u\}\cup P,\ L$. Thus any two bags have adjacent
representatives in a common clique. There are exactly seven bags.

If $L$ meets exactly one vertex $p$ of $P$, the audited
[five-path theorem](../results/hc7_split_clique_mader_paths.md)
applies to $T=L-\{p\}$. If $L$ meets two vertices of $P$, delete
those two and $u$. In the resulting four-connected graph, link $D$
disjointly to the remaining vertex of $P$ and the three exterior
vertices of $L$. The four paths and the three deleted singleton bags
again meet two cliques each, giving the same lift.

Finally, two distinct exterior common neighbours of $D$ can be
linked disjointly to two different vertices of $P$ in the
two-connected graph $G-(\{u\}\cup D)$. Add $u$ and $D$ as
singletons. Three exterior common neighbours of $P$ can likewise
be linked disjointly to three vertices of $D$ in the three-connected
$G-(\{u\}\cup P)$. Add $u$ and $P$ as singletons. This proves the
claimed multiplicities. If the one possible common neighbour $x$ of
$D$ sees a vertex $p\in P$, reserve the bag $\{p,x\}$. A four-fan
from another triangle vertex to $D$ in $G-\{u,p,x\}$, stopped
before its four ends, is a second connected bag seeing all of $D$.
The two bags are adjacent via the triangle edge, and adjoining $u$ and $D$
gives $K_7$.

**Unresolved step.** For arbitrary $T$ of size five the six paths
consist of three $D\!-\!T$, two $P\!-\!T$ and one $D\!-\!P$
path, by counting ends. The singleton $u$ sees all of them. The six contacts
between a $D\!-\!T$ path and a $P\!-\!T$ path are not forced
by same-cap edges. Selecting $T$ as a clique provides
all six simultaneously. The packing proposition does not force a
clique on such terminals, and contacts proved in different packings
cannot be pooled. To realize $\{u\}\cup D$ as the sole literal
five-clique, take an exterior $K_{21,28}$ and attach each of the
seven roots privately to a different seven-set in one shore, three sets
in the first shore for $P$ and four in the second for $D$. Deleting
at most six vertices leaves the bipartite core connected and attaches
every surviving root, and $u$ retains a root. Each exterior vertex
has only one cap neighbour and the core is bipartite, so the prescribed
five-clique is unique. Seven disjoint edges of a matching in the core give
seven pairwise adjacent bags. This
example refutes the intermediate assertion that another literal
five-clique must exist.

**Degree-eight consequence.** Suppose $p\in P$ has degree eight and the
missing edges on $T=N_C(p)$ form a matching. Then $G$ contains a $K_7$
minor, for arbitrary degrees of the other two vertices of $P$. Apply
the $k=0$ packing to the five exterior neighbours of $p$. All its neighbours
in $G-u$ are terminals, so its path is a single edge $px$, $x\in T$.
This is exactly the packing used in the audited degree-eight construction.
Explicitly, keep $u,p$ as singletons and the other five paths as bags.
The sole $(P-p)$–$T$ path, ending at $s\in T$, could miss a contact
with a $D$–$T$ path ending at $t\in T$. There is at most one such
$t$. In that event $sx$ and $xt$ are both edges, so add the unused
$x$ to the $s$ path. The $D$ and $P$ clique edges supply the other
path contacts and $u,p$ each see every path at an end.
[Degree-eight construction](../results/hc7_split_clique_degree_eight_paths.md)

## Sparse exteriors and cutvertices

**Lemma.** If three disjoint connected sets of $C$ each touch at least
six of $P\cup D$, then $G$ contains a $K_7$ minor. Consequently $C$
in a counterexample is connected and has at most two endblocks.

**Proof.** If the three sets all touch $P$ at every vertex, each touches
at least three of $D$. Assign to them three distinct adjacent vertices
of $D$. Each set together with its assigned vertex is a bag. The three
bags touch through $D$ and see all four singleton bags $P,\{u\}$.
More generally, this construction only needs the three sets to touch
all $P$ and to admit distinct representatives among their $D$ contacts.

If two of the sets touch all $D$, assign them distinct neighbouring
$P$ vertices and finish with the singleton bags in $K$. In the
remaining case one set $Z$ touches all $D$ and at least two $P$,
and the other two $X,Y$ touch all $P$ and precisely three $D$.
If they miss different $D$ vertices, join $X,Y$ through a vertex of
$P$ and assign a different neighbouring $P$ vertex to $Z$. Both bags
now touch all of $D$. If they both miss $d$, use $X+p,Y+p',Z+d$,
the three singletons of $D-d$, and $u$, where $p,p'$ are distinct
$P$ neighbours of $Z$ and $+$ denotes adjoining the indicated vertex.
The $Z+d$ bag touches both of the first two through $p,p'$.

Every component of $C$ touches all seven roots by seven-connectivity.
Two components therefore suffice by the two-bag construction. In a
connected exterior the interior of an endblock, obtained by deleting
its unique cutvertex, is nonempty and connected. Its boundary in $G$
consists only of roots and that cutvertex, so it touches at least six
roots. Three endblocks give three such disjoint sets.

**Proposition.** If $C$ is a cactus then $G$ has a $K_7$ minor. More
generally this holds for connected $C$ with two distinct endblocks
each of which is a bridge or a cycle. A cactus is a graph whose blocks
are bridges, cycles or isolated vertices.

**Proof.** Work in a possible counterexample. For each triple $Q'$ of
$D$, its common exterior neighbourhood is independent. An edge there
would form a five-clique with $Q'$, excluded above (the $k=3$ case
uses only Menger). Any edge of $C$ with both ends touching at least
three $D$ vertices must therefore touch all $D$. If it also touches
$P$, adjoining that $P$ vertex gives the preceding three-vertex
construction in $M$.

Each pair of $P$ vertices has at most two common exterior neighbours.
Otherwise that adjacent pair has five common neighbours including $u$
and the third $P$ vertex. In the five-connected graph obtained by
deleting the pair, link five common neighbours to $K$ by Menger and
use the paths and the pair as seven bags. In particular, writing
$t(v)=|N(v)\cap P|$ for $v\in C$, we have
$$
  12\le\sum_{v\in C}t(v)\le |C|+\sum_{v\in C}\binom{t(v)}2
                   \le |C|+6.
$$
Thus $|C|\ge6$. There are at most two vertices of $C$ touching all $P$
by the three-path argument above.

In a bridge endblock its leaf touches at least six roots. If it touches
all $D$ it also touches $P$ and the short construction finishes.
Otherwise it touches all $P$ and three $D$. In a cycle endblock the
cycle minus its attachment vertex is a path of at least two degree-two
vertices. If none touches all $P$, each touches at least five roots
and cannot touch all $D$, again by the short construction. Thus each
touches exactly two $P$ and three $D$. Two consecutive vertices now
give a forbidden edge by the first paragraph. Consequently the endblock
has a degree-two vertex off the cutvertex touching all $P$ and at least
two $D$.

Choose such a vertex (or the leaf) from each of the two endblocks.
The graph obtained from $C$ by deleting those two vertices is
connected and nonempty. It still touches every root, by the bounds on
their numbers of exterior neighbours. The two chosen singletons and
this remainder all touch $P$. Distinct $D$ representatives exist since
the two singletons each have at least two choices and the remainder
has all four. This completes the model. Finally a connected cactus
with multiple blocks has at least two such endblocks. If $C$ is a
single cycle, its at least six vertices include two consecutive ones
which do not touch all $P$, since at most two touch all $P$. The same
edge argument finishes. Smaller one-block exteriors were excluded by
$|C|\ge6$.

## Closure for subcubic exteriors

**Theorem.** If $\Delta(C)\le3$, then $G$ contains a $K_7$ minor.

**Proof.** Suppose otherwise. In addition to the pair bound on $P$,
each triple $Q'\subset D$ has at most one common exterior neighbour.
Indeed, if $x,y$ were two, link $x,y$ and the unique $d\in D-Q'$
disjointly to $P$ in the three-connected graph $G-(\{u\}\cup Q')$.
The three paths touch one another and $u$ through $P$ and each
touches all of $Q'$ at its other end. Add the singleton bags $u,Q'$.

For $v\in C$ write $t(v)=|N(v)\cap P|$ and $s(v)=|N(v)\cap D|$.
Then $t+s\ge4$. If $t=0$ then $s=4$. Two such vertices are impossible
by the triple bound. The connected exterior has other vertices, so
this vertex has a neighbour with $t>0$. They and a neighbouring $P$
vertex form a connected three-vertex set touching all $D$, excluded
by the short construction in $M$. Similarly, $s=4$ is impossible
when $t>0$. Every vertex therefore touches $P$ and misses some $D$.

A vertex with $t=1$ has $s=3$. Call these vertices $O_i$, naming their
single $P$ neighbour $p_i$ and their single missed $D$ vertex $d_i$.
The missed vertices are distinct by the triple bound. The $P$ neighbours
are distinct as well, since a common $p$ would give a connected triple
touching all $D$. Thus the simultaneous indexing is possible and their
number $o$ is at most three. For each $i$, every other exterior
neighbour of $p_i$, and every exterior neighbour of $O_i$, misses
$d_i$, by applying the short construction to the corresponding triple.
In particular the $O_i$ are independent.

No vertex $v$ with $t\ge2$ can have $s=3$. If $d$ is its missed vertex,
every exterior neighbour of $d$ avoids all of $N_P(v)$, since otherwise
$v$, that neighbour and their shared $p$ would cover $D$. All exterior
vertices touch $P$, and at most one vertex has a single $P$ neighbour
at the possible remaining $p$. This contradicts the three exterior
neighbours of $d$. Consequently every vertex with $t=2$ has $s=2$.

Let $e,g$ be the counts of vertices with $t=2,3$ respectively. Summing
the pair bound on $P$ gives $e+3g\le6$, while the twelve required
$P$ contacts give $o+2e+3g\ge12$. Thus $o\ge3g$. If $g>0$,
then $g=1,o=3,e=3$. The one vertex with $t=3$ misses $d_1,d_2,d_3$,
so it has $s=1$. All seven exterior vertices now have $t+s=4$,
hence have degree three in $C$, impossible at odd order. Thus $g=0$.
Every exterior vertex has degree three in $C$, its order is even, and
$6\le |C|=o+e\le9$. It remains to handle orders six and eight.

At order six the contact bound forces $o=0,e=6$. Each exterior vertex
touches two vertices of $D$. These two-element sets must intersect
pairwise, since otherwise two exterior vertices sharing a $P$ neighbour would
give a connected triple covering $D$. Pairwise intersecting edges on
four vertices either all have a common end or lie on a triangle
(as seen by fixing two distinct edges). A triangle misses one $d$
completely. A common end leaves just six incidences for the other three
$d$ vertices, which need nine. This excludes order six.

At order eight the two possibilities are $(o,e)=(2,6),(3,5)$. For
$k=1,2,3$ let $E^k$ be the exterior vertices with precisely the two
$P$ neighbours other than $p_k$. Each group has size at most two.

- If $o=2$, every group has size two. The vertex $d_1$ has no neighbour
  in $N_C(p_1)$, so at least three exterior neighbours must come from
  $O_2$ and the two vertices of $E^1$. All three see $d_1$.
  Symmetrically both vertices of $E^2$ see $d_2$. The three exterior
  neighbours of $O_2$ miss $d_2$ and exclude $O_1$, so they lie in
  $E^1\cup E^3$. Choose such a neighbour $x\in E^1$ and let $x'$ be
  the other vertex of $E^1$. Choose any $y\in E^2$. The disjoint sets
  $\{p_3,x,O_2,y\}$ and $\{p_1,p_2,O_1,x'\}$ are connected. In the
  first, $y$ supplies $d_2$ and $O_2$ supplies the other three. In
  the second, $x'$ supplies $d_1$ and $O_1$ supplies the other three.
- If $o=3$, write $d_4$ for the remaining $D$ vertex. Every vertex in
  $E^k$ sees exactly $d_k,d_4$, since it misses both $d$ vertices
  indexed by its two $P$ neighbours. Select $k$ with $|E^k|=2$, and
  let $i,j$ be the other indices. All three exterior neighbours of
  $O_j$ lie in $E^i\cup E^k$, as $O_j$ misses the other $O$ vertices
  and its neighbours miss $d_j$. At least one, $x$, lies in $E^k$.
  Let $x'$ be the other vertex of $E^k$. Take
  $\{p_i,O_i,x,O_j\}$ and $\{p_j,p_k,O_k,x'\}$. The first is
  connected through the edges $p_iO_i,p_i x,xO_j$ and sees $D$ at
  $O_i,O_j$. The second is connected through the triangle edge and
  sees $d_k$ at $x'$ and the other three vertices at $O_k$.

In both cases the sets meet distinct $P$ vertices, so adding singleton
$K$ gives all seven bags. The proof is independent of computation.

## What remains open

**Planar alternative.** Suppose $H=G-\{u,r,z\}$ is planar and $z$
misses a vertex of $Q$. In the long-path model the first bag has an
edge to $r$ at its $W$ endpoint. A missed $q$ need not touch that
path. Seven internally disjoint $u$–$z$ paths exist. Their first
vertices after $u$ exhaust $P\cup D$. Their disjoint suffixes after
those first vertices lie in the exterior, apart from the shared end
$z$. Absorbing arms into the $q$ bags supplies their contacts to $z$
but also uses vertices of the proposed second connected bag. The
path argument protects a rim with at most one vertex removed. It gives
no such guarantee after these independent arms have been deleted.
A sufficient repair for this construction is a simultaneous choice
of the arms and two disjoint, adjacent $P$-meeting bags in the
remaining graph, both touching $r$ and all the expanded $Q$ bags.
In the case where $z$ sees $P$, the short lemma also works as soon as
one can cover the missing $D$ contacts with a single additional
exterior vertex connected to the chosen pair.

The missing adjacency can occur for an actual planar deletion. Take
the icosahedral graph for $H$. Write $a_i,b_i$ for the two pentagonal
rings (indices modulo five), with cross edges $a_i b_i,a_i b_{i-1}$.
The poles $n,s$ see the $a$ and $b$ rings respectively. The opposite
faces $P=\{n,a_0,a_1\}$ and $Q=\{s,b_2,b_3\}$ are anticomplete.
Add $r$ adjacent to $H-P$, $z$ adjacent to $H-Q$,
the edge $rz$, and $u$ adjacent exactly to $P\cup Q\cup\{r\}$.
Then $D=Q\cup\{r\}$ and $z$ misses all $Q$. To check
seven-connectivity delete at most six vertices. If both $r,z$ survive,
they dominate $H$ and $u$ sees $r$. If neither survives, $H$ loses
at most four vertices and stays connected by its five-connectivity.
A surviving $u$ retains a cap neighbour. With exactly one of $r,z$
and no $u$, at most four vertices of $H$ were deleted. With just
$r$ surviving of $r,z$ and $u$ present, $r,u$ together dominate $H$.
With $z,u$ surviving and $r$ deleted, a surviving $P$ vertex joins
the two, and they dominate $H$. If all $P$ were deleted, at most two
additional vertices of $H$ were deleted. Some $q$ survives, and every
surviving $q$ has three neighbours outside $P\cup Q$, one of which
survives to join it to $z$. This example contains a $K_7$ minor. Take
the five singleton bags in $K$ together with
$\{a_0,a_1,a_2,b_4\}$, $\{n,z,a_3,b_0\}$. The first touches
$s,b_3$ through $b_4$ and $b_2$ through $a_2$. The second touches
$s$ through $b_0$ and $b_2,b_3$ through $a_3$. Both are connected,
meet $P$ and touch $r$.

**All four triangle-meeting models.** For $r\in D$ a five-bag model in
$J_r$ can be made spanning by adding the remaining connected components
to neighbouring bags. Each bag then contains at least one of the six
roots and exactly one bag contains two. Adjoining $u$ works. Adjoining
$r$ works if $r$ touches all five bags of this same model. A bag meeting
$P$ alone among the roots does not receive that contact from its root.
For different deleted $r$ the models need not keep any common exterior
vertex in the same bag. A sufficient simultaneous repair is a pair of
disjoint connected $P$-meeting sets in $M$ both touching all of $D$.
The earlier unaudited oriented construction obtains two parts touching three
prescribed vertices of $D$ in the non-apex case. Intersecting such
parts from different choices may disconnect them and discard their
contacts. [Earlier oriented construction](hc7_split_clique_construction_working.md)

In the six-path construction, fixing one packing leaves
six specific cross-contacts to check. Lo's unrooted $K_6^-$ in
$J_r$ does not place its bags at those path ends. The rooted structure
theorem of Kawarabayashi and Simon requires a pointed frame at its four
specified roots, and its application to a rooted $K_4^-$ gives a
$K_6^-$ conclusion. Neither output establishes the six contacts in
one packing. The exterior may have sparse bipartite regions and the
packing puts no density bound on its five ends. The audited
common-neighbour cycle theorem applies if four specific roots have
an exterior cycle of common neighbours. In fact the pair bound on $P$
above allows at most two common exterior neighbours of even the two
$P$ roots in a surviving host.
[Lo, Theorem 1.3](https://arxiv.org/html/2603.27973v1) ·
[Kawarabayashi–Simon, Theorem 10 and Section 4](https://arxiv.org/html/2611.12172v1) ·
[Common-neighbour cycle theorem](../results/hc7_split_clique_common_neighbour_cycles.md)

A counterexample to the unrestricted implication would, by the first
proposition, disprove Kawarabayashi and Toft’s two-apex conjecture.
The two outstanding constructions above leave that possibility open.
The proofs are independent of the sampling count reported in the brief.
[Kawarabayashi and Toft, Conjecture 4](https://www.academia.edu/106665812/Any_7_Chromatic_Graphs_Has_K_7_Or_K_4_4_As_A_Minor)
