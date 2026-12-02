# Edge locks across quotient colourings and two nonadjacent roots

**Status. Unaudited working draft, 2 December 2026.** The proofs below close
the bipartite case outside two roots' common neighbourhood, give a
recolouring theorem with prescribed vertices held fixed, and force variation
of contraction colour classes at a degree-seven vertex. The full singleton
case and Hadwiger's conjecture for seven remain open. No finite sampling or
historical priority claim is used in the proofs.

All graphs are finite and simple. A colouring may leave colour names unused.
Write `G-e` for edge deletion, `G/xy` for simple contraction and
`G−{x,y}` for vertex deletion. In applications, $G$ is seven-connected,
seven-chromatic, $K_7$-minor-free and every proper minor is six-colourable.
The independent results below state their own hypotheses.

## 1. An exact edge test

**Proposition.** For an edge $e=xy$ and $k\ge2$, call a $k$-colouring
of $G/xy$ *unlocked* if, after pulling it back to $G-e$ with common
endpoint colour $a$, some $(a,b)$-component contains $x$ and misses $y$.
Such a colouring exists exactly when some proper $k$-colouring of $G$
makes $e$ a bridge of the subgraph induced by the two endpoint colours.

**Proof.** Switch $a,b$ on the component of $x$ in $G-e$. The endpoints
now differ, so restoring $e$ gives a proper colouring. The vertex set
and edges of the two-colour subgraph in $G-e$ are unchanged by the
switch, so $e$ is a bridge after restoration. Conversely, delete the
bridge and switch the component of $x$. The endpoints now agree and give
the required quotient colouring. This proves both directions for the
specified edge. ∎

In a minimum host every six-colouring of $G-e$ assigns equal colours to
$x,y$. Each of the other five colours gives an $x$–$y$ path with their
common colour, in every such colouring. A move avoiding both endpoints
descends to the quotient when made on a whole component there. Moving
within the space of quotient colourings changes the exterior pole class
only when the new colouring changes its membership. Even connectivity of
the entire quotient colouring space would not produce a proper colouring
of $G$. The unequal-endpoint states belong to the larger edge-deletion
problem, and their existence is precisely what criticality forbids.

## 2. Recolouring with prescribed vertices held fixed

**Theorem.** Let $k\ge2$. From every proper $k$-colouring of a
$(2k-3)$-degenerate graph with an edge, a sequence of proper single-vertex
recolourings reaches a colouring in which a vertex $u$ has exactly one
neighbour $v$ of some colour. In particular $uv$ is unlocked. The
degeneracy bound is sharp.

The following version determines where the changes and the witness can
occur. Fix $A\subseteq V(F)$ and a proper initial $k$-colouring of $F$.
Suppose $F-A$ has an edge, at most $k-2$ colours appear on $A$, and
in every induced $H=F[A\cup W]$ with $H[W]$ containing an edge there is
a vertex $z\in W$ with
\[
                   d_H(z)+|N_H(z)\cap A|\le 2k-3.                 \tag{1}
\]
Then all moves can avoid $A$, both $u,v$ can be chosen outside $A$,
and uniqueness holds in the whole final graph. For $A=\varnothing$ the
first theorem follows, including $k=2$.

**Proof.** Suppose that the component of the initial colouring under
single-vertex moves fixing $A$ has no such witness. In any state, a colour
occurring exactly once on $N_H(z)$ has its representative in $A$, for
otherwise $z$ already witnesses the conclusion. If $s$ distinct colours
occur on that neighbourhood, $2s\le d_H(z)+|N_H(z)\cap A|$. Thus at least
two colours, including the current one, are available at a vertex $z$
chosen by (1).

Delete $z$. Every single-vertex move downstairs fixing $A$ lifts from
any reached representative upstairs. The only obstruction is that a
neighbour is about to take the colour of $z$. First give $z$ its other
available colour, then make the desired move. Consequently the projection
contains the whole downstairs component. A downstairs witness $u,v$ in
that component lifts too. Only $z$ can spoil uniqueness at $u$, and then
changing $z$ away from the colour of $v$ restores it. Thus absence of a
witness persists in a whole component after deleting $z$.

As long as an edge outside $A$ survives the deletion, the hypotheses
persist and the number of outside vertices decreases. At the last step
all outside edges are incident with $z$, so these edges form a nonempty
star. If the centre uses a colour absent on $A$, each leaf already sees
that colour only at the centre. Otherwise choose two colours absent on
$A$, move every leaf of the first colour to the second, and give the
centre the first. The leaves are independent and have no other outside
neighbours. Either construction gives a witness, a contradiction. A
bichromatic edge with a degree-one endpoint is a bridge. For sharpness,
take the complete $k$-partite graph with two vertices in each part. Its
degree and degeneracy are $2k-2$, every $k$-colouring gives each part
its own colour, and each two-colour subgraph is a four-cycle. ∎

**Corollary.** In every six-colourable $K_7$-minor-free graph, for every
initial six-colouring and every prescribed set $A$ of at most two vertices
with an edge outside $A$, an unlocked edge can be exposed outside $A$
while keeping all colours on $A$ fixed. This also holds for three
prescribed vertices spanning an edge. In particular, among nonedgeless
$K_7$-minor-free graphs, six-colourability is equivalent to the existence
of an unlocked edge somewhere in the graph.

**Proof.** Put $w=|W|$, $r=|A|$, $m_A=|E(F[A])|$. The sum of the
left side of (1) over $W$ is $2(|E(H)|-m_A)$. For $|H|\ge7$ this is
at most $10w+10r-30-2m_A$, strictly below $10w$ in the stated cases,
by Mader's bound. For $|H|\le6$ each summand is at most $5+3=8$.
Apply the theorem with $k=6$. The reverse implication follows from
Proposition 1. ∎ [Mader's bound as stated by Albar and Gonçalves, Theorem 1](https://arxiv.org/pdf/1304.5468)

**Application to a defect.** For every edge $xy$ of the hypothetical
host, start with *any* six-colouring of $G-xy$ and fix $A=\{x,y\}$.
There are edges outside $A$ by seven-connectivity. We can expose another
edge $uv$ disjoint from $xy$ by single-vertex moves fixing $x,y$.
In $G-xy-uv$ we can then recolour $u$ to the colour of $v$. This creates
a second monochromatic edge while the first persists. Even when the
common colour on $x,y$ belongs to the endpoint pair at $uv$, a leaf edge
with both ends outside $\{x,y\}$ belongs to no simple bichromatic
$x$–$y$ path in the state before the last change. This gives the exact
failure of using that edge to transfer the first defect. The edge
guaranteed in $G-xy$ need not satisfy a degree or codegree prescription
in $G$.

## 3. Two quotient classes at a degree-seven vertex

**Theorem for arbitrary degree.** Fix a vertex $x$ of the hypothetical
host and put $H=G-x$, $X=N(x)$. Call $y\in X$ fixed if the vertex set
of the pole colour class is the same in every six-colouring of $G/xy$.
Write $B_y$ for that class in $H$, with $y$ representing the pole.
For any six fixed neighbours, two of them cannot occur simultaneously
as singleton colour representatives on $X$ in any six-colouring of $H$.
The incompatible pair may depend on the six chosen neighbours.

**Proof.** Every six-colouring of $H$ uses all six colours on $X$. Whenever
$y$ is the only representative of its colour on $X$, giving $x$ its
colour gives a quotient colouring. Conversely, restriction of a quotient
colouring gives exactly such a singleton at $y$. At least one exists
for each $y$ by proper-minor colourability.

Suppose fixed $s,t$ occur simultaneously as singletons in one colouring.
Then $B_s,B_t$ are disjoint independent sets. In $H[B_s\cup B_t]$,
the component of $s$ must contain $t$. Switching it otherwise vacates
the old colour of $s$ on $X$, allowing $x$ to take it. Any other
component misses $X$, and switching it keeps both colours singleton on
$X$ while changing the class of $s$, contrary to fixedness. Thus
$H[B_s\cup B_t]$ is connected. This conclusion is about two specified
vertex sets in $G$ and can be combined for pairs realized in different
colourings.

If all fifteen pairs on six fixed neighbours were realizable, their
classes would therefore be disjoint and every two would induce a
connected graph. Put $U$ equal to their union. Summing
$|B_s|+|B_t|-1$ over the fifteen pairs counts distinct edges and gives
at least $5|U|-15$ edges on $U$. The six edges from $x$ to the six
representatives give at least $5(|U|+1)-14$ edges on $U\cup\{x\}$.
Mader's bound forces a $K_7$ minor in this original subgraph. ∎

**Degree-seven consequence.** At every degree-seven vertex $x$, at
least two different incident edges have different pole colour classes
in two quotient colourings, disregarding colour names.

**Proof.** There is no five-clique in $X$. With $x$ it would give a
six-clique, whose exterior is connected by seven-connectivity and
touches every clique vertex by minimum degree. These are seven bags.
In a six-colouring of $H$ there is exactly one repeated pair on $X$.
Every nonedge $uv$ of $X$ occurs as that pair. Contract $\{x,u,v\}$,
six-colour the proper minor and pull its colouring back to $H$.
This is proper since $u,v$ are nonadjacent. For any two prescribed
neighbours there is a nonedge among the other five. Its contraction
gives the two prescribed neighbours as simultaneous singletons. The
theorem therefore permits at most five fixed neighbours. ∎

At degrees eight and nine the arbitrary-degree theorem still applies.
For example, if deleting any two neighbours from $X$ leaves an
independent set of size $d(x)-5$, contracting such a set together
with $x$ makes all five remaining neighbours singleton. Then at least
$d(x)-5$ neighbours vary. Without this extra hypothesis, contraction
of just a pair need not prescribe the other five classes. Variation
asserted here need not be realized in one Kempe component of a quotient.

**Sparse-edge refinement.** At least two of the varying edges at $x$ have
codegree at most four, and their vertex deletions are six-chromatic.

**Proof.** In the complement of $G[X]$ every nonisolated vertex has
degree at least two and at most one vertex is isolated. This is the
degree-seven neighbourhood result under precisely the host hypotheses
above. Thus at most one incident edge has codegree exceeding four, and its
other end $p$, if present, is complete to the rest of $X$. To violate
the refinement there must be exactly two varying ends, $p$ and one other.
Let $Y$ be the five fixed neighbours. [Degree-seven neighbourhood, subsection on the nonisolated complement](../results/hc7_degree7_aligned_near_k7_model.md#the-nonisolated-complement-is-two-connected) · [Audit of that input](../results/hc7_degree7_aligned_near_k7_model_audit.md)

Give the five disjoint blocks their five separate colours in their
union. By the arbitrary-degree proof the five roots have all ten
pairwise two-colour links in this same graph. The
graph of missing adjacencies on $Y$ is triangle-free. An independent
triple in $X$ could be contracted with $x$ and pulled back to $H$,
giving at most five colours on $X$. Mantel's theorem now bounds the
number of missing adjacencies on $Y$ by six. By Kriesell–Mohr's Theorem 7 these links
give a minor of that graph rooted at the five specified vertices. The
literal edges on $Y$ supply the other adjacencies, giving a rooted
$K_5$ in the fixed blocks. Neither $x$ nor $p$ is in a block, since
$B_s\cap X=\{s\}$. Both see every root in $Y$ and see each other.
Their singleton bags complete $K_7$. [Kriesell–Mohr, Definition 1 and Theorem 7](https://arxiv.org/pdf/1911.09998)

Finally, if $G-\{x,y\}$ had a five-colouring, a colour would be absent
on the at most four common neighbours. Move the neighbours of $x$ of
that colour to a fresh sixth colour. None sees $y$. Colour $x$ with
the vacated colour and $y$ with the sixth. This contradiction gives the
claim and makes the exterior pole class nonempty in every quotient
colouring at these edges. ∎

## 4. The bipartite case outside two roots' common neighbourhood

**Theorem.** Let $a,b$ be distinct nonadjacent vertices of any finite
simple graph $G$. Put $D=N(a)\cap N(b)$ and $L=G-D$. If $L$ is
bipartite, then $G$ is six-colourable or contains a $K_7$ minor.
There is no restriction on the number, order or attachment patterns
of components missing the roots.

The previously proved cases require a path between the roots in $L$
or singleton components away from the roots. The new issue is a
nonsingleton component touching neither. We use the proved cases of
Hadwiger through order six. [Previous two-root theorem](../results/hc7_two_root_independent_omissions.md) · [Robertson, Seymour and Thomas](https://doi.org/10.1007/BF01202354)

**Proof.** If $D$ is four-colourable, use two fresh colours on $L$.
Otherwise $D$ contains a $K_5$ minor. If $a,b$ are connected in $L$,
split an $a$–$b$ path at an edge. The two pieces containing the roots
touch each other and all five bags in $D$.

Assume the roots lie in different components. Each component $C$ of
$L-\{a,b\}$ touches at most one root. Put $B(C)=N(C)\cap D$.
Keep every component touching a root. For the components touching
neither, choose a bipartition and use the following rule.

- Keep $C$ if $|B(C)|\ge6$.
- For $|B(C)|=5$, keep $C$ precisely when each side contains a
  vertex adjacent to every vertex of $B(C)$.
- Discard all other components touching neither root.

Delete the roots and the discarded components. Contract each kept $C$
to a single vertex $t_C$ to form $F$. These vertices are independent
and $N_F(t_C)=B(C)$. If $F$ has a five-colouring, retain it on $D$.
On a kept component use the hub colour on one side and 6 on the other.
When $C$ touches a root use the hub colour on the side containing its
neighbours. They are on one side because $L$ with that root is bipartite.
For a discarded component there is a side on which each vertex has at
most four neighbours in $D$. Give each vertex on that side a missing
colour from the five-palette independently and give the other side 6.
These components touch neither root. Giving both roots 6 completes the
lift in the original graph.

Otherwise $F$ has a $K_6$ model. A bag disjoint from $D$ is a singleton
hub, and at most one such bag occurs. Lift every used hub to its entire
connected preimage. The lifts are disjoint and retain every model edge.
If all six bags meet $D$, append $\{a\}$. If the exceptional bag is
$t_C$ for a component touching a root, append that root. The other
five bags each meet $D$ and the appended root touches $C$.

It remains that $C$ touches neither root. Each of the five other bags
contains a vertex of $B=B(C)$, because each touched $t_C$ in $F$.
For $|B|\ge6$, if some $d\in B$ lies outside the five bags, use those
five together with $\{a,d\},\{b\}$. Otherwise one of the five bags
contains two vertices $d,e\in B$. **Discard that entire bag.** Keep the
other four and add
\[
                      \{a,d\},\qquad \{b,e\},\qquad C .
\]
The new bags are connected and disjoint. The first two touch through
$ae$, and each touches $C$ through its chosen boundary vertex.
All four retained bags meet $B$, so each touches $a,b$ and $C$.
This accounts for all 21 adjacencies.

For a kept component with $|B|=5$, choose vertices $p,q$ on opposite
sides, each complete to $B$. Split a $p$–$q$ path in $C$ at an edge.
The two pieces touch each other, are disjoint from the five lifted bags,
and each touches all five through $B$. This exhausts the kept
components and proves the theorem. ∎

**Extension allowing odd cycles.** In a seven-connected $G$ keep
$a,b,D,L$ as above. It suffices that there be a set
$Z\subseteq V(L)-\{a,b\}$ for which $L-Z$ is bipartite and an ordering
of $Z$ in which each vertex has at most three neighbours in $D$ and
earlier vertices of $Z$ combined.

**Proof.** If $D$ is four-colourable, use two fresh colours on $L-Z$
and restore $Z$ greedily from the four old colours. Otherwise use the
$K_5$ in $D$ when the roots are joined in the original $L$. If they
are separated, keep and contract **all** components $C$ as in the
previous proof. For any root-free $C$, the set $B(C)$ separates
$C$ from the roots in $G$. Thus $|B(C)|\ge7$, and the preceding
$K_6$-model extraction applies without any bipartition of $C$.
In the five-colouring outcome, write $h_C$ for the hub colour. Give
$C-Z$ colours $h_C,6$, putting all neighbours of its attached root on
the $h_C$ side in each component. This orientation exists by
bipartiteness of $L-Z$ including the root. Give both roots 6. Restore
each $z\in C\cap Z$ in the stated order from the four colours in
$\{1,\ldots,5\}-\{h_C\}$. Previously coloured neighbours outside $D\cup Z$
use only $h_C,6$, and at most three forbidden colours come from $D$
and earlier vertices of $Z$. This colours all original vertices. ∎

**Consequence across all colourings.** In a hypothetical host, for *every*
nonedge $ab$ there is a single odd cycle in $L$, chosen independently
of any colouring. For every two independent omissions
$S\subseteq V(G-\{a,b\})-N(a)$ and
$T\subseteq V(G-\{a,b\})-N(b)$, this cycle has a vertex outside
$\{a,b\}\cup S\cup T$. Indeed the latter union is bipartite with sides
$\{a\}\cup S$ and $\{b\}\cup(T-S)$. This applies to omissions taken
from different one-root extensions, and to the actual two deficient
singletons of a spanning model. In seven-connected hosts an odd-cycle
transversal of the ordered kind just proved is also impossible. These
statements quantify over all minimum degrees in the question.

## 5. Pair-deletion density without a shore-rank assumption

**Proposition.** In a hypothetical host of minimum degree at least eight,
apart from a pairwise-intersecting family of pairs $\{u,v\}$, every
$J=G-\{u,v\}$ contains a $K_7^-$ minor. At minimum degree nine the
exceptional family is empty and *any* five prescribed vertices in every
$J$ root a $K_5$ minor. In particular, at degree nine every edge has
codegree at most four, every two-vertex deletion is six-chromatic,
and every pair of codegree at least five gives singleton deficient
shores at that very pair.

**Proof.** Write $j=|J|$, $i=1$ for an adjacent pair and $i=0$
otherwise. Put $s(w)=d_G(w)-8$ and $S=\sum_{w\in V(G)}s(w)$.
Exact subtraction gives
\[
             e(J)=4j-8+S/2-s(u)-s(v)+i .
\]
Thus a pair below $4j-8$ uses strictly more than half the nonnegative
total surplus at its two ends. Two such pairs cannot be disjoint.
Each $J$ is five-connected. Also $4|G|\le e(G)\le5|G|-15$ gives
$|G|\ge15$, so $J$ cannot be the order-eight exceptional graph of the
five-connected equality theorem. Apply that theorem to every pair
meeting its density threshold. [Five-connected equality theorem](../paper/k7minus-six-colour/fiveconnected.tex)

At minimum degree nine there is a stronger count that uses the upper
bound on the edges of the *whole host*:
\[
   e(J)=\sum_{w\in V(J)}d_G(w)-e(G)+i
        \ \ge\ 9j-(5(j+2)-15)+i=4j+5+i .
\]
Here edges inside $J$ contribute twice to the sum of degrees, and edges
from $J$ to the pair contribute once. Dvořák's Theorem 2 applies to
every choice of five roots in this five-connected $J$, since it requires
only $4j-10$ edges. With five common neighbours as roots, append the two
poles. An adjacent pair gives $K_7$, so every adjacent pair has codegree
at most four and the recolouring in Section 3 applies to it. For a
nonadjacent pair, any five-colouring of the deletion would leave a fresh
common colour for the two roots. If there are five common neighbours,
all five rooted bags touch both poles. Grow the bags in the
connected $J$ by successively absorbing adjacent unused vertices to get
a spanning model with these singleton poles. ∎
[Dvořák, Theorem 2](https://arxiv.org/html/2609.13818v1#S1) ·
[Previous rank-dependent codegree result](../results/hc7_edge_shore_codegree_density.md)

At degree nine the six-chromatic deletion forces a nonempty exterior
pole class for *every edge*. In every quotient colouring at such an edge,
all five split-end paths must still exist. Four or fewer common neighbours
leave at least one path whose internal vertices cannot be replaced by one
common neighbour. Five-connected rooted density can place prescribed
vertices in distinct bags, but it does not assign the additional
neighbours of both ends to those same bags.

**A separation forced by a short Kempe path.** Let $xy$ be an edge of
codegree exactly four in the hypothetical host, let $D$ be its four
common neighbours, and fix *any* quotient colouring. Write $\alpha$ for
the pole colour. Choose any other colour $\beta$ absent from $D$. For
every simple $(\alpha,\beta)$-path $P$ joining the split ends in $G-xy$
and every internal vertex $z$ of $P$, put $W=V(P)-\{z\}$,
$F=G-W$, and $T=D\cup\{z\}$. If $e(F)\ge4|F|-10$, there is a
separation $(A,B)$ of $F$ with $T\subseteq A$, $|A\cap B|\le4$ and
\[
                  e(F[B])-e(F[A\cap B])>4|B\setminus A| .                 \tag{2}
\]
At minimum degree nine the density hypothesis holds for every such
path of length at most six.

**Proof.** The universal lock gives a path for each such $\beta$.
No vertex of $D$ has either colour. Removing $z$ splits the path into
two nonempty connected pieces containing $x,y$ respectively. In the
original graph $xy$ joins the pieces. Each vertex of $D$ touches both
pieces at their ends and $z$ touches both at its path neighbours.
Consequently *any* $T$-rooted $K_5$ in $F$ completes the two pieces to
a $K_7$ with all contacts present simultaneously. By Dvořák's Theorem 3,
a five-rooted graph meeting the edge threshold has such a minor if
every separation of order below five with all roots on the first side
is 4-light. Its negation is exactly (2).

For the last assertion let $t=|W|$ be the number of edges of $P$. The
original $G[W]$ is connected through $xy$, so $e(G[W])\ge t-1$.
The outside-degree identity gives
\[
 e(F)=\sum_{w\in F}d_G(w)-e(G)+e(G[W])
       \ge 4|F|+14-4t .
\]
For $t\le6$ this is at least $4|F|-10$. ∎
[Dvořák, root separations, 4-lightness and Theorem 3](https://arxiv.org/html/2609.13818v1#S2)

Equivalently, some connected, root-free component $Q$ on the far side
has $|N_F(Q)|\le4$ and more than $4|Q|$ edges inside $Q$ or from $Q$
to its boundary in $F$. Indeed, the left and right sides of (2) add
over components of $B\setminus A$. Seven-connectivity forces
$|N_G(Q)\cap W|\ge7-|N_F(Q)|$ since the five roots cannot all be in
that boundary. This gives attachments to $W$, without allocating them
to five disjoint bags.

**Several paths in one quotient colouring.** More generally, let $xy$
have codegree $c\le4$, with common-neighbour set $D$. Fix any quotient
colouring, and choose $5-c$ distinct colours absent from $D$ and different
from the pole colour $\alpha$. For each chosen colour take a simple
alternating $x$–$y$ path in the split graph. If $h$ exterior vertices of
colour $\alpha$ occur in their union, there are disjoint connected bags
$U,\{y\}$ with $x\in U$, and five distinct vertices outside the bags
adjacent to both, such that $|U\cup\{y\}|\le2+2h$. In a hypothetical
host of minimum degree nine, if $h\le2$ the remaining graph has a
separation satisfying (2) with these five vertices as roots.
In particular this applies at *every* edge and for *every* quotient
colouring with at most two exterior vertices of the pole colour.

**Proof.** Reserve the last neighbour of $y$ on each path. The reserved
vertices have different colours, hence are distinct, and none belongs to
$D$. No chosen path has length two, since the internal vertex of such a
path would be in $D$. Delete the reserved last vertex and $y$ from each
path. The resulting prefixes all start at $x$ and end at a pole-coloured
neighbour of the corresponding reserved vertex. No prefix uses any
reserved vertex. For its own path this is simplicity, and for the others
it follows from their different non-pole colours. The prefixes also
avoid $D$.

On the $h+1$ pole-coloured vertices of the prefixes, join two when they
occur consecutively among pole-coloured vertices of a prefix. This
auxiliary graph is connected. For every edge of a spanning tree take
one actual intervening vertex witnessing it. The $h+1$ pole-coloured
vertices and these at most $h$ intervening vertices give a connected
bag $U$ in the original graph. The edge $xy$ joins $U$ to $\{y\}$.
The $c$ vertices of $D$ and the $5-c$ reserved neighbours each see both
bags, and all five lie outside both. Put $W=U\cup\{y\}$. For $h\le2$
we have $|W|\le6$ and $G[W]$ connected. The preceding density and
rooted-minor argument gives (2). ∎

**Mixing paths from different quotient classes.** For the same edge take
any finite family of these alternating paths, allowing different quotient
colourings and different non-pole colours missing on $D$. On each path,
reserve its *first* internal vertex adjacent to $y$, shortcutting directly
from there to $y$. Up to this vertex the path avoids $D$, and the
reserved neighbour has the non-pole colour because vertices of the
exterior pole class miss $y$. Form an auxiliary graph by pooling the
two-step edges between successive pole-coloured vertices on the prefixes
strictly before the reserved neighbours. The vertices of this graph are
actual vertices of $G$ and $x$ is common to all prefixes. If a tree in it
containing $x$ and at most $h$ other vertices sees at least $5-c$
distinct reserved neighbours by original edges, the same two bags and
five roots exist with $|W|\le2+2h$.

Indeed, every intervening vertex witnessing a tree edge avoids $N(y)$,
as does every non-$x$ tree vertex, so none can consume a neighbour
reserved by *another* colouring. None lies in $D$. Realize each tree
edge by one such witness and take the union for $U$, with the tree
vertices included. Reuse within this single connected bag is harmless.
Choose $5-c$ distinct reserved neighbours touched by the tree. They and
$D$ give precisely the five required common contacts outside
$U\cup\{y\}$. This argument combines actual paths and edges without
splicing colour assignments. At degree nine, every such choice with
$h\le2$ forces the dense separated side (2).

The tree keeps simultaneous ownership even when paths share pole-coloured
vertices. The unresolved step is to choose a class and tree for which
the five-root remainder has no dense separated side, or to use such a
side for the missing contacts. Seven-connectivity concerns $G$ and
does not by itself survive deletion of the tree and the other pole.

## 6. Double-apex graphs and the choice of edge

**Proposition.** Suppose $P=F-\{s,t\}$ is planar. Every edge incident
with an apex is unlocked for six colours. A planar-part edge $xy$ is
unlocked if either endpoint misses an apex, or if $xy$ is unlocked for
four colours in $P$. For $F=P\vee K_2$, a planar-part edge is
six-locked in $F$ exactly when it is four-locked in $P$ (universal
locking means that no quotient colouring unlocks it).

**Proof.** Four-colour $P$ and give the two apices separate fresh
colours. Any edge at an apex is a bichromatic bridge, since that
apex is the sole vertex of its colour. For a planar edge, four-colour
the planar contraction $P/xy$ and again give the apices fresh colours.
A split endpoint missing an apex is isolated in its pair of colours
with that apex. An unlocked planar quotient colouring also keeps its
unlocked old-colour pair when two fresh apex colours are added. In the
full join every quotient colouring uses separate apex colours absent
throughout $P/xy$. Each apex itself supplies a two-edge path between
the split ends, and all three other pairs are decided entirely in $P$.
This proves the equivalence. ∎

**An eligible edge at each planar degree-five vertex in a full join.**
Let $P$ be a five-connected plane triangulation, $p$ a degree-five
vertex, and $F=P\vee K_2$. In every four-colouring of $P$ with two
fresh apex colours, some incident edge $pr$ is unlocked, has
$d_F(p)=7$, codegree four and $\chi(F-\{p,r\})=6$.

**Proof.** The five cyclic neighbours use the three colours different
from the colour of $p$. Each occurs at most twice on their five-cycle,
so one occurs exactly once. Take its representative $r$. The bridge
test applies at $p$. The two facial triangles are the only triangles
on $pr$, as a separating triangle contradicts five-connectivity.
Euler's formula gives at least $12+\max(0,d_P(r)-6)$ vertices of
degree five, and $|N_P[p]\cup N_P[r]|=d_P(r)+3$. Some degree-five
vertex outside this union retains its entire odd wheel after the two
deletions. That wheel needs four colours, and the apices two more.
In particular, in any one such colouring at least half the number
of degree-five vertices give distinct eligible edges, hence at least
six distinct edges do. Each edge has its own quotient witness. ∎

The Wave 1B report counts 10,000 eligible hosts and 20,000 unlocked
tested edges, split evenly between codegrees two and four. This is a
reported finite sample. The prescribed-edge proposition explains planar
edges missing an apex contact. The existential results in Sections 2
and 6 do not settle every prescribed codegree-four edge. Tilley's
planar edge test is the four-colour precursor. His Section 7 found
locked edges in four-connected triangulations, and none in the
five-connected triangulations tested through order 24. His Theorem A2
concerns the existence of some unlocked edge in a four-colourable
triangulation. [Tilley, *Kempe-Locking Configurations*](https://www.mdpi.com/2227-7390/6/12/309)

## 7. Literature, barriers and remaining obligation

**Reconfiguration inputs.** Mohar's Corollary 4.5 treats planar graphs
with a palette larger than their chromatic number. Meyniel's planar five-colour theorem and
Las Vergnas–Meyniel's $K_5$-minor-free five-colour theorem concern a
whole space of proper colourings. The proposed minor-free generalization
uses $t$ colours for $K_t$ exclusion. Bonamy, Heinrich,
Legrand-Duchesne and Narboni disprove the general conjecture at large
$t$. Neither the original conjecture at $t=7$ nor the asymptotic
counterexamples give a six-colour theorem for $G/xy$. A frozen colouring
in that literature has *every entire pair of classes* connected.
An $x$–$y$ path for each of five pairs does not give this hypothesis.
[Mohar, Corollary 4.5](https://www.sfu.ca/~mohar/Reprints/2006/BM06_GTP06_Bondy_KempeEquivalence.pdf) ·
[Meyniel](https://doi.org/10.1016/0095-8956(78)90042-4) ·
[Las Vergnas–Meyniel](https://doi.org/10.1016/S0095-8956(81)80014-7) ·
[Bonamy et al., Theorem 1.3](https://arxiv.org/pdf/2103.10684)

Bonamy, Bousquet, Feghali and Johnson treat regular graphs with the
degree as palette size. Cranston–Mahmoud study list assignments with
degree bounds. Dvořák–Feghali study single-vertex reconfiguration for
ten colours on planar graphs. Norin–Postle give asymptotic bounds on
minor-free list colouring. None supplies missing boundary colours
in a nonregular six-colour quotient. The proof in Section 2 claims
reachability of one type of edge from each state, without assuming all
states are connected. [Regular-graph theorem](https://arxiv.org/abs/1510.06964) ·
[List-colouring results](https://arxiv.org/abs/2112.07439) ·
[Planar single-vertex theorem](https://arxiv.org/abs/2002.05383) ·
[Norin–Postle](https://arxiv.org/abs/2004.10367)

**The specified sparse edge.** Albar–Gonçalves give an edge $xy$ with
$d(x)\le9$ and codegree at most four. The last recolouring of Section 3
shows $\chi(G-\{x,y\})=6$. Kawarabayashi–Pedersen–Toft's double-critical
theorem would apply if every adjacent pair deletion were five-chromatic.
Here the sparse pair already has a six-chromatic deletion. For every
feasible exterior pole class $S$, the five-chromatic remainder
$G-(S\cup\{x,y\})$ has connected complement by the stable-set join
reduction. Moving to another $S$ changes the domain of the five-colouring
and the available vertices for the five bags. Section 3 synchronizes
bags when classes are fixed at several *different* edges. Once the
classes vary, the same common subgraph is no longer available.
[Albar–Gonçalves, Theorem 4](https://arxiv.org/pdf/1304.5468) ·
[Double-critical theorem](https://arxiv.org/abs/0810.3133) ·
[Stable-set join reduction](../results/hc7_stable_set_join_reduction.md)

**Checks against the four barriers.**

| Construction | Test of the deduction |
| --- | --- |
| [Fixed edge class](../barriers/hc7_fixed_edge_colour_class.md) | Its five persistent paths at one $S$ coexist with a different unlocked $S$. The bridge criterion quantifies over all $S$. The frozen sets combined for the density argument in Section 3 must be fixed in every quotient colouring of each specified edge. |
| [Two-root minimum](../barriers/hc7_two_root_kempe_minimum.md) | Its two-exchange extension has different root colours. The proof in Section 4 starts from the graph outside the common neighbourhood. It uses neither a minimum marked-neighbour count nor the existence of a common root colour in that example. |
| [Prescribed pivot](../barriers/hc7_edge_shore_prescribed_pivot.md) | Its larger and smaller exterior classes illustrate that membership variation need not supply either prescribed pair of singleton bags. Section 3 extracts the five rooted bags only under a simultaneous fixed-block hypothesis and checks the two vertices outside them. |
| [Dense singleton core](../barriers/hc7_dense_singleton_core.md) | Its core already contains $K_7^-$, with a five-cut, while the host is six-colourable. Section 4 needs a $K_6$ in the compressed graph only when its five-colouring lift fails. Its last bag exchange uses actual vertices in the boundary of the exceptional component. |

**First remaining step.** For singleton shores $a,b$, the two
one-root extensions yield independent omitted classes $S,T$.
A four-colouring of $G-\{a,b\}-(S\cup T)$ would lift with distinct
root colours, but the remaining graph is five-chromatic in a
counterexample. The odd cycle forced in Section 4 now meets the
vertices left over by every choice of $S,T$. Its existence does not
give a path outside the five retained bags or a colouring of that
five-chromatic graph with four colours. Contracting an arbitrary
component with an odd cycle to a hub loses the two-colour lift:
a hub colour and the fresh sixth colour cannot colour that cycle.
The ordered deletion hypothesis in Section 4 repairs this when
the additional vertices have the stated palette available.

Even in the degree-nine case of Section 5, the five remaining bags in
a spanning model of $G$ touch both shores, but an interior path in a
second model can use vertices of those same bags. At a sparse edge the
five bichromatic paths can likewise share vertices of the pole class.
The bipartite scheme theorem requires paths for distinct target edges
with the prescribed intersection rules. Five paths for the same two
terminals, or paths taken from incompatible colourings, do not supply
that scheme. The minimal missing construction is an unlock at an
original edge in a quotient state, a joint extension at the actual
singleton roots, or a simultaneous allocation of all seven original
bags. No induction assumes criticality of a quotient. [Spanning-shore theorem](../results/hc7_spanning_deficient_shores.md) ·
[Pair-deletion density bounds](../results/hc7_edge_shore_codegree_density.md) ·
[Five-connected equality theorem](../paper/k7minus-six-colour/fiveconnected.tex) ·
[Rooted bipartite scheme theorem](../results/bipartite_contractibility_via_matroid_reduction.md)
