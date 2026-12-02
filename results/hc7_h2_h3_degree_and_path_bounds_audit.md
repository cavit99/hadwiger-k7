# Independent reconstruction audit of the exact H₂ and H₃ arguments

**Verdict: GREEN.** Separate internal mathematical audit.

- [Audited source](hc7_h2_h3_degree_and_path_bounds.md) (promoted byte-identically from Git revision
  `3ba3d93094ca65ac82d5c3535da7ac7f42f51ce6` (`3ba3d93`)).
- Whole-file SHA-256
  `447a19fc5f7abb681b87643e1796a49ec7072509651f2329c7c568f8f6eee3ae`.
  The working copy and the Git blob give the same hash.
- **Overall verdict: GREEN** for the stated local results under the finite,
  simple, seven-connected, seven-chromatic, proper-minor and exact-neighbourhood
  hypotheses in the source. The rooted-model citation omits a connectivity
  check, supplied below from those hypotheses. Both neighbourhood exclusions
  remain open.

| Claim | Source lines | Verdict |
|---|---:|---|
| Boundary colouring, paths and rooted five-bag input | 7–9 | GREEN |
| Path lemma | 21–23 | GREEN |
| Theorem 1, including degree-nine equality | 13–38 | GREEN |
| Contracted graph and H₂ degree corollary | 39–45 | GREEN |
| Theorem 2 and order on a common path | 49–65 | GREEN |
| Theorem 3, both neighbourhoods and the reflection | 69–78 | GREEN |
| Both four-root facts and Theorem 4 | 80–94 | GREEN |
| Repeated pair `34` and 27-vertex comparisons | 96–100 | GREEN |

## Boundary colourings and the rooted input

Every six-colouring of $G-u$ uses six colours on the seven neighbours of $u$,
since otherwise it extends to $u$. Thus there is one repeated pair. For each
boundary nonedge $ih$, contracting the two-edge star through $u$ gives a
proper minor. Restoring the independent pair $i,h$ with the quotient colour
and leaving $u$ out is proper, since every external edge of the pair survives
at the quotient vertex. If two nonadjacent singleton roots are in different
components on their two colours, swapping at one root leaves at most five
boundary colours. Hence their two-colour path exists in every colouring with
that trace, and only its ends can lie in $S$.

**Omitted hypothesis check at line 9.** The cited Theorem 3.5 assumes that
$C$ is nonempty and connected. The minimum degree is at least seven, and 6
has just three neighbours in $N[u]$ in either exact neighbourhood, so $C$ is
nonempty. Every component of $G[C]$ has neighbourhood $S$, since a proper
subset of $S$ would separate it from $u$ with fewer than seven deletions. If
there are two components, add 5 to one and 6 to the other. The two resulting
bags are connected, are adjacent by $56$, and see $u$ and every vertex of
the four-clique $A\cup\{3\}$ in H₂ or $B$ in H₃. Those four vertices and $u$
give five singleton bags and complete a $K_7$. Thus $C$ is connected in both
cases. Theorem 3.5 now gives the model on the five remaining roots in
$G-\{u,i,h\}$ for every nonedge. The five-colour restriction gives the
input to Kriesell–Mohr. The five roots are a transversal, their
missing-edge graph is triangle-free and has at most six edges, and every
demand survives in the five classes. In H₂ an independent triple in $S$
cannot use $A$ because its two possible partners are adjacent, and the four
remaining vertices induce a path. In H₃ it cannot use $B$ because each
corner has two adjacent nonneighbours, and $4,6,5$ induce a path. Literal
root edges complete the five bags. [Matching-bridge theorem and audited
scope](../results/hc7_degree7_matching_bridge_bundle.md#theorem-35-uniform-rooted-k_5-or-a-full-model-separator)
· [Kriesell–Mohr, Definition 1 and Theorem 7](https://arxiv.org/pdf/1911.09998).

## Path lemma and Theorem 1

**Path lemma.** Start with an induced $s$–$t$ path avoiding $T$, obtained by
shortening the supplied path. For a lexicographic maximizer, let $K$ be the
component containing $T$ and $Z$ the last other component. Deleting all of
$Z$'s attachments on $P$ would separate $Z$ from $K$, so three-connectivity
gives at least three attachments. Let $p,q$ be the extremes. If no vertex of the
open interval has a neighbour in an off-path component other than $Z$, then
deleting $p,q$ separates $Z$ and the open interval from $T$. Inducedness
rules out an edge from that interval to the rest of the old path. Hence
some interval vertex $v$ has a neighbour in an old component other than $Z$.

Reroute through $Z$ and shorten using only the vertices on the rerouted path.
Neither $p$ nor $q$ can be dropped. Their extremality forbids an edge from
$Z$ to the retained prefix strictly before $p$ or suffix strictly after $q$,
and inducedness forbids a chord from one old path vertex to another.
Choosing a shortest $p$–$q$ segment in $L[V(Z)\cup\{p,q\}]$ therefore gives
an induced path directly. The open interval, including $v$, remains off the
new path, and every old off-path component other than $Z$ survives whole.
In particular $T$ stays off the path. The distinguished component grows if
it absorbs any other component or any new vertex. Otherwise it stays
exactly $K$. In that case
consider the other old components except $Z$ that lie in a strictly larger
new component. At least one qualifies, since the component adjacent to $v$
gains $v$. Let $M$ be the largest order among the qualifying old components.
Then $M\ge |Z|$. Every old component of order greater than $M$ is unchanged,
and a qualifying component of order $M$ now lies in a new component of
order greater than $M$. Thus the sorted tail strictly increases, even if
$Z$ is lost altogether or breaks into smaller pieces, or ties some old
orders. Extra new components can only add entries. This accounts for both
attachment cases and all shortcut and merger effects. The primary proof
uses the same rerouting after obtaining a path whose complement has one
component containing the prescribed vertices. Its stronger connectivity
assumption is used to obtain that starting path. [Du–Li–Xie–Yu, proof of
Theorem 1.5, pp. 15–16](https://arxiv.org/pdf/2303.12146#page=15).

**Initial path and seven bags.** $L$ has at least the four boundary vertices
$s,t,5,6$, and deleting at most two more vertices from it deletes at most six
from $G$. In the $i5$ colouring the $s$–$t$ path and the two $6$–$j$ paths for
$j\in A-\{i\}$ have disjoint palettes across the first path and the others.
The latter two have interiors in $C$ and their prefixes without $j$ are
connected at 6, touch their respective $j$, and can take 5 via $56$. A single
rooted response for $i5$ gives the same required type of $T$. Take the initial
path in the adjacent $s,t$ bags, and take the 6-bag together with paths inside
the other two root bags up to their roots, excluding those roots. Add the
deleted vertex 5 via $56$. This uses the one-response construction in the
cited proof. [Three-response theorem and one-model construction](../results/hc7_h2_three_pairs_facial_paths.md#from-three-models-to-seven-bags).

Preserve $T$ with the path lemma. If a neighbour in $D_i$ survives off the
path, the connected complement in $L$ touches all three of $A$, and it
contains 5 and 6. The four singleton bags of $Q$, this complement, and the
two nonempty path pieces partition $V(G)$ into connected sets. The contacts
are six inside $Q$, eight from the two pieces to $Q$ at $s,t$, four from the
complement to $Q$ (the three triangle contacts and $5u$), two from the pieces
to the complement ($35,46$), and the splitting edge. Thus all 21 contacts
exist. Consequently all of $D_i$ lies internally on the induced path, and
its induced graph is a linear forest.

**Contraction and equality.** The first set is connected through $i$ and
the second through $u$. They are disjoint because $I\subseteq C$. The
restored class $\{s,t\}\cup I$ is independent by $st\notin E(G)$ and the
condition on $I$. The restored class $\{r,5\}$ is independent by exact H₂.
The quotient classes have different colours $\alpha,\beta$ via $iu$ or
$ir$, and $w$ has a third colour $\gamma$ via $wi,wu$. All edges between
restored classes are proper, and each edge from either restored class to
any untouched vertex gives that vertex a quotient adjacency to the class.
The neighbourhood of $i$ excluding $u$ sees only $\alpha,\beta,\gamma$ on
$s,t,r,w,I$, plus at most two colours on $D_i\setminus I$. After giving $i$
a colour, $u$ sees at most five colours on $i,s,t,r,5,w,6$. The quotient is
proper, and both extensions are valid.

Exactly five neighbours of $i$ lie outside $D_i$. The empty $I$ excludes
at most two exterior neighbours. With three there is one that sees neither
end of the path, since each endpoint has only one path neighbour. That
vertex alone is an admissible $I$. With four, every two contacts seeing
neither end must be adjacent, since otherwise they form an admissible $I$
leaving two others. At least two see neither end and the path has clique
number two. Exactly two therefore see neither end, and one of the other
two sees each endpoint. In path order the edges are $sa,bc,dt$.

## The contracted graph and the H₂ corollary

$R$ has at least four vertices, since 6 alone needs four exterior neighbours
in $G$. Deleting a set avoiding $b$ commutes with contracting $56$, so no
cut of size at most two avoids $b$. Deleting $b$ alone is deleting $5,6$
from $L$, which leaves a connected graph. A component of
$L-\{5,6,z\}$ missing both $s,t$ would be separated from $u$ by deleting
$A\cup\{5,6,z\}$ in $G$. Thus a genuine two-cut at $b,z$ has two components
with $s,t$ on opposite sides and $z\notin\{s,t\}$. The added edge $st$ meets
every such cut. It is used only for the connectivity of $R+st$.

At $d(s)=7$, the two sets $\{s,i,5\}$ and $\{u,r,6\}$ are disjoint and
connected through $s,u$, respectively. The restored pairs $i,5$ and $r,6$
are independent, the quotient classes differ via $su$, and external
adjacencies survive in the quotient. The three triangle vertices and 5 use
at most three colours, with 6 using the colour of $r$. The two exterior
neighbours of $s$ give at most two more colours at $s$. After colouring
$s$, the only possible additional colours at $u$ come from $s,4$. Thus both
vertices can be restored. Reflection gives the bound at 4.

If $d(5)=d(6)=7$, the boundary neighbours are respectively $u,3,6$ and
$u,4,5$, so both exterior neighbourhoods $Z_5,Z_6$ have order four. A
nonedge in either gives an independent triple with $u$ because $u$ misses
$C$. The star contraction is a proper minor, and lifting the quotient
colour to the independent triple leaves at most five colours at the centre
when it is restored. Both exterior neighbourhoods are therefore cliques.
If they coincide, the six-clique with $5,6$ has a nonempty exterior (the host
has at least eight vertices), and each outside component sees all six by
seven-connectivity. If they differ, the three listed five-cliques have no
overlap with the first clique and overlap each other in at most three
vertices, giving union size at least 12. The primary Theorem 1.11 requires
$k\ge5$, $(k+2)$-connectivity, and three $k$-cliques with union size at least
$3k-3$. It adds neither an order bound of 19 nor a pairwise intersection
condition. The order-19 bound belongs to the preceding Theorem 1.10.
[Kawarabayashi–Luo–Niu–Zhang, Theorems 1.10–1.11, p. 295](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/EJC-2005-K_p.pdf#page=3).

## Theorem 2 and the order on a common path

**Kempe interchange.** Write $a=c(3)$ and $b=c(4)$. These and $k,n$ are
all distinct. Thus $P$ avoids $D$. The two $6$–$j,l$ paths supply a
connected set containing 6 after stripping $j,l$. Add 5 via $56$. If this
set meets $D$, take a simple path in $D$ from a meeting point to $i$ with
$i$ deleted from the path. The start is different from $i$ and the path has
no other vertex of $A$ by colour. It attaches the set to $i$ while avoiding
$P$, giving exactly the seven-bag contradiction above. This excludes 5 and
6 from $D$ and excludes all vertices of the two paths, including their
endpoints. The Kempe swap is proper and changes the trace from $i5$ to
$i6$, with 3,4,5,6 and $j,l$ unchanged. Apply the identical route within
the unchanged $\{k,n\}$ component to the two $5$–$j,l$ paths found in $c'$
to show that those paths also miss $D$. All four paths use their original colours
in both colourings, avoid $i$, and miss the entire $\{a,b\}$ subgraph.

**Scheme and lift.** The cited definition requires one simple path per
demand, no other prescribed root internally, and a common target endpoint
for *every collection* of paths with a common vertex. A single label at
that vertex, belonging to each meeting path's two endpoint labels, gives
exactly the required common endpoint because root labels are injective.
For line 59 the paths live in one proper colouring in each construction,
with six distinct labels on the six retained roots. The four common paths
avoid $i$ because they miss $D$, and the two extra paths avoid $i$ by
colour. The targets are a four-cycle with the path
$6,3,4$ or $5,4,3$ attached. The four common demands plus the two extra
demands and eight literal root edges give 14 of the 15 contacts. The
respective missing contacts are $45$ and $36$. Any extra contact together
with the singleton $u$ would give $K_7$. I checked the cited rooted theorem
at its two matching audit hashes, including the root-preserving lift from
its reduced host. [Bipartite scheme definition and theorem](../results/bipartite_contractibility_via_matroid_reduction.md)
· [First audit](../results/bipartite_contractibility_via_matroid_reduction_audit.md)
· [Second audit](../results/bipartite_contractibility_via_matroid_reduction_second_audit.md).

For line 61, $V$ uses $\{a,n\}$ in $c$ and $W$ uses $\{b,k\}$ in $c'$,
since 5 retains colour $k$. These are disjoint outside $D$. If the paths
are disjoint, the two label assignments on $D$ do not compete, and the
four common paths avoid $D$ entirely. Every vertex on the union therefore
has one label, and the scheme condition holds for all simultaneous
meetings. Each path retains a proper endpoint-colour assignment on its
own edges. Using the path-edge union is sufficient, even if some extra host
edge fails the mixed colouring. The six distinctly labelled roots are
$5,6,j,l,3,4$, and no path contains another root internally or uses $i$.
The six demands have sides $\{5,6\}$ and $\{j,l,3,4\}$. The rooted bags
with the eight literal contacts have only $34$ left to supply. Adding
$i$ to the 3-bag via $i3$ gives $34$ via $i4$ and leaves $u$ free to give
$K_7$. Hence $V,W$ must meet, and every meeting is in $D$ at a vertex with
original colour $n$ and switched colour $k$.

**Order.** The component of $56$ in $L-V(P)$ already sees $j,l$ via the
common paths. If it meets $D-\{i\}$, a route in $D$ to the predecessor of
$i$ lies in $L-V(P)$ and gives its third contact. This contradicts the
seven-bag lift. The intersection of $V,W$ proves $D-\{i\}$ is nonempty, so
$P$ is separating. From 6 and 5 the two paths must each hit $P$ before
entering $D$, since a prefix off $P$ would put its first vertex of $D$ in
the $56$-component. Their first hits $x,y$ have the distinct colours $a,b$ and
cannot be $j,l,5,6$. Each prefix avoids $D$, the two palettes are disjoint,
and the four other paths miss $P$. In the replacement scheme both new roots
lie only at the ends of their own prefixes, each old root keeps its own
label, and the same common-endpoint test applies. If $x$ precedes $y$ on
$P$, the two intervals $3..x$ and $y..4$ extend their own bags disjointly,
because each prefix meets $P$ only at its end. This includes the singleton
interval cases $x=3$ and $y=4$. Restoring the root edges and adding $i,u$
then gives $K_7$ as above. Thus $y$ precedes $x$ and those extensions
overlap in the actual order.

## Theorem 3

In H₂ the two side palettes must both be saturated on $S$, so 3,4 use
different singleton colours and the only repeat is between $A$ and $56$.
The two paths from the other endpoint of $56$ to the other triangle
vertices lie in $D_0$ and give the two contacts after deleting $A$. The
$3$–$4$ path is in $R_0$. A third contact gives the seven bags already
checked. Let $i$ be the unique missed vertex. Its component in
$G[D_0\setminus(A-\{i\})]$ cannot reach $56$. The tail of a simple
$i$–$56$ path would give a neighbour of $i$ in the $56$-component after
deleting all of $A$. Swapping the two $56$ colours throughout that entire
component is proper. The only edges leaving it in $G[D_0]$ go to the two
deleted triangle vertices, both with colours outside the swapped pair.
These are precisely the two possible traces.

In H₃ the red roots $4$ and the two members of $Y$ have distinct singleton
colours by saturation. The blue edges $X$ and $56$ have just one repeat
between them. The red two-colour paths from 4 to the two members of $Y$,
stripped of their last vertices, are connected at 4, avoid $B$, and see
$Y$ at the stripped ends and $X$ by $4X$. The blue $56$-component after
deleting $X$ touches the other member of $X$ through the blue singleton
path. A second $X$-contact makes it full to $B$, since 5 sees $Y$. The red
and blue bags see one another by $46$ and each sees $u$. The five clique
singletons give $K_7$. The missed member of $X$ thus has no route to $56$
in its own component after deleting the other member of $X$, and swapping
there is proper by the same palette argument. Reflection exchanges $X,Y$
and $4,5$ and takes the edge $56$ to $46$.

For both neighbourhoods all original $56$-components embed in the union
component, and the intersection component lies in both original components.
With different missed labels the union therefore has all the contacts and
the intersection has at most one in H₂, zero in H₃. The complementary
intersection inherits a proper colouring from either original partition
when testing either union. All required boundary vertices stay on their
specified sides. Hence each proposed low-palette union contradicts the
exact contact count for a valid partition. In H₂ nonbipartiteness gives an
odd cycle. A graph of chromatic number at least five has a five-chromatic
induced subgraph, so the $K_5$-minor conclusion follows from the five-colour
case, also stated in the primary Corollary 1.4. Existence for each index
comes by grouping the two singleton colours at $3,4$ in H₂ or the three
singleton colours at $4,Y$ in H₃ in a contraction colouring for the chosen
pair. [Martinsson–Steiner, Corollary 1.4](https://arxiv.org/pdf/2209.00594#page=2).

## The four-root facts and Theorem 4

For any three-set $Z$, four colours on $G-Z$ plus two fresh ones colour a
nontriangle $Z$. For a triangle, three colours on the remainder would also
extend, so a four-colourable remainder has chromatic number exactly four.
In any four-colouring a class missing the common neighbourhood can be
redistributed among colours $4,5,6$ after assigning those colours to $Z$.
Each vertex gets the colour of a nonneighbour in $Z$, and the redistributed
class is independent. This proves the common neighbourhood is colourful
in the exact sense of Theorem 1.3, meeting every colour in every proper
four-colouring. The four rooted bags need only meet this set and each then
sees all three singletons of $Z$. Thus $\chi(G-Z)\ge5$, so $G-Z$ is nonplanar
by the Four Colour Theorem. It is four-connected by deletion, and the
four-connected nonplanar case of Fabila-Monroy–Wood's Theorem 6 permits
any four distinct roots. Four common neighbours of a triangle would
therefore give seven bags once again. [Martinsson–Steiner, Theorem 1.3 and
definition of colourful](https://arxiv.org/pdf/2209.00594#page=2) ·
[Triangle recolouring in the repository](../results/hc7_two_triangle_spanning_family.md)
· [Four Colour Theorem](https://doi.org/10.1006/jctb.1997.1750)
· [Fabila-Monroy–Wood, Theorem 6](https://arxiv.org/pdf/1102.3760#page=2).

If $Z\subset S$ has order three, deleting $u$ and $Z$ leaves a
three-connected graph with the four remaining roots. In an order-three
separation, an open side missing those roots would be separated from $u$
in $G$ by the separator and $Z$, of total size six. Roots on the separator
do not count toward this check. This is exactly spread-outness, and Lemma
3.1 applies with a 3-connected graph, at least four spread-out roots and
no root-set $K_4$ model. Its apex extension is literally $G-Z$, since $u$
has exactly those surviving neighbours. Nonplanarity forces a model in
the graph before adding $u$. With four roots, each of the four bags contains
a different one. [Martinsson–Steiner, definition of spread out and Lemma
3.1](https://arxiv.org/pdf/2209.00594#page=3).

For $i\in X$ the two disjoint contraction sets are connected via $i$ and
$u$, and $iu$ distinguishes their quotient colours. The restored pairs
$4,y$ and $x,5$ are independent. In the degree-eight test $z\in C$ is
adjacent to $i$ and misses both $4,y$, so it can be contracted and restored
with the first pair. Every exterior edge of a restored class is represented
in the quotient. The five fixed neighbours of $i$ are $u,4,x$ and $Y$.
The four apart from $u$ see at most three colours. At degree seven only two
exterior vertices add colours, and at degree eight only two add colours if
$z$ was included. After colouring $i$, $u$ sees at most the three colours
on $4,x,Y$, which also cover 5, and the two colours of $i,6$. Since
either $y$ can be chosen, at degree eight every exterior neighbour missing
4 sees both of $Y$. The triangle $\{i\}\cup Y$ has $u,x$ as two different
common neighbours. Its cap of three common neighbours allows at most one
exterior neighbour of $i$ to miss 4. The reflection proves the bound and
the two contacts at 5 for each degree-eight member of $Y$.

$J$ has sufficient order because 6 has exterior neighbours, and it is
two-connected by deletion of $Q'=B\cup\{u\}$. If $p,q$ cut it, every
component of $J-\{p,q\}$ must see all seven of $Q'\cup\{p,q\}$, since its
neighbourhood separates it from another component. Two components, one
enlarged by $p$, give connected adjacent bags full to the five-clique
$Q'$. This contradicts exclusion of $K_7$, so $J$ is three-connected.

For each nominated corner $b$, the second four-root fact with
$Z=B-\{b\}$ gives separate $4,5,6,b$ bags avoiding $u,Z$. The paths from 4
to 5 and from 6 to $b$ can each be taken inside the corresponding pair of
adjacent bags. Drop the last vertex $b$ from the latter before applying the
path lemma. Both sets now lie in $J$, the retained set contains 6 and sees
$b$, and the resulting induced path has connected complement. For **any**
such path the complement cannot see every corner, because the path is full
to $Q'$ at 4 and 5, its complement sees $u$ at 6, and $46$ joins the two
bags. A missed corner is different from $b$ and all its exterior
neighbours are on the induced path. Degree eight would force two of them
to see the same path endpoint, which is impossible. Nominate any corner
to get a degree-nine-or-higher corner and then nominate that corner to
obtain a different one.

## Other repeated pairs, finite comparisons and scope

In the $34$ colouring, the stripped paths from 5 to $A$ exist by the
singleton locks and form a connected bag disjoint from a putative $3$–$4$
path on their repeated colour and the colour of 6. If this path misses 6,
add 6 to the 5-bag and split the path at any edge. If it contains 6, split
immediately before 6 from the 3 end. Both pieces are nonempty with the
prescribed ends, and in the second case the 5-bag sees them via $53$ and
$56$. The rest of the seven-bag lift uses $Q$ as before. Thus 3 cannot
reach 4 in those colours and also cannot reach 6, since $64$ would then
reach 4. Reflection gives the statements at 4 and 5. The individual swaps
therefore realize $36$ and $45$ respectively. If their components were
disjoint and anticomplete both swaps would be proper together, removing
the old repeated colour from $S$ and allowing a colour at $u$. The
deduction is precisely an intersection or an edge between the components.

I ran `uv run python3 barriers/hc7_degree7_three_kempe_models_verify.py`.
All three 27-vertex instances reported `PASS`, including all 296,010
six-deletions per instance and the specified colouring and model certificates.
A separate
adjacency and reachability check reproduced H₂ degrees $(23,22,7)$,
$D_2=\{8,9\}$ and degree nine for vertex 26 in each of $G[D_0],G[D_1]$,
where here $D_i=N(i)\cap C$. In the supplied $25$ word the interchange
component of 2 is $\{2\}$. The switched word is
`4531203x1231241253010313012`, in which the component of 4 on the colours
of 4 and 5 is $\{4\}$. The checker also verifies a separate successful
$26$ word. In an H₂ response covering 0 or 1, deleting
that apex as one of the repeated pair leaves at most one of the five
bags using the other apex. Four bags plus $u$ would then give a $K_5$
minor in the planar base graph. The check reproduced H₃ degrees
$(23,7,23,7)$ and exterior lists $\{10,11\}$ for 1 and $\{11,12\}$ for 3.
The two apex deletions in each example leave the planar construction, so
each host is six-colourable by using four colours on the base and two on
the apices. The failed lock in the switched word illustrates exactly
where seven-chromaticity is used. [Barrier construction and certificates](../barriers/hc7_degree7_three_kempe_models.md)
· [Labelled checker](../barriers/hc7_degree7_three_kempe_models_verify.py).

**Recorded route nonclosure.** The path lemma preserves its chosen retained
set. In H₂ it leaves open how to reserve a third contact in $L$, and the
nonplanarity assertion only excludes the cited planar alternative. In the
disjoint-pair construction with the four common paths and $i$ reserved,
at least one of the two selected paths must leave its specified colour
pair. In H₃ the nominated-root result leaves open a simultaneous four-contact
set in $J$. The union argument in Theorem 3 can lose the relevant paths
on the complementary intersection. These are unresolved construction
obligations. The checked degree bounds are local.

## Internal source pins

The checked copies match the source hashes in their adjacent audits.

| Internal input | SHA-256 |
|---|---|
| [Matching-bridge bundle](../results/hc7_degree7_matching_bridge_bundle.md) | `7fda58a909aabf5a49c32be513ebc598695c448855a4a8bede3ae1efdc63314a` |
| [Three-response construction](../results/hc7_h2_three_pairs_facial_paths.md) | `e379042c3fc650361cc5285f9cc8d9cfecbff628651e0d07991ed9006643c5ed` |
| [Bipartite contractibility](../results/bipartite_contractibility_via_matroid_reduction.md) | `3faac3d0628f4ea61ceb7e1b2005917371e46b1168ed446492907035efa09272` |
| [Triangle recolouring](../results/hc7_two_triangle_spanning_family.md) | `d46ca71ddc36db83c73261b4767612a985b30f57063d4052ba36650449dc64f8` |
