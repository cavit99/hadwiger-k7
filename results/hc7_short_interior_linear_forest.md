# The row neighbours of short deficient path interiors form a linear forest

**Status.** Written proof.

**Theorem.** Let a finite seven-connected simple graph $G$ without a
$K_7$ minor have a spanning $K_7^-$ model minimizing the lexicographically
sorted orders of the deficient shores. If one shore is an induced path
$A=x_0\ldots x_k$ of length $k=2$ or $3$, let $I$ be its interior and
$T$ the set of all its interior vertices' neighbours in the fifth row
$R$. Then $T$ admits a linear ordering in which every edge of $G[T]$
joins consecutive elements. In particular $G[T]$ is a linear forest.
There is no bound on the sizes of $R,T$ or of the exceptional private row.

## Keeping the original vertices in the disk

Let $r,s$ be the two row gates, $D$ the exceptional bag, $W$ the union
of all components of $R-\{r,s\}$ meeting $T$, and $Y=W\cup\{r,s\}$.
On $G[Y]$ add a vertex $t$ joined to $T$ and a vertex $d$ joined to
all vertices of $Y$ contacting $D$. Leave $t,d$ nonadjacent. By the
[two-path obstruction and the individual gate separators](../results/hc7_distinct_interior_rows.md),
this graph $H$ has no disjoint $r$--$s$ and $t$--$d$ paths. There is
an $r$--$s$ path in $G[Y]$. Indeed, a simple such path in $R$ cannot
make an excursion into an exterior component attached through a single
gate. The only possible exits from $W$ to foreign bags are edges to $D$.

The four-terminal two-paths theorem gives pairwise disjoint,
pairwise anticomplete sets outside $r,t,s,d$, each with at most three
neighbours in $H$. Deleting these sets and completing each of their
neighbourhoods to a clique gives a graph $J$ drawn in a disk with
$r,t,s,d$ on its boundary in this order. Distinct vertices retained
in $J$ that are connected in $H$ after deleting some retained
vertices stay connected after the same deletion in $J$: replace each
excursion through a removed set by its edge in the completed
neighbourhood. [Seymour's two-paths theorem, as stated by McCarty,
Wang and Yu, Definition 3.1 and Theorem 3.2](https://arxiv.org/html/1808.05124#S3)

Let $C$ be a connected component of any one of the removed sets.
Its $H$-neighbourhood has order at most three. It lies wholly in $W$.
If $C$ misses all contacts of $D$, it contacts no foreign bag. Its
neighbours in the original graph are then among its real boundary
vertices in $H$, the ends of $A$, and the vertices of $I$ in place of
$t$ if $t$ is on its boundary. This gives at most $3+1+2=6$ neighbours,
since $|I|\le2$. Their deletion separates $C$ from the foreign bags.
Thus $d$ has a neighbour in $C$. If $C$ met $T$, then both $d$ and $t$
would be on its boundary, leaving at most one real row vertex there.
A simple $r$--$s$ path in $G[Y]$ must avoid $C$, since it could only
enter and leave through the same vertex. But inside $C$ a path from
$T$ to a contact of $D$ completes a disjoint $t$--$d$ path. This is
impossible. Hence all of $T$ survives in $J$, with its original
edges to $t$ and its original induced edges.

## Edges in boundary order

Order $T$ by the edges from $t$ in the disk drawing, starting and
ending at the exterior sector at $t$. One may take the edges and
vertices away from the four prescribed boundary vertices in the open
disk, by slightly enlarging the disk between those four vertices.

Suppose $u,w\in T$ are adjacent in $G$ with a vertex $v$ strictly
between them in this order. The three original edges $tu,uw,wt$
form a simple closed curve. At $t$ its sector containing the edge
$tv$ is the one away from the exterior of the disk. Thus $v$ lies
strictly inside the curve. The prescribed boundary vertices $r,s,d$
lie outside its interior. A boundary vertex equal to $u$ or $w$ is
part of the curve. It follows that deleting $t,u,w$ in $J$ separates
$v$ from every surviving vertex among $r,s,d$. The same separation
holds in $H$ by the excursion observation.

In $G$ delete $A\cup\{u,w\}$, of order at most six. A surviving
path from $v$ to a foreign bag would have to reach a gate in order
to leave $Y$ through $R$, or reach a row contact of $D$ inside $Y$.
Indeed it cannot use the deleted path $A$, and the other four foreign
bags have no contact with $W$. The first possibility yields a path
to a surviving gate in $H-\{t,u,w\}$. In the second, the extra
edge to $d$ yields a path to $d$ there. Both are impossible. This
cut separates the real vertex $v$ from surviving foreign bags,
contradicting seven-connectivity. Every original edge on $T$ is
therefore consecutive in the stated order. $\square$

**Colouring consequence.** In a seven-contraction-critical host, any
interior vertex $v$ of such a path has degree at least eight. Its two
path neighbours are its only neighbours outside $T$. At degree seven
its five row neighbours in the linear forest contain an independent
triple. In a six-colouring after contracting that triple through $v$,
restore the triple with the contracted colour. The other four
neighbours of $v$ together with the triple then use at most five
colours, leaving a colour for $v$. This would colour the original
host. Seven-connectivity excludes smaller degrees.

The two colours available on the forest in isolation need not agree
with a colouring already fixed outside the gated region.
