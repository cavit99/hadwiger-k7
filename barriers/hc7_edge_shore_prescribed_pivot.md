# A degree-seven sixth-colour vertex can fail both prescribed singleton pivots

**Status.** Explicit counterexample to the intermediate implication below.
Its colouring and connectivity calculations are computer-assisted finite
results on one 34-vertex graph.

**Claim refuted.** Let a seven-connected, $K_7$-minor-free graph $G$ with
three-connected complement have a spanning $K_7^-$ model with deficient
bags $xy$ and $\{b\}$, with two private rows at each end of $xy$.
Let $J=G-\{x,y\}$ be six-chromatic. Suppose a six-colouring of $G/xy$
has just one exterior vertex $z$ of the contracted colour, $d(z)=7$,
and $H=J-z$ is five-chromatic. Even if both $N(x)\cap H$ and
$N(y)\cap H$ meet all five colours in every five-colouring of $H$,
a spanning model with deficient bags $\{x\},\{z\}$ or
$\{y\},\{z\}$ need not exist.

## The graph and the obstruction

Take three concentric cycles on the vertices $0,\ldots,4$, $5,\ldots,17$,
and $18,\ldots,30$, with each list in cyclic order. For each vertex of
the first cycle in turn, join it to the vertices of the following closed
arcs of the middle cycle, including both arc ends.

| Vertex | Middle-cycle arc |
| --- | --- |
| 0 | $5,6,7$ |
| 1 | $7,8,9,10$ |
| 2 | $10,11,12,13$ |
| 3 | $13,14,15,16$ |
| 4 | $16,17,5$ |

For $0\le i<13$, join $18+i$ to $5+i$ and to $5+((i+1)\bmod 13)$.
Join vertex 31 to the third cycle on the side away from the first.
The resulting graph $P$ is planar with $0,1,2,3,4$ bounding a face.
Adjoin adjacent apices 32 and 33. Vertex 32 sees all of $P$ except
$1,3,16$. Vertex 33 sees all of $P$ except $2,10,31$. This defines $G$.

Take $x=2$, $y=3$, $z=0$. Each of $G$, $G+xz$ and $G+yz$ becomes planar
on deletion of 32 and 33, since each individual new edge fits in the
pentagonal face. A $K_7$ model would leave at least five pairwise adjacent
bags entirely in the planar graph, which is impossible. Either proposed
singleton pivot would turn into a $K_7$ model on adding its missing edge.
This rules out both pivots even for nonspanning models.

## Spanning models and colourings

For the edge-shore model take $b=5$. The two private rows at $x$ are
$\{32\}$ and $\{0,1,6,7,8,9,10,11,12,18,19,20,21,22,23,24,25,30,31\}$.
Those at $y$ are $\{33\}$ and $\{4,14,15,16\}$. The shared row is
$\{13,17,26,27,28,29\}$. The common neighbourhood is $C=\{13\}$ and
$J-C$ is connected. The true minimum rank is $(1,1)$ at another pair.
Take singleton poles 18 and 20, rows $\{19\},\{21,31\},\{32\},\{33\}$,
and the set of all remaining vertices as the fifth row.

The verifier gives the two colourings as integer tuples indexed by vertex.
Both are proper on $G-xy$ and give $x,y,z$ colour 6, so both descend to
$G/xy$. For the first, $z$ is the sole exterior vertex of colour 6.
The induced graphs $H+x$ and $H+y$ both require six colours. Equivalently
each root sees every colour in every five-colouring of $H$. In the displayed
colouring only the $(4,6)$ component connects the two ends of the deleted
edge. In a second quotient colouring of the same graph, all five
$(i,6)$ components connect $x$ to $y$. Its larger sixth class leaves a
five-chromatic core on which each root individually admits a five-colouring
omitting a neighbour colour. These are different colourings. In fact, when $S_6=\{z\}$ each colour $i$
absent from $C$ would need a path $x a_i z b_i y$ to achieve its lock.
The two distinct internal colour-$i$ vertices both neighbour $z$, and
different colours require distinct vertices. Since $|C|=1$, locking all
five would require at least eight neighbours of $z$, which has only seven.

The host has chromatic number six and the exhibited edge-shore model has
nonminimum rank. Consequently this example leaves open a pivot argument
that uses seven-chromaticity, proper-minor criticality, global rank
minimality, or the two colouring properties together in the same witness.

## Verification

Run the following command from the repository root.

```sh
uv run python3 active/hc7_edge_shore_prescribed_pivot_verify.py
```

The [verifier](../active/hc7_edge_shore_prescribed_pivot_verify.py) checks
all seven bags and twenty contacts in each partition. It verifies
connectivities 7 and 3, degree 7 at $z$, planarity after each chord addition,
and the two given proper colourings. Its exact backtracking colouring test
branches over each previously used colour and one representative new colour,
up to the specified palette limit. The test establishes
$\chi(G)=\chi(J)=6$, both five-chromatic cores, and the stated root
extension outcomes. The final line reports the joining colours
`[4]` and `[1, 2, 3, 4, 5]`.
