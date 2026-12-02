# Census findings

**No counterexample exists through order 14.** The only
$K_7$-minor-free graphs of order at most 14 with minimum degree at
least seven are the two joins of the icosahedral graph with a pair
of vertices. Both joins are seven-connected and 2-apex. The finite
classification also excludes every $K_7$-minor-free graph of order
at most 15 with minimum degree at least eight, regardless of connectivity.
The algebraic and structural campaigns found no counterexample in
172,458 inputs.

## Exhaustive orders

**Status.** Computer-assisted finite result. The stock run enumerated
unlabelled complements through order 12, and the pruned run used all 16
residue classes at each of orders 12 through 14. A checked model in an
induced prefix eliminates every completion of that prefix. The counts of
final calls in the pruned run cover the branches that reach that stage.

| Order | Generator | Final calls | Final prunes | Exported | Checked K₇ models among exports | 2-apex exports |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 9 | Stock | — | — | 5 | 5 | 0 |
| 10 | Stock | — | — | 5 | 5 | 0 |
| 11 | Stock | — | — | 848 | 848 | 0 |
| 12 | Stock | — | — | 1,038,706 | 1,038,706 | 0 |
| 12 | Induced-prefix pruning | 3,002 | 3,001 | 1 | 1 | 0 |
| 13 | Induced-prefix pruning | 81,429 | 81,412 | 17 | 17 | 0 |
| 14 | Induced-prefix pruning | 2,347,267 | 2,347,073 | 194 | 192 | 2 |

A seven-connected graph on eight vertices is complete. At order nine,
the five matching complements exceed Mader's bound and were also
checked individually for seven-bag models. At order 10 the complement
is a disjoint union of cycles, with five possible partitions of 10 into
cycle lengths. The complement edge intervals at orders 11 through 14
are 15–16, 21–24, 28–32 and 36–42.

There were zero low-connectivity or unresolved exports in the stock
and pruned runs. Two order-14 exports admitted a planar pair
deletion. Their identity follows from Euler's bound and the
classification of the planar remainder. If $\delta(G)\ge7$ and
$G-\{u,v\}$ is planar at order 14, that 12-vertex remainder has
minimum degree five. Euler's inequality forces exactly 30 edges and
degree five at each vertex. Each of $u,v$ is therefore adjacent to
every vertex of the remainder. Mader's Part I, Corollary 2 (p. 159)
gives an icosahedral minor in every nonempty planar graph of minimum
degree at least five. At order 12 and size 30 that minor is the graph
itself. This also agrees with the independent `plantri -u -c5 12`
enumeration, which found one triangulation. The two joins have 54 and
55 edges. Either is $K_7$-minor-free, since deleting two vertices
could meet at most two bags of a $K_7$ model and would leave a
$K_5$ minor in a planar graph.
[Mader, *Homomorphiesätze für Graphen*](https://link.springer.com/article/10.1007/BF01350657)

## Bounds from Euler's formula

**Status.** Written deductions using Mader's extremal bound and Euler's
inequality. Let $G$ have minimum degree at least $d$, let
$X\subseteq V(G)$ have size $a$, and suppose the induced graph
$H=G-X$ on $h\ge 3$ vertices embeds in a surface of Euler genus
at most $g$. Since the edges of $H$ count twice toward the degrees
of its vertices and the edges to $X$ count once,
$$
e(G)\ge dh-e(H)\ge (d-3)h+6-3g.
$$
For $d=8$ and $G$ without a $K_7$ minor, combining this with
$e(G)\le 5(h+a)-15$ gives $5a\ge 21-3g$. In particular any
minimum-degree-eight example requires at least **five** vertex deletions
to become planar, at least four to become projective-planar and at
least three to embed on the torus or Klein bottle. These inequalities
motivated the additional five-, four- and three-apex samples.

Deleting every added apex allows any separator of the base to be
used in the host. Thus a planar base of connectivity exactly three
cannot yield a seven-connected graph by adding three vertices.
A minimum-degree-seven graph with one vertex deleted has minimum
degree at least six. If that remainder embeds in Euler genus at most two,
its edge bound forces it to be six-regular. Every base vertex must
therefore be adjacent to the deleted vertex. Euler genus one is impossible
in this case. The one-apex surface samples use the
forced universal attachment.

## Minimum degree eight at order 15

**Status.** Written deduction from the finite order-14 classification.
Suppose $G$ is a 15-vertex $K_7$-minor-free graph with
$\delta(G)\ge8$. Mader's upper bound and the degree sum give
$60\le e(G)\le60$, so $G$ is 8-regular. For any edge $uv$,
each untouched vertex of the simple contraction $G/uv$ has degree
seven or eight. The new vertex has degree
$14-|N(u)\cap N(v)|\ge7$. Thus $G/uv$ is a 14-vertex
$K_7$-minor-free graph of minimum degree at least seven. Each of the
two classified graphs has two vertices of degree at least 12, but
$G/uv$ has at most one vertex of degree above eight. This contradiction
excludes order 15. The inequality $4n\le 5n-15$ already excludes
the smaller orders.

## Algebraic and structural samples

**Status.** Exact verdicts on the following bounded input descriptions.
The cyclic step sets and the stated small noncyclic Cayley subfamilies
were exhausted. The remaining constructions used the bounds and seeds
given in the [reproduction instructions](README.md).

| Campaign | Inputs | Above Mader bound | Below degree 7 | Connectivity below 7 | 2-apex | Checked K₇ model |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Circulants | 28,762 | 2,043 | 0 | 1 | 0 | 26,718 |
| Other Cayley graphs | 48,712 | 13,731 | 0 | 1 | 0 | 34,980 |
| Named graphs, joins and edits | 18,428 | 440 | 168 | 0 | 4 | 17,816 |
| Planar attachments | 32,376 | 0 | 0 | 14 | 0 | 32,362 |
| Surface attachments | 12,767 | 0 | 0 | 5 | 0 | 12,762 |
| Seven-cut constructions | 17,186 | 0 | 0 | 1,326 | 0 | 15,860 |
| Annealing finalists | 14,227 | 0 | 0 | 1,030 | 24 | 13,173 |

Each input contributes one terminal verdict. The structural campaigns
screen connectivity and apex status before the minor search. The
algebraic and named campaigns can return a verified minor before those
two tests. All seven campaigns finished with zero unresolved verdicts.

Of the 91,783 inputs with minimum degree at least eight, 16,214 exceeded
Mader's bound, 371 failed the connectivity test and 75,198 yielded
checked seven-bag models. Among the 4,205 minimum-degree-eight surface
inputs, 368 had a Klein-bottle base, 1,423 had a torus base and 2,414
had a projective-plane base. The four annealing groups proposed 616,109
valid changes across 1,225 starts. The free degree-seven search submitted
28 zero-hit states; the exact screen eliminated those as well.

## Verification and scope

The benchmark suite covers $K_7$, $K_7^-$, a subdivided edge of
$K_7$, $K_{2,2,2,2}$, $K_1\vee K_{2,2,2,2}$,
$K_{2,2,2,2,2}$, $K_{3,3,4}$, both icosahedral joins, and
$K_2\vee 12K_1$. The latter has 25 edges and connectivity two.
The benchmark with 55 edges uses the icosahedron as its base. The
independent checker also exercised 20 seeded random graphs, exhaustive
six-vertex deletions on its applicable small cases, and the four
repository spherical-family fixtures at orders 40, 85, 121 and 715.
Both SAT encodings independently gave UNSAT for the two icosahedral
joins. Their chromatic numbers are six and five, respectively.

An initial pruned build used a mismatched nauty graph6 writer. All results
from that build were discarded. The rebuilt generator uses the same
32-bit ABI as stock `geng`. The regression runs $K_7$ and $K_7^-$
through the generator and checks the emitted one-edge complement with
NetworkX. The per-shard driver now rejects any out-of-range exported
graph before accepting the finite receipts.

The bounded searches leave both unrestricted existence questions open.
