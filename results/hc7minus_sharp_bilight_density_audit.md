# Audit of the sharp edge bound for a `K7^-` minor

## Verdict

GREEN.

**30 November 2026.** This separate internal audit found no
unresolved mathematical gap in the `4n−7` upper bound for 4-bilight graphs
of order at least three or the matching `4n−8` construction at every order
at least eight. The exact audited [proof](hc7minus_sharp_bilight_density.md)
has SHA-256 `5c432dcc96df6c035afc20ca2db0ffeec7e34016d2ea483c1f4052661129d14d`.

## Minimum counterexample and separations

I compared the new argument with the September global proof, including
its uses of equality in the total density. Minimum **order** suffices.
Every reduction invoking minimality gives a minor of smaller order with
at least three vertices and preserves the required density inequality.
The old `4n−2` theorem, used on the original counterexample, gives
`ρ(G)≤−3` independently. Thus the present argument can dispense with
the old equal-density edge-deletion lemma and still force average degree
below eight. The September theorem was already proved independently of
the new bound. [September theorem](../results/hc7_k7minus_bilight_extremal.md)
· [Global proof](../paper/k7minus-six-colour/global.tex)

At orders three to six the edge inequality is impossible. At order
seven it requires a clique. At order eight, among at most three missing
edges, a pair with a common end is eliminated by deleting that end. For
a matching of size two or three, contracting an edge joining different
missing pairs restores both contacts, leaving at most one nonedge. This
same calculation applies to an eight-vertex minor later in the proof.

The reducible-fragment replacement and small-separation extraction
precede any use of the old constant. In particular the maximal fragment
leaves at least three outside vertices, and clique replacement removes
its interior while dart replacement retains just one of at least two.
The five-shore density sum in the new proof is at least `m+3`. The larger
integer summand reaches `ceil((m+3)/2)`. When both shores have density
at least two, the opposite-side lightness result applies in both
directions. The rooted clique and the two helpers combine on five
distinct roots to give all ten clique edges and at least ten additional
edges. Thus the smaller density is at most one and the larger is at
least `m+2`. This also suffices for the rooted clique used across the
five disjoint paths in the bifragment argument. The small-separator
alternative there uses lightness and extraction, with the same outside
order requirement. [Reduction and extraction](../paper/k7minus-six-colour/preliminaries.tex)
· [Dvořák, Norin and Rahman, Lemma 5.6](https://arxiv.org/html/2609.17760v1#S5)
· [Two-helper theorem](../results/five_root_one_missing_contact.md)

## Contractions and the five-cuts

At degree at most four the vertex deletion costs no density. Restoring
it makes each newly five-boundary member of a positive pair heavy.
At a smaller minimum cut the connected component chosen by bilightness
has nonpositive density, internally connected rooted side of the required
order, and all its original nonroot degrees. The retained side has at
least six vertices. These facts justify the same clique, triangle and
dart replacements as before.

At degree five the split-off `G−v+ab` is obtained by an actual edge
contraction and edge deletions. It has density `ρ(G)`. In the general
contraction argument, the merged vertex belongs to both four-boundaries.
Both preimages must belong to each restored boundary by five-connectivity.
The change in the density of an open side counts common neighbours in
that side, so it cannot be negative. The density-one choice in the
two-pair argument therefore remains available. Every subsequent
contraction used there has at most three common neighbours and preserves
`ρ≥−7`. The one-common-vertex case for the two external triples needs a
new total-density calculation. Its four-cycle has density zero, leaving
opposite density at least `m+3`. The opposite side is nonempty and
internally five-connected. It supplies the rooted clique, and the two
disjoint adjacent cycle edges supply the remaining two bags. [Degree-five
argument](../paper/k7minus-six-colour/global.tex) · [Local
quasi-five-connectivity lemma](../paper/k7minus-six-colour/rooted.tex)

The former exclusion of small five-fragments by a density gap would
fail at the new threshold. For two or three interior vertices, minimum
degree six instead gives density at least three. The heavy-shore bound
then gives at least `4|A|+12` edges on the closed side. For two vertices
this already gives twenty edges on seven vertices. For three vertices
it gives twenty-four on eight. Any component on the opposite side has
all five boundary vertices as neighbours. Absorbing that component into
one end of a missing boundary edge supplies that edge while preserving
all closed-side vertices and edges, giving twenty-five on eight. With a
complete boundary, two components on opposite sides give the two extra
bags immediately.

On a low side the degree sum gives `|A|≥5` and a vertex of weight at
most eight. The rooted-star construction on its side preserves all five
roots, with a nonempty trimmed path. The opposite density `m+2` still
suffices for its rooted clique. In the end argument the minimal low
fragment is minimal among all eligible fragments because a smaller heavy
one would be anticomplete to its heavy opposite. The corner-counting end
lemma now has its required lower bound of four on every proper side.
Thus the remaining graph is six-connected.

Every edge in this graph has at least four common neighbours, since any
other contraction leaves a five-connected smaller graph above the new
threshold. The degree-six alternative yields `e≤4n−9`. At degree seven
the contracted exterior component touches at least six of the seven
neighbours. Replacing its quotient vertex by that component lifts the
nine-vertex lemma's model. Neither terminal lemma requires the old
total-density equality. [Degree-six lemma](../results/hc7_k7minus_bilight_extremal.md#7-the-six-connected-degree-six-calculation)
· [Nine-vertex lemma](../results/hc7_k7minus_degree7_quotient_hand_proof.md)

## Sharpness and scope

The base `K_{2,2,2,2}` has four disjoint missing edges. A seven-bag
model omitting one vertex misses three of them. A model using all
eight vertices has a single adjacent pair as its only nonsingleton
bag, leaving two missing edges in untouched parts. Each new vertex has
four neighbours forming a clique. It cannot stand alone in a model
of minimum target degree five. Inside a larger bag it can be deleted
while retaining the bag's connectivity and every contact, using any
neighbour of the deleted vertex in the bag. In a candidate positive
bifragment both members meet the base since new vertices alone have
density zero. Their base intersections are anticomplete, so the
six-connected base gives at least six external neighbours of each
intersection, all outside the corresponding full member. This proves
bilightness and gives the exact maximum at every claimed order.

The gap of one edge between the example and the forcing threshold is
attained by a six-connected graph at order eight. The family for larger orders has a
four-cut. The sharpness assertion at each order concerns the 4-bilight
class. The external rooted results and the September theorem are inputs
to this audit. Dvořák, Norin and Rahman's Conjecture 1.5 has threshold
`4n−2` for five-connected graphs and the same target. Chang, Deng, Tang
and Yang's Theorem 3.3 supplies the same two-helper conclusion, and
their global Theorem 1.1 concerns deletion of two independent edges.
[Conjecture 1.5](https://arxiv.org/html/2609.17760v1#S1) ·
[Theorems 1.1 and 3.3](https://arxiv.org/html/2609.26041v1)
