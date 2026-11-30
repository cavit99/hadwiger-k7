# The sharp edge bound for a seven-clique minor missing one edge in a 4-bilight graph

**Written proof, 30 November 2026.** Graphs are finite and simple. Write
`K7^-` for `K7` with one edge deleted. For a nonempty vertex set `Y`, let
`S=N(Y)` be its external neighbourhood and put

    ρ(Y) = e(G[Y]) + e(Y,S) − 4|Y|,       ρ(G) = e(G) − 4|V(G)|.

A graph is 4-bilight if it contains no two disjoint, anticomplete sets of
positive density whose external neighbourhoods each have size at most four.
Every five-connected graph is 4-bilight.

**Theorem.** Every 4-bilight graph on `n≥3` vertices with at least `4n−7`
edges has a `K7^-` minor. For every `n≥8`, the maximum number of edges of
a 4-bilight `n`-vertex graph with no `K7^-` minor is exactly `4n−8`.

The upper bound strengthens the September manuscript's `4n−2` theorem.
For five-connected graphs it improves the threshold in Conjecture 1.5
of Dvořák, Norin and Rahman by five edges. Chang, Deng, Tang and Yang's
Theorem 3.3 gives the same rooted two-helper input used here. Their global
theorem has a different target, `K7` with two independent edges deleted.
[September manuscript](../paper/k7minus-six-colour/main.tex) ·
[Dvořák, Norin and Rahman](https://arxiv.org/html/2609.17760v1) ·
[Chang, Deng, Tang and Yang](https://arxiv.org/html/2609.26041v1)

## The upper bound

Choose a counterexample `G` of minimum order. Every proper minor of smaller
order that has at least three vertices and still satisfies the density
bound must fail 4-bilightness. Otherwise it has the required minor, which
lifts by replacing each contracted vertex with its connected preimage.
The already proved `4n−2` theorem gives `−7≤ρ(G)≤−3`. We use its upper
inequality only to ensure average degree less than eight. The written
proof below also uses specific arguments from that manuscript, with the
changed inequalities given explicitly. [Earlier theorem](../results/hc7_k7minus_bilight_extremal.md)

For `3≤n≤6` there are fewer than `4n−7` possible edges. At `n=7` the
hypothesis gives `K7`. An eight-vertex graph with at least 25 edges has
at most three nonedges. If two nonedges share an end, deleting that end
leaves at most one. If they form a matching of size at least two, contract
an edge between the ends of different missing pairs. This supplies both
missing adjacencies in the quotient and leaves at most one nonedge.
With at most one nonedge any seven vertices suffice. Hence `n≥9`.

### Five-separations

For a separation of order five with boundary `S`, root each closed side
at the five vertices of `S`. Its rooted density is the density of its
open side. A side is heavy if this is at least two and low otherwise.
It is 4-light if every root-free set with boundary of order at most four
has nonpositive density. Write `m=10−e(G[S])`. In a 4-light side,
density at least `ceil((m+3)/2)` supplies a `K5` with its five branch
sets rooted at `S`. Density at least two supplies five rooted bags and
two disjoint root-free helpers with at least ten of the eleven possible
adjacencies involving a helper. [Rooted clique bound, Lemma 5.6](https://arxiv.org/html/2609.17760v1) ·
[Two-helper theorem](../results/five_root_one_missing_contact.md)

We first give the separation properties of this minimum graph.

1. The side opposite a heavy side of a proper five-separation is 4-light.
2. Every proper five-separation has one low side and one heavy side. The
   heavy density is at least `m+2`.
3. There is no disjoint anticomplete pair of positive-density sets with
   boundaries of order at most five in which every five-boundary member
   is heavy.

For property 1, the reducible-fragment and extraction arguments of the
September manuscript apply before any use of the global density constant.
Here are their premises. Replacing an inclusion-maximal reducible fragment
by its rooted clique or dart preserves 4-bilightness and does not decrease
`ρ(G)`. At least three vertices remain outside the fragment, and the
replacement strictly decreases order. Thus `G` has no such fragment.
If the side opposite a heavy side contains a positive set `L` with at
most four neighbours, bilightness makes the heavy side 4-light. The side
opposite `L`, rooted at `N(L)`, must also be 4-light with nonpositive
density. The small-separation extraction in the proof of the orientation
lemma now applies to the heavy side inside this latter rooted graph. It
uses the two-helper model, Dvořák–Norin–Rahman Corollary 4.2 and their
root-forgetting rule. It produces a reducible fragment, with at least
`|L∪N(L)|≥6` vertices on the retained side. This proves property 1.
[Reduction and extraction](../paper/k7minus-six-colour/preliminaries.tex) ·
[Orientation lemma, first assertion](../paper/k7minus-six-colour/global.tex)

For property 2, write `a≥b` for the two rooted densities. Counting edges
gives

    a+b = ρ(G)+20−e(G[S]) = ρ(G)+10+m ≥ m+3.

In particular `a≥ceil((m+3)/2)≥2`. If `b≥2`, both sides are 4-light
by property 1. Take the rooted clique on the larger side and the two
helpers on the other. At each root join the two bags containing that
root. These five unions are disjoint, connected and pairwise adjacent.
The two helpers retain at least ten more adjacencies, giving `K7^-`.
Consequently `b≤1` and `a≥m+2`.

For property 3, two boundaries of order at most four are excluded by
bilightness. With just one heavy five-boundary member, the smaller
boundary and its positive set violate property 1. With two heavy
five-boundary members `A,B`, property 1 makes each of their rooted sides
4-light. The linkage part of the same orientation lemma gives five
disjoint paths between the two closed sides. Its proof uses Menger's
theorem. An intervening cut of order at most four isolates the heavy
4-light side of `B` behind a 4-light side of nonpositive density, using
property 1 for `A`. The extraction just used for property 1 excludes
such a cut. Trim the paths to their ends in the two boundaries, allowing
trivial paths at shared boundary vertices. Take the two helpers on one
side and a rooted clique on the other. The latter is available because
`m+2≥ceil((m+3)/2)` for all `m≥0`. Each path joins the two bags at
its ends and otherwise avoids both sides. This gives the forbidden
minor with the same ownership of every root and helper.
[Detailed linkage and extraction argument](../paper/k7minus-six-colour/global.tex)

### Degrees below six

We show that `G` is five-connected and has minimum degree at least six.
Deleting a vertex of degree at most four preserves the lower bound on
`ρ`. A positive pair in the resulting graph stays positive on restoration.
If a boundary grows to order five, the restored incident edge increases
its density to at least two. Property 3 excludes the pair. This contradicts
minimality and gives minimum degree at least five. For a minimum cut of
order `k≤4`, every component has the whole cut as its neighbourhood.
Bilightness gives one component of nonpositive density. Its rooted side
is internally `k`-connected with nonroot degrees at least five. The
connected interior for `k≤2`, the rooted triangle lemma for `k=3`, and
the rooted dart lemma for `k=4` make it reducible. At `k=4` there are at
least two interior vertices. Another component with the cut has at least
six vertices. This gives five-connectivity. [Small-cut proof and inputs](../paper/k7minus-six-colour/global.tex)

Let `t(xy)` be the number of common neighbours of the ends of `xy`.
Contracting `xy` gives `ρ(G/xy)=ρ(G)+3−t(xy)`. When `t(xy)≤3`, the
contraction meets the density bound. It is four-connected and every
four-cut contains the merged vertex. A dense pair witnessing failure of
bilightness therefore lifts to a positive pair with five-vertex boundaries
containing both ends of the edge. By five-connectivity both ends must
meet each open side. The lifted sides remain anticomplete and each has
at least two vertices. Property 3 forces one to have density one. In
particular, a quasi-five-connected contraction is impossible at `t≤3`,
since every dense pair in a four-connected graph exhibits a four-cut
with at least two vertices on each side.

For clarity, the following are the minor and density checks for reusing
the degree-five argument. Suppose `d(v)=5`. If `N(v)` is a clique, a
component outside `N[v]` meets all five neighbours, giving `K7^-` with
`v` and those five singletons. Otherwise choose nonadjacent `a,b∈N(v)`.
The minor `J=G−v+ab` has `ρ(J)=ρ(G)`. Take a dense pair in `J`. On
restoring `v` and deleting the added edge, a member `Y` changes density
by `k−c`, where `k=|N(v)∩Y|` and `c` is one if `ab` has an end in
`Y`, zero otherwise. This is nonnegative. Property 3 gives a member
whose new boundary has order five and density one. For it `k=c=1` and
we may take `a` as the unique neighbour of `v` in `Y`. If `|Y|≥3`,
the quasi-five-connectivity lemma makes `G/va` a contradiction at
`t(va)≤3`.

For `|Y|=2`, the two-pair argument in the cited proof contracts the two
vertices of `Y`, which have precisely three common neighbours. It uses
the density-one lifted side just established. Either the same
quasi-five-connected contraction applies, or four degree-five vertices
induce the cycle `a,c,b,v,a`. The adjacent pair `a,c` has identical
external triple `R`, and the pair `b,v` has external triple `D`. If
`|R∩D|≥2`, this cycle has a boundary of order at most four and another
vertex lies beyond it. If `R∩D` is empty, the disjoint-triples argument
contracts `av` with `t(av)=0`, and finally an edge `ar` with `r∈R`,
`t(ar)≤3`, whose contraction is quasi-five-connected. Every use of
minimality in these two-pair arguments retains `ρ≥−7`. In the remaining
case `|R∩D|=1`, the cycle has density zero and boundary `S=R∪D`. Its
opposite side has density `ρ(G)+20−e(G[S])≥m+3`. It is nonempty and is
internally five-connected when rooted at `S`. Its rooted clique combines
with the two connected sets `{a,v}`, `{c,b}`, each adjacent to every
root and to the other set. Thus this case even gives `K7`. This exhausts
the degree-five proof. [Detailed two-pair and disjoint-triples argument](../paper/k7minus-six-colour/global.tex)

### Excluding five-cuts at the lower threshold

Call a set proper if a vertex lies outside the set and its external
neighbourhood. We first prove that **every proper set with five external
neighbours has at least four vertices**. A singleton is ruled out by
minimum degree six. Let `A` have order `h=2` or `3` and boundary `S` of
size five. Then

    ρ(A) = Σ_{v∈A}d(v) − e(G[A]) − 4h ≥ 2h − binom(h,2) = 3.

Property 2 gives `ρ(A)≥m+2`, so `G[A∪S]` has at least `4h+12`
edges. For `h=2` these are at least 20 edges on seven vertices. For
`h=3` they are at least 24 edges on eight vertices. If `S` has a
nonedge `xy`, a component of the opposite side has a neighbour at every
vertex of `S` by five-connectivity. Absorb that connected component into
the singleton `x`. This adds `xy` while retaining every vertex of `A∪S`
and all edges already present there. The eight-vertex minor now has at
least 25 edges, which suffices by the initial calculation. If `S` is a
clique, choose one component of `G−S` on each side. These two connected
sets with the five singleton roots give `K7^-`. This proves the claim.
Moreover any low set with five neighbours is proper, since with empty
opposite side its density would be `ρ(G)+10+m≥m+3`.

Every proper low side `A` of a five-cut contains an end of an edge with
`t≤3`. Indeed the degree sum inequality above gives `|A|≥5`, and

    Σ_{v∈A} (d(v)+|N(v)∩S|) = 8|A|+2ρ(A) ≤ 8|A|+2.

Choose a vertex whose summand is at most eight. If its incident edges
each have at least four common neighbours, the rooted-star argument of
Lemma 5.1 gives five root bags on this side and two helpers with at
least ten contacts. It uses five disjoint paths from `S` to `N(v)`,
and trims the path whose end belongs to the central bag. By property 2
the opposite, internally five-connected side has density at least
`m+2≥ceil((m+3)/2)`. Join its rooted clique to the five bags. This would
give `K7^-`, proving the low-side assertion. [Rooted-star construction](../results/hc7_k7minus_bilight_extremal.md#5-low-density-sides-contain-low-triangle-edges)

Let `F` be the family of edges with `t≤3`. Call a proper set with
five neighbours an `F`-fragment if its boundary contains an edge of `F`.
Each edge of `F` belongs to the boundary of a density-one `F`-fragment
by the contraction argument above. If there is a five-cut, take its low
side and apply the low-side assertion to obtain an edge of `F`. We can
therefore choose an inclusion-minimal low `F`-fragment `A`. It is also
minimal among all `F`-fragments. Indeed any heavy `F`-fragment strictly
inside it is disjoint and anticomplete to the heavy opposite side of `A`,
contradicting property 3. Apply the low-side assertion once more to
obtain an edge of `F` meeting `A`. Both ends lie in `A∪N(A)`, and both
belong to a five-cut by the contraction argument. The end lemma, whose
only graph hypotheses are five-connectivity and the four-vertex minimum
for proper five-fragments proved above, excludes precisely this
configuration. Hence `G` is six-connected. [End lemma, Lemma 6.1](../results/hc7_k7minus_bilight_extremal.md#6-the-end-argument-excludes-every-five-cut)

### Finishing the minor

Every edge has at least four common neighbours. Otherwise contracting it
retains `ρ≥−7` and five-connectivity, hence 4-bilightness, contrary to
minimum order. With minimum degree six and average degree below eight,
some vertex has degree six or seven. In the former case Lemma 7.1 of
the September proof applies to this six-connected graph of order at least
nine. It gives `e(G)≤4n−9`, a contradiction. In the latter case the
seven-vertex neighbourhood has minimum degree at least four. Contract
one component outside the closed neighbourhood and delete any remaining
components. Six-connectivity makes the contracted vertex adjacent to at
least six of the seven neighbours, while the original vertex sees all
seven. The nine-vertex quotient lemma gives `K7^-` and the component is
its connected preimage. This proves the upper bound.
[Degree-six lemma](../results/hc7_k7minus_bilight_extremal.md#7-the-six-connected-degree-six-calculation) ·
[Nine-vertex quotient lemma](../results/hc7_k7minus_degree7_quotient_hand_proof.md)

## Sharpness at every order from eight

Take `H=K_{2,2,2,2}`. It has eight vertices and 24 edges. Seven
singleton branch sets in `H` miss three matching edges. If all eight
vertices occur in seven bags, precisely one bag is a pair of adjacent
vertices from distinct parts. The two untouched parts still supply two
missing edges between singleton bags. Thus `H` has no `K7^-` minor.

Fix a four-clique `T` in `H`. Add `n−8` independent vertices, each with
neighbourhood exactly `T`. The resulting graph has `24+4(n−8)=4n−8`
edges. An added vertex cannot be a singleton branch set in a `K7^-`
model because every target vertex has degree at least five. In a larger
branch set it has a neighbour there in `T`. Deleting the added vertex
keeps the bag connected, as its neighbours in the bag form a clique,
and that same neighbour in `T` preserves every contact to another bag
previously made through the deleted vertex. Repeating this deletion
would give a model in `H`.

Finally a set consisting only of added vertices has density zero. Thus
both members of a disjoint anticomplete positive pair would meet `H`.
Their intersections with `H` would be nonempty anticomplete sets in a
six-connected graph. The external neighbourhood in `H` of the first
intersection has order at least six and lies outside the first member.
This excludes such a pair with both boundaries of order at most four,
proving 4-bilightness. The eight-vertex example itself is six-connected.
The larger examples have a four-cut. The exact extremal function at
each order claimed here is for the 4-bilight class. ∎
