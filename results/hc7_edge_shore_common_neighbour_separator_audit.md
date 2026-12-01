# Independent audit of the common-neighbour separator theorem

## Verdict

GREEN.

I reconstructed the general theorem and the deficient-path application
before reading the pinned source, then checked its proof line by line.
The SHA-256 of the [audited proof](hc7_edge_shore_common_neighbour_separator.md)
is

    168b1746f69b4f9360e6590cf8e47c3e9c1509c24dc986a6f59cae434c0b0506

The proof gives the five spanning bags in the original graph under either
stated hypothesis. The path corollary holds for every pair of distinct
vertices of either nonsingleton deficient shore.

## Choice of four roots

At order at most three, at least two of the five clique-model bags avoid
the separator. Connectivity puts each in a single open side and their
mutual edge puts them on the same side. Every bag meeting the opposite
closed side must meet the separator. Thus a small side of order $j$ meets
at most $j$ bags. Of the ten chosen edges, one for each bag pair, it can
contain both endpoints of at most $\binom{j}{2}$. Three small sides of
order at most three therefore miss at least one of those edges.

I checked both corner orientations. For the intersection corner a bag
wholly in the first separation's large open side still lies wholly in
the large open side of the corner. Consequently, if the corner's order
were below $k$, its small side would contain the previously selected free
$k$-set. Corner submodularity gives order at most $k$ for the union.
If the union had the reverse orientation, its opposite closed side,
together with the two original small sides, would cover every edge.
This contradicts the ten-edge count. The union is small and its order
is exactly $k$ by freeness. These facts also cover $k=0$. Repeated
unions over the finite candidate set justify extending the same free
set by one root, up through four roots.

## Projection of the five bags through the rooted obstruction

I checked Theorem 15 and the definitions of all six obstruction classes
against the authors' paper. Each is a spanning-supergraph obstruction
with a planar base containing the four nominated vertices. Each added
clique attaches to its own base triangle. The finite bases in classes
A–C are planar, and the additional nominated vertices in E and F fit
along the specified outer edges. [Fabila-Monroy and Wood, Sections 2, 6
and 7](https://arxiv.org/pdf/1102.3760)

If a model bag meets the base, every excursion of a path inside the
bag through an added clique can be replaced in the base by an edge
of its attachment triangle, or omitted when both ends are the same.
If an interbag contact uses the added clique, each participating bag
has a vertex in that triangle, including when the other endpoint is
already on the triangle. The two vertices are distinct by disjointness
and their triangle edge restores the contact. Thus if all five bags met
the base, their traces would form a $K_5$ minor there. The contradiction
uses planarity of the containing base. It does not require any triangle
edge to be an edge of the original graph. A bag avoiding the base is
connected and lies wholly inside one added clique. Its triangle then
gives a small complementary side of order three containing all four
nominated roots, contradicting freeness.

## The fifth bag and the path application

In the separating-set case the five original bags remain together after
deleting $S_0$, since their union is connected and avoids $C$. For the
chosen different component $E$, its actual neighbourhood $S=N_J(E)$
lies in $C$ and has size at least five. The principal component $D$ of
$J-S$ has no neighbour outside $D\cup S$. Any low-order separation on
$D\cup(S-\{c\})$ putting the remaining terminals in its small side
would therefore separate its nonempty opposite open side from $E$ in
$J$ after deleting at most the three separator vertices and $c$.
The four roots supplied by the lemma all touch $E$. Reserving $c$ gives
a disjoint connected fifth bag $E\cup\{c\}$ that touches both poles.

In the degree condition the centre $c$ itself belongs to $C$ and its
four selected neighbours also lie in $C$. The graph $J-c$ is
four-connected and the five-bag model still lies in $J-C$. Its opposite
open side prevents a small side of order at most three from containing
any open-side vertex, so the four prescribed neighbours work. The
singleton $\{c\}$ supplies all four edges to their bags. In both cases
growing the five connected bags through unused vertices preserves their
contacts and leaves the poles outside them.

For any two vertices of the same deficient path, the four endpoint-private
rows avoid their entire common neighbourhood. The opposite deficient
bag also avoids it, so these five bags witness the prerequisite minor.
Adjacent poles complete a $K_7$. Nonadjacent poles give a spanning model
of sorted orders $(1,1)$, strictly smaller since the old shore has at
least two vertices. The connectivity conclusion for every subset of
$C$ gives both connectivity of $J-C$ and a neighbour there for each
vertex of $C$. Each pole also has a neighbour there, using a private row
at an end or the path neighbour on the side away from the other pole at
an interior vertex. This verifies each adjacency when a putative $K_4$
model in $C$ is combined with $J-C$. The final three-colouring follows
componentwise from the maximum-degree bound and Brooks' theorem, with
odd cycles three-colourable directly.

## Scope

The argument is unconditional for finite graphs satisfying the stated
hypotheses and uses the published rooted-minor characterization. The
surviving case permits a connected complement and a subcubic common
neighbourhood with no $K_4$ minor. Whether every nonsingleton deficient
shore can be eliminated, and whether $HC_7$ holds, remain open.
