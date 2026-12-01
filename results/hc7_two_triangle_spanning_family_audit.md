# Independent audit of the spanning two-triangle family

## Verdict

GREEN for the [spanning-family theorem](hc7_two_triangle_spanning_family.md),
SHA-256 `d46ca71ddc36db83c73261b4767612a985b30f57063d4052ba36650449dc64f8`.
This separate internal audit covers a finite simple seven-connected graph of
chromatic number at least seven, with the seven neighbours of a vertex
consisting of a universal neighbour and two disjoint triangles. The proof
allows every pattern of edges between those triangles and makes no
proper-minor colouring assumption.

## The separation and its two outcomes

I reconstructed the positive-cross-edge case by deleting `u,r,p,q` from the
original graph, where `pq` crosses the two triangles. Call the result `L`.
Its order is at least four since all four other triangle vertices remain,
and deletion of any two more vertices leaves a connected graph by
seven-connectivity. Hence `L` is three-connected. If a separation of `L`
of order three had an open side `Y` missing the four roots, the only edges
from `Y` to the rest of the original graph could go to the three separator
vertices or to `r,p,q`. The vertex `u` survives their deletion outside
`Y` because its neighbourhood is exactly specified. These six deletions
cannot disconnect `G`. The test uses the open side, so it covers roots
lying on the separator.

The published input requires a three-connected graph and a spread-out set
of at least four vertices. Its definition of spread out requires a root
on each open side of every order-three separation. The input gives
planarity of the graph obtained by adjoining an apex with exactly the
root set as its neighbours when no rooted four-clique exists. In this
instance that graph is the induced graph `G-{r,p,q}`, with `u` restored
and no other vertex, edge, or completion edge to account for.
[Martinsson and Steiner, Lemma 3.1 and preceding definition, p. 3](https://arxiv.org/pdf/2209.00594)

In the rooted-minor outcome, each of the four bags contains exactly one
root because the bags are disjoint and there are only four roots. Each
sees the singleton `r` and the singleton `u` at that root. Roots of the
first remaining pair see `p`; roots of the second see `q`. Thus the
connected bag `{p,q}` sees all four. The singletons and this bag see one
another inside the clique `{u,r,p,q}`. All four deleted vertices have
been assigned once.

## The three-colour extension test

In the planar outcome four colours suffice on `G-{r,p,q}`, and three
cannot suffice since the three deleted vertices cost at most three new
colours. In any four-colouring let `Z` be a class disjoint from the common
neighbourhood of the deleted triangle. Move each vertex of `Z` adjacent
to `r` to one of two fresh colours reserved for a nonneighbour among
`p,q`. Such a nonneighbour exists for every moved vertex. Even vertices
moved to the same colour are independent since they came from `Z`.
Restoring `p,q` in their respective fresh colours and `r` in the old
colour of `Z` is proper on all of `G`. The chromatic hypothesis excludes
this possibility for **every** four-colouring. The common neighbourhood
is therefore colourful in a four-chromatic graph, precisely the hypotheses
of Theorem 1.3. Its four connected pairwise adjacent bags each have an
actual common neighbour of the triangle. Appending that triangle as
three singletons completes the model. This is also the palette argument
of the repository's three-apex theorem. [Martinsson and Steiner, Theorem 1.3, p. 2](https://arxiv.org/pdf/2209.00594) · [Three-apex theorem](hc7_three_apex_planar_endgame.md)

## Dependency and scope

For the zero-cross-edge case I checked the original-host conclusion of
the [anticomplete-triangle theorem](hc7_two_triangle_case_closure.md)
at SHA-256 `4d28c778b4eb668a0b322f6f8b989af75aaab510aad9ced7f7a141722349b1d4`.
Its [whole-chain audit](hc7_two_triangle_case_closure_audit.md) has SHA-256
`fc61cb80481282242ce704d1ffb319fa33c29f308605bb7b4ac1725d473c7c47`.
I recomputed the four direct mathematical dependency hashes listed there
and they match. I rely on that audited theorem for this case. Deleting
cross edges in the positive case could lower chromatic number or
connectivity; the reviewed proof instead works in the original host.

The spanning family requires a universal neighbour. The split-clique
example and the three minimal complements-of-blow-ups specified in the
degree-seven problem all lack one. No unrestricted closure of those
four families follows. I found no unresolved gap within the stated
theorem. The earlier anticomplete theorem, the Four Colour Theorem and
the cited Martinsson–Steiner results are the inputs. There is no finite
extrapolation or induction on a minor.
