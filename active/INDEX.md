# Current proof work

**Role:** navigation only. The authoritative status is the
[research ledger](../RESEARCH_LEDGER.md).

## Primary target

[Hadwiger's conjecture for `t=7`](hc7_c21_rooted_density_construction.md#4-what-remains-towards-hc7)

> Every finite graph with no `K_7` minor is six-colourable.

**Status:** conjectural target. The current construction uses a spanning
`K7^-` model in the original minimum counterexample, at every minimum degree.

Selected audited inputs:

- [Two-vertex separations of the complement](../results/hc7_adjacent_root_join_reduction.md).
  A minimum counterexample already has a spanning model with two singleton
  deficient bags whenever its complement fails three-connectivity.
- [Two induced paths at the missing edge and their actual contraction colourings](../results/hc7_spanning_deficient_shores.md).
  This deduction obtains the initial model from C21. After minimizing the two
  deficient branch sets, all exterior neighbours of the interior of either
  path belong to a single common branch set.
- [Two vertices of the fifth row separate an interior from four bags](../results/hc7_interior_path_two_gates.md).
  The separated region has neighbours in a unique fifth external bag,
  including at least three different vertices of that bag.
- [Common neighbours of any pair on a deficient path](../results/hc7_edge_shore_common_neighbour_separator.md).
  A separating subset or a vertex with four neighbours inside the common
  neighbourhood gives seven complete bags or a spanning model with both
  deficient shores singletons.
- [Two nonadjacent roots over a complete join](../results/hc7_two_root_join_reduction.md).
  In a minimum counterexample the complement stays connected after deleting
  the ends of any of its edges. This excludes an entire class of singleton
  cores for all root attachments.

Immediate barriers:

A shorter model or an extending colouring of the original graph is still
required. At two singleton shores the remaining six-chromatic core has
connected complement. Its colouring must omit a colour at each root, or its
attachments must give seven clique-minor bags. The [technical frontier](hc7_c21_rooted_density_construction.md#4-what-remains-towards-hc7)
gives the precise open inference and the scope of the rank examples.

## Conditional routes

- [Degree-seven constructions and the split neighbourhood](hc7_c21_rooted_density_construction.md#next-attack-the-split-clique-neighbourhood).
  The two-triangle case is closed. The four-contact split-clique case remains open.
- [Five-connected equality theorem](../paper/k7minus-six-colour/fiveconnected.tex)
  and [complete manuscript](../paper/k7minus-six-colour/main.pdf).
  The unique five-connected exception at `4n−8` edges is `K2,2,2,2`.
- [Lean verification and outstanding formal hypotheses](../paper/k7minus-six-colour/lean/README.md).

## Completed theorem and current application laboratory

- [Universal bipartite contractibility](../results/bipartite_contractibility_via_matroid_reduction.md),
  with [two](../results/bipartite_contractibility_via_matroid_reduction_audit.md)
  [separate internal audits](../results/bipartite_contractibility_via_matroid_reduction_second_audit.md):
  every bipartite scheme has its fully rooted target minor.
- [Universal bipartite contractibility manuscript](../paper/bipartite-contractibility/main.tex).
- [Exact application boundary and prior constructions](bipartite_contractibility_frontier.md#exact-application-boundary):
  the independent flow-minor proof, the restrictions on further applications,
  and the preserved earlier results.

## Completed C21 campaign and immediate work

- [Every `K7^-`-minor-free graph is six-colourable](../results/hc7_k7minus_bilight_extremal.md):
  the original written proof of C21 via the 4-bilight `4n-2` theorem,
  with [two](../results/hc7_k7minus_bilight_extremal_audit.md)
  [separate internal audits](../results/hc7_k7minus_bilight_extremal_second_audit.md).
- [Construction, exact dependencies and HC7 boundary](hc7_c21_rooted_density_construction.md):
  the new helper and global end arguments, retained barriers and elementary
  quotient lemma.
- [Complete C21 manuscript](../paper/k7minus-six-colour/main.tex), with
  [PDF](../paper/k7minus-six-colour/main.pdf) and a
  [separate internal audit](../paper/k7minus-six-colour/main_audit.md).
- [Externally resolved C19](hc7_c21_rooted_density_construction.md#1-changed-external-input):
  Dvořák–Norin–Rahman's result is an explicit external input.

## Parked routes

These retain their exact mathematical scopes and receive no parallel
discovery allocation. The old C19 and C21 constructions are historical;
their incomplete local mechanisms are not claimed as consequences of closure.

- [Five-connected six-chromatic augmentation](hc7_k44_closure_frontier.md#75-a-neighbourhood-contact-construction):
  the broader target seeks `K7-2K2` in every such graph with
  minimum degree at least six and order at least seven. This unproved
  theorem would close all C19; its construction and direct barriers
  are in the linked frontier.
- [Earlier critical-host construction](hc7_k44_closure_frontier.md#7-the-critical-host-global-construction):
  its boundary-colouring obligations and failed model exchanges remain
  available; the selected construction is linked above.
- [Quantitative star contractions](quantitative_star_contraction_frontier.md):
  the released linear list bound supersedes the former payoff and makes
  existential R vacuous if accepted. No contraction construction follows;
  the density target remains unproved. The route stays parked.
- [Fully rooted K5 contractibility](k5_contractibility_frontier.md):
  an independent theorem target and alternative extraction step in C19.
  The global construction and the remaining C19 implications are open.
- [T44](hc7_k44_closure_frontier.md): every seven-connected graph with a
  `K_{4,4}` minor has a `K_7^-` minor. This structural statement remains open; C21 now follows by another route.
- [Exceptional-centre critical-host refinement](hc7_k7minus_seven_exceptional_frontier.md)
  and [six-connected density programme](hc7_k7minus_sixconnected_4n_sparse_threecut_frontier.md)
  are preserved historical programmes; the global density target is now
  subsumed by the completed theorem.
