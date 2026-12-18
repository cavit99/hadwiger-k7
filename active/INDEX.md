# Current proof work

**Role:** navigation only. The authoritative status is the
[research ledger](../RESEARCH_LEDGER.md).

## Primary target

[Hadwiger's conjecture for `t=7`](hc7_c21_rooted_density_construction.md#4-what-remains-towards-hc7)

> Every finite graph with no `K_7` minor is six-colourable.

**Status:** conjectural target. The current construction uses a spanning
`K7^-` model in the original minimum counterexample, at every minimum degree.

Selected audited inputs:

- [Minimum spanning model and contraction colourings](../results/hc7_spanning_deficient_shores.md).
  The deficient bags are induced paths with a forced odd list obstruction.
- [Complement separators and edge-contraction colour classes](../results/hc7_stable_set_join_reduction.md).
  Clique separators are excluded. Clique-minus-one-edge separators give rank `(1,1)`.
- [Two roots outside their common neighbourhood](../results/hc7_two_root_independent_omissions.md).
  The bipartite case closes when the roots are connected there or every component missing both is a singleton.
- [Distinct fifth rows](../results/hc7_distinct_interior_rows.md).
  The exceptional bag at each interior is endpoint-private.
- [Short-interior linear forest](../results/hc7_short_interior_linear_forest.md)
  and [induced gated row path](../results/hc7_gated_row_spine.md).
  Paths of length two or three have a linear forest on their row neighbours
  and, after row minimization, at least four private-row neighbours of the gated region.
- [Common-neighbour separators](../results/hc7_edge_shore_common_neighbour_separator.md).
  The codegree set of a path pair is subcubic, excludes a `K4` minor
  and contains no separator of the pair deletion.
- [Edge-shore rank change](../results/hc7_edge_shore_three_connections.md)
  and [codegree and rooted density](../results/hc7_edge_shore_codegree_density.md).
  Among ranks `(1,2)` and `(2,2)`, a five-chromatic edge deletion survives
  only at `(1,2)` and minimum degree seven or eight.
- [Seven-vertex cuts in `7`-contraction-critical graphs](../paper/seven-cuts-k7/main.pdf)
  ([Zenodo DOI: 10.5281/zenodo.25396435](https://doi.org/10.5281/zenodo.25396435) ·
  [Lean 4.35 & RUP guide](../paper/seven-cuts-k7/README.md)).
  Every seven-cut in a `7`-contraction-critical graph leaves two components, one a single vertex of degree seven — forcing `8`-connectivity whenever `δ(G)≥8` and giving the exact edge-contraction `7`-connectivity criterion (superseding the earlier component-only reductions below).
- [Seven-cut structure and disk-side extension](../results/hc7_seven_cut_components.md).
  Each cut leaves exactly two components. A nonsingleton disk side at nonadjacent roots gives a colouring.
- [Bipartite-component exclusion](../results/hc7_seven_cut_bipartite_components.md)
  and [triangle-free odd-cycle exclusion](../results/hc7_seven_cut_triangle_free_odd_cycle.md).
  Together they force a triangle in each nonsingleton seven-cut component.
- [Surface precolouring, low-genus obstructions and logarithmic treewidth at δ≥8](../results/hc7_surface_precolouring_and_treewidth.md).
  Closes 1-apex Euler genus `≤2` and projective-planar-plus-independent-set hosts, forces Euler genus `≥3` after any nonedge deletion, and proves `tw(G)≤c log(n+1)` whenever `δ(G)≥8`.
- [Unconditional logarithmic treewidth, adjacent-apex disk bound and `N_1/N_2` piece bound](../results/hc7_unconditional_log_treewidth.md).
  Closes the `δ=7` adjacent-apex planar disk (`|W|≤109|C|−324`), proving `tw(G)≤c_0 log(n+1)` unconditionally for every minimum host, an explicit order bound `N(W)` at bounded width, and `|V(F_i)|≤7|X_i|` on `N_1` and `N_2`.
- [Spherical piece-to-vortex bound, bounded-crossing bounds, sharp exterior-path thresholds and Rung 2 barriers](../results/hc7_spherical_piece_and_vortex_bounds.md).
  Proves `|V(F_i)|≤max{650,2β(β+1)}|X_i|` on `S_0` (completing `X_i≠∅` across all `{S_0,N_1,N_2}`), linear order bounds for bounded-crossing hosts, sharp `(3,2,1)` metric-separated exterior-path thresholds, and explicit multicuff, unrooted-cross and deep degree-9 forced-trace barriers.
- [Klein-bottle tangle elimination and bounded independent-deletion hosts](../results/hc7_klein_bottle_tangle_elimination.md).
  Proves a fixed 4-connected Klein-bottle triangulation `T` forces `N_2`-embeddability or `K_7` in weakly 4-connected hosts, eliminating `N_2` completely from all high-order tangles of 7-connected `K_7`-minor-free graphs, plus bounded order after arbitrary fixed independent+edge deletions to fixed genus.
- [Projective-plane tangle elimination and sphere-only high-order tangles](../results/hc7_projective_plane_tangle_elimination.md).
  Proves a fixed projective-plane triangulation `P` is excluded from every 7-connected `K_7`-minor-free graph, giving a fixed representativity threshold `R_1` and restricting every sufficiently high-order Dvořák–Thomas Theorem 28 tangle arrangement of every 7-connected `K_7`-minor-free graph (and minimum `HC_7` host) strictly to the sphere `S_0` (sharp by `K_2 \vee H`).
- [Constant treewidth and bounded order for `HC_7`, structural `δ≥8` width bound, and dispersed two-apex planarity](../results/hc7_constant_treewidth_and_bounded_order.md).
  Proves WQO-free, unconditionally computable constants `C, N` (bypassing KTW 2.8 via GSW 6.2 + KTW 11.4 post-Claim-1) such that every minimum `HC_7` host (including `δ=7`) has `tw(G)≤C` and `|V(G)|≤N` (Theorem A), every 7-connected `K_7`-minor-free graph with `δ≥8` has `tw(G)≤C` (Corollary A.3), and two dispersed apices on `S_0` force global two-apex planarity (Theorem 3), plus linear nested-triangle patch bounds (Theorem 1), 4-vertex common-neighbour cap `97` (Proposition 4), and the single-dispersed-vertex dichotomy (Theorem 9).
- [High-order tangles in seven-connected `K_7`-minor-free graphs force two-apex planarity](../results/hc7_high_order_tangle_two_apex.md).
  Proves purely structurally (no colouring assumptions, no WQO) that there is an absolute integer `Θ` such that every 7-connected `K_7`-minor-free graph with a tangle of order `≥Θ` (equivalently `tw(G)≥3Θ`) is globally two-apex planar, closing the entire high-order tangle half of Norin–Thomas (2010) via annular minimal separators, deletion-robust Euler curvature, spider packing + flow augmentation, and a 104-rung circular ladder into Norin–Thomas Theorem (10.2).
- [Bounded-treewidth two-apex planarity and Norin–Thomas for `K_7`](../results/hc7_bounded_treewidth_two_apex.md).
  Proves purely structurally (no WQO) an explicit bound `N_0(w)` such that every 7-connected `K_7`-minor-free graph with `tw(G)≤w` and `|V(G)|≥N_0(w)` is two-apex planar (Main Theorem, bypassing printed KNTW (L6) with a self-contained return lemma), yielding finiteness of 7-connected `K_7`-minor-free graphs with `δ≥8` (Corollary 4), a 4CT bounded-order proof of `HC_7` (Corollary 5), and—combined with the high-order tangle theorem—Full Norin–Thomas for `K_7`: every 7-connected `K_7`-minor-free graph on `≥N_7=N_0(max{1,3Θ-1})` vertices is two-apex planar (Corollary 6).

Immediate barriers:

- [Extremal two-root Kempe colouring](../barriers/hc7_two_root_kempe_minimum.md).
  A globally minimizing colouring has all five two-colour paths and needs two exchanges to extend.
- [All five edge paths on a fixed quotient class](../barriers/hc7_fixed_edge_colour_class.md).
  Recolouring the entire five-chromatic remainder can preserve all five locks.
- [Dense singleton core with a five-cut](../barriers/hc7_dense_singleton_core.md).
  Density and a disjoint near-complete minor can coexist with a five-cut and a six-colouring.
- [Prescribed singleton pivot](../barriers/hc7_edge_shore_prescribed_pivot.md).
  Universal palettes in one quotient colouring alone do not force either prescribed pair.

## Conditional routes

- [Degree-seven neighbourhood families](hc7_c21_rooted_density_construction.md#which-supergraphs-of-the-four-minimal-neighbourhoods-are-excluded)
  and the [split-clique construction](hc7_c21_rooted_density_construction.md#next-attack-the-split-clique-neighbourhood).
  The two-triangle theorem allows arbitrary cross edges. The [three-response theorem for H₂](../results/hc7_h2_three_pairs_facial_paths.md)
  and [audited H₂/H₃ degree and induced-path bounds](../results/hc7_h2_h3_degree_and_path_bounds.md)
  force `d(0),d(1),d(2)≥9`, `d(3),d(4)≥8` in H₂ and `≥8,8,9,9` on the four-clique in H₃. All four edge-minimal families remain open.
- [Native HC₇ / KT / Jørgensen oracle suite](experiments/hc7_hunter/README.md),
  [generalized Jørgensen-$K_7$ finite census ($n\le14/15$)](experiments/hc7_jorgensen7_census/FINDINGS.md),
  [adjacent-apex disk & flat-torus probe](experiments/hc7_rung1_disk_probe/README.md),
  [Rung 2 vortex-vs-nest reconnaissance](hc7_rung2_vortex_nest_working.md),
  [Klein-bottle & projective-plane tangle notes](hc7_n2_tangle_elimination_working.md),
  [held surface/treewidth paper bullets](hc7_surface_treewidth_paper_notes.md),
  and remaining Wave 1–2 unaudited working drafts:
  [short shores & δ=9](hc7_higher_rank_shores_working.md),
  [structural H₁](hc7_w2_h1_structural_working.md),
  [reconfiguration & two-root bipartite closure](hc7_w2_reconfig_edgelock_working.md).
- [Five-connected equality theorem](../paper/k7minus-six-colour/fiveconnected.tex)
  and [complete manuscript](../paper/k7minus-six-colour/main.pdf).
  The unique five-connected exception at `4n−8` edges is `K2,2,2,2`.
- [Lean 4 complete formalisation](../paper/k7minus-six-colour/lean/README.md) (`85` modules, `0` `sorry`s, `0` custom axioms).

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

- [World A/B structural pullbacks](../archive/hc7_world_ab_all_order_probes/README.md)
  preserve all-order partial closures, contraction barriers and finite verifiers.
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
