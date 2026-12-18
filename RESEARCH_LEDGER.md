# Hadwiger `K_7` research ledger

**Last updated:** 18 December 2026. This is the sole authority for current
research status. Internal audits are not external peer review.

**Standing.** The [seven-vertex cuts preprint](paper/seven-cuts-k7/main.pdf)
([Zenodo v1](https://doi.org/10.5281/zenodo.25396435)) proves that every
seven-vertex cut in a `7`-contraction-critical graph leaves two components, one
of which is a single vertex of degree seven (refining Mader's `7`-connectivity
theorem at the sharp `k = 7` boundary beside Yu's `8`-connectivity for
`k >= 8`), yielding `8`-connectivity whenever `delta(G) >= 8`, the exact
edge-contraction `7`-connectivity characterisation, and the separating-set
bound `alpha(G[T]) <= |T| - 4` for `k >= 7`. The Section 6 finite check replays
all 103 RUP certificates and 7 minor-model checks in ~17 seconds via
[supplement/check.py](paper/seven-cuts-k7/supplement/check.py), and the
[Lean 4.35 formalisation](paper/seven-cuts-k7/README.md) (`1,429` modules,
`0` `sorry`s, independently kernel-replayed via `leanchecker --fresh` under
`[propext, Classical.choice, Quot.sound]`) verifies the main theorem, both
connectivity corollaries and the palette bound conditional on explicit cited
external theorems.

The [seven-colour preprint](paper/k7-seven-colour/main.pdf)
([Zenodo v1](https://doi.org/10.5281/zenodo.25137601))
proves seven-colourability at every order under exclusion of a `K_7` minor.
Its [Lean proof](paper/k7-seven-colour/lean/SevenColour.lean) takes seven
literature results as hypotheses. The six-colour target `HC_7` and T44 are not proved.

Norin–Totschnig Conjecture 21
has a [complete 16-page manuscript](paper/k7minus-six-colour/main.pdf)
([arXiv:2612.04223](https://arxiv.org/abs/2612.04223) · [Zenodo v3](https://doi.org/10.5281/zenodo.24781664)) with separate
hash-pinned internal audits and a **100% Lean 4 formalisation** (`85` modules,
`0` `sorry`s, `0` custom axioms): every finite `K_7^-`-minor-free graph is
six-colourable, every 4-bilight graph with `e >= 4n - 7` (`n >= 3`) contains
`K_7^-` (sharp at `4n - 8` for all `n >= 8`, settling Dvořák–Norin–Rahman
Conjecture 1.5 with five edges to spare), and every five-connected graph on
`n >= 6` vertices with `e >= 4n - 8` contains `K_7^-` unless isomorphic to
`K_{2,2,2,2}` (sharp at `4n - 9` otherwise, attained by `K_3 \vee C_{n-3}`).
Conjecture 19 was resolved externally by Dvořák–Norin–Rahman.
The Norin–Thomas large-graph structural theorem at `t = 7` (every
seven-connected `K_7`-minor-free graph on at least `N_7` vertices is two-apex,
with its degree-8 finiteness, Hadwiger `t = 7` finite-order, and sharp
`5n - 15` extremal corollaries) has a
[complete 44-page manuscript](paper/k7-seven-connected-two-apex/main.pdf)
([arXiv:2612.07532](https://arxiv.org/abs/2612.07532)) with
six figures, a separate hash-pinned internal audit and a **complete,
unconditional Lean 4 (v4.35.0) formalisation**. The five declarations in
`Paper2.Integration` (`theorem_1_1`, `corollary_1_2`, `corollary_1_2_strong`,
`corollary_1_3` and `corollary_1_4`) compile with zero external theorem
premises. Corollary 1.3 discharges `h4CT` using `FourColorPlanarity` pinned at
`20fa34599f5189dd569d96dd22f306c94ab1c446` and Dunpeng Cai's Apache-2.0
graph-to-map transfer in `Paper2/ExtBridges/FourColor/`. At Paper 2 Lean
commit `5fd651dd`, `lake env lean --trust=0 VerifyIntegrated.lean` audited
34,945 Paper 2 declarations with zero warnings, zero `sorry`s, zero custom
axioms and dependencies restricted to `[propext, Classical.choice, Quot.sound]`.
`leanchecker` replayed the four-colour bridge and final assembly in 21.96 s.
[Manuscript audit](paper/k7-seven-connected-two-apex/main_audit.md) ·
[Lean verification guide](paper/k7-seven-connected-two-apex/lean/README.md).
The local Zenodo/arXiv release bundle has been refreshed for this revision.

OpenAI's general Hadwiger counterexample for large `t` now has a public Lean
formalisation; its examples have independence number at most two and contain
literal `K_7` at sufficiently large order, leaving `t = 7` open.
[Formalisation](https://github.com/EdouardBonnet/hadwiger-counterexample) ·
[October release review](archive/openai_math_review_2026-10-07/README.md)

## Three-level frontier

1. **Global obligation.** Prove that every `K_7`-minor-free graph is
   six-colourable. In a hypothetical minimum counterexample `G`, C21 gives a
   spanning `K_7^-` model with one missing adjacency. Its complement has no
   clique separator, and a separator inducing a clique minus one edge gives two
   singleton deficient shores; above singleton rank the complement is
   three-connected. Every six-chromatic two-vertex deletion (including every
   nonedge) leaves Euler genus at least three, **no seven-connected
   `K_7`-minor-free graph has a sufficiently representative Klein-bottle or
   projective-plane minor** (restricting every sufficiently high-order
   Dvořák–Thomas Theorem 28 tangle arrangement strictly to the sphere `S_0`),
   and **every minor-minimal counterexample to `HC_7` (including at
   `delta(G) = 7`) satisfies `tw(G) <= C` and `|V(G)| <= N` for unconditionally
   computable, WQO-free constants `C, N`** (Theorem A); moreover, purely
   structurally and WQO-free, **every seven-connected `K_7`-minor-free graph on
   at least `N_7` vertices is two-apex planar** (Corollary 6 of the
   bounded-treewidth theorem, combining the high-order tangle threshold
   `tw(G) >= 3 Theta` with the explicit bounded-width bound `N_0(w)` —
   establishing Norin–Thomas for `K_7`), **only finitely many seven-connected
   `K_7`-minor-free graphs have `delta(G) >= 8`** (Corollary 4), and **no
   counterexample to all-order `K_7`-Jørgensen exists through `n <= 14`** (and
   no `delta >= 8` `K_7`-minor-free graph through `n <= 15`).
   [Bounded-treewidth & Norin–Thomas for `K_7`](results/hc7_bounded_treewidth_two_apex.md) ·
   [High-order tangle two-apex theorem](results/hc7_high_order_tangle_two_apex.md) ·
   [Constant treewidth & bounded order](results/hc7_constant_treewidth_and_bounded_order.md) ·
   [Projective-plane tangle elimination](results/hc7_projective_plane_tangle_elimination.md) ·
   [Klein-bottle tangle elimination](results/hc7_klein_bottle_tangle_elimination.md) ·
   [Complement-separator theorem](results/hc7_stable_set_join_reduction.md) ·
   [Surface & treewidth theorem](results/hc7_surface_precolouring_and_treewidth.md) ·
   [Unconditional logarithmic treewidth](results/hc7_unconditional_log_treewidth.md) ·
   [Spherical piece & vortex bounds](results/hc7_spherical_piece_and_vortex_bounds.md)
2. **Conditional refinement.** Minimize the sorted shore orders in the
   original host. The shores are induced paths. Any two interiors use distinct
   fifth rows, each gated interior has an endpoint-private exceptional bag, and
   at length two or three the interior row neighbours induce a linear forest
   with a gated path of at least four private-row neighbours. At rank `(2,2)`
   both edge deletions are six-chromatic; at `(1,2)` a five-chromatic edge
   deletion survives only at minimum degree seven or eight.
   [Minimum spanning model](results/hc7_spanning_deficient_shores.md) ·
   [Technical frontier](active/hc7_c21_rooted_density_construction.md#4-what-remains-towards-hc7)
3. **Immediate laboratory.** At nonadjacent singleton shores, separate omitted
   colour classes leave a five-chromatic graph after deleting their union.
   Outside the common neighbourhood, the bipartite case closes when the roots
   are connected there or all components disjoint from them are singletons.
   Minimising marked neighbours can leave one, with all five two-colour paths;
   at a sparse edge, all five paths can persist across every five-colouring of
   a fixed remainder while a different quotient class frees an endpoint. The
   open step is Rung 4 (GMST-free all-order `HC_7` / `K_7`-Jørgensen): pushing
   past the finite-order threshold `N_7` to all finite graphs (e.g. via
   all-order 3-apex planar and split-planar 2-apex pullbacks plus 7-cut /
   contractible-edge reductions).
   [Two-root theorem](results/hc7_two_root_independent_omissions.md) ·
   [Extremal nonedge barrier](barriers/hc7_two_root_kempe_minimum.md) ·
   [Fixed-class edge barrier](barriers/hc7_fixed_edge_colour_class.md)

### Current strategic path to `HC_7` (three-rung programme)

Rather than accumulating further local degree-seven or single-colouring shore
lemmas, current `HC_7` work follows the global decomposition bridge opened by
[hc7_surface_precolouring_and_treewidth.md](results/hc7_surface_precolouring_and_treewidth.md)
and [hc7_unconditional_log_treewidth.md](results/hc7_unconditional_log_treewidth.md)
(exploiting that `K_7` embeds on both `S_1` and `N_3`, restricting
Dvořák–Thomas Theorem 12 pieces strictly to `{S_0, N_1, N_2}` with zero major
apices on `N_1` and `N_2`):

1. **Rung 1 (CLOSED — GREEN audited):** Adjacent-apex planar-disk discharging
   plus an 8-line two-star contraction excluding adjacent interior degree-five
   vertices proves `|W| <= 109|C| - 324` even at `delta(G) = 7`, closing
   Corollary 3.2(ii) completely and yielding **unconditional
   `tw(G) <= c_0 log(n + 1)` for every `n`-vertex minimum `HC_7` host**,
   together with an explicit bounded-treewidth order bound `N(W)` (via lean
   tree decompositions), the linear piece-to-vortex bound `|V(F_i)| <= 7|X_i|`
   on `N_1` and `N_2`, and explicit mixed-list parity-strip and disk-Kempe
   barriers.
   [Proof](results/hc7_unconditional_log_treewidth.md) ·
   [GREEN audit](results/hc7_unconditional_log_treewidth_audit.md) ·
   [Exact checker](results/hc7_rung1_discharging_check.py) ·
   [Computational flat-torus & strip probe](active/experiments/hc7_rung1_disk_probe/README.md)
2. **Rung 2 (CLOSED — GREEN audited):**
   - [Constant treewidth and bounded order for `HC_7`](results/hc7_constant_treewidth_and_bounded_order.md)
     ([GREEN audit](results/hc7_constant_treewidth_and_bounded_order_audit.md),
     [charge verifier](active/experiments/hc7_s0_constant_tw_probe/verify_charges.py),
     [family verifier](active/experiments/hc7_s0_constant_tw_probe/verify_families.py))
     proves **WQO-free, unconditionally computable uniform constants `C, N`**
     (using GSW Flat Mesh Theorem 6.2 + KTW 11.4 post-Claim-1 to bypass the
     Arnon-refuted KTW 2.8) such that **every minor-minimal counterexample to
     `HC_7` (at all minimum degrees, including `delta(G) = 7`) satisfies
     `tw(G) <= C` and `|V(G)| <= N`** (Theorem A), via anchored internally
     4-connected torso + Fabila-Monroy–Wood Theorem 9 facial cover (Lemma A.1)
     and multi-pair two-star discharging with exact `2|S|` Euler face-length
     cancellation (Lemma A.2). Purely structurally, it proves **`tw(G) <= C`
     for every seven-connected `K_7`-minor-free graph with `delta(G) >= 8`**
     (Corollary A.3), linear two-apex patch bounds across nested separating
     triangles (Theorem 1), **global two-apex planarity for two dispersed
     apices** (Theorem 3), a 97 common-neighbour cap for any four vertices
     (Proposition 4), and the single-dispersed-vertex dichotomy (Theorem 9).
   - [Projective-plane tangle elimination](results/hc7_projective_plane_tangle_elimination.md)
     ([GREEN audit](results/hc7_projective_plane_tangle_elimination_audit.md),
     [finite cuff checker](active/experiments/hc7_n1_tangle_probe/verify_cuff_model.py))
     proves purely structurally (via low-contact component bounds, Möbius-band
     rooted `K_5` routing with Liu–Thomas Theorems 5.2 and 5.8, projective-plane
     Euler diameter collapse, and Thilikos–Wiederrecht Lemmas 28 and 31 vortex
     surgery) that there is a fixed projective-plane triangulation `P` excluded
     from **every seven-connected `K_7`-minor-free graph** (Theorem A), giving a
     fixed representativity threshold `R_1`. Combined with the Klein-bottle
     exclusion, **every sufficiently high-order Dvořák–Thomas Theorem 28 tangle
     arrangement of every seven-connected `K_7`-minor-free graph (and every
     minimum `HC_7` host) has surface strictly `S_0`** (Theorem B), which is
     structurally sharp by `K_2 \vee H` for 5-connected planar grids `H`.
   - [Klein-bottle tangle elimination](results/hc7_klein_bottle_tangle_elimination.md)
     ([GREEN audit](results/hc7_klein_bottle_tangle_elimination_audit.md))
     proves via Hegde–Thomas Theorem 2.1 on a flat equilateral Klein-bottle
     mesh that there is a fixed 4-connected Klein-bottle triangulation `T`
     whose every weakly 4-connected host embeds in `N_2` or contains `K_7`
     (Theorem 1), excluding high-representativity `N_2` minors for all
     seven-connected `K_7`-minor-free graphs (Theorem 2). Also proves bounded
     order after arbitrary fixed independent vertex and edge deletions to any
     fixed Euler genus `g` (Proposition 4), and records the 4-connected
     `N_1 + 1` edge one-enlargement barrier and two-defect closure
     (Propositions 5.1–5.3).
   - [Spherical piece & vortex bounds](results/hc7_spherical_piece_and_vortex_bounds.md)
     ([GREEN audit](results/hc7_spherical_piece_and_vortex_bounds_audit.md))
     proves `|V(F_i)| <= max{650, 2 beta(beta+1)}|X_i|` in every nondegenerate
     spherical piece (completing `X_i != empty` across all `{S_0, N_1, N_2}`),
     bounded-crossing order bounds, sharp `(3,2,1)` exterior-path thresholds,
     and explicit Rung 2 barriers. Additional reconnaissance is preserved in
     [hc7_rung2_vortex_nest_working.md](active/hc7_rung2_vortex_nest_working.md)
     and [hc7_n2_tangle_elimination_working.md](active/hc7_n2_tangle_elimination_working.md).
3. **Rung 3 (Norin–Thomas for `K_7` CLOSED — GREEN audited):**
   - [Bounded-treewidth two-apex planarity & Norin–Thomas for `K_7`](results/hc7_bounded_treewidth_two_apex.md)
     ([GREEN audit](results/hc7_bounded_treewidth_two_apex_audit.md),
     [finite model verifier](active/experiments/hc7_bounded_tw_probe/verify_models.py))
     proves an explicit WQO-free order bound `N_0(w)` such that every
     seven-connected `K_7`-minor-free graph with `tw(G) <= w` and
     `|V(G)| >= N_0(w)` is two-apex planar (Main Theorem), via lean
     tree-decompositions, bridge normalisation after stationary deletion, a
     self-contained return lemma bypassing printed KNTW (L6), drawn cylinder
     reductions, Norin–Thomas pinwheel theorems (10.1)–(10.2), cap-cross models,
     and peripheral-cycle sector routing. Combining with Corollary A.3, Theorem
     A + 4CT, and the high-order tangle theorem yields: **only finitely many
     seven-connected `K_7`-minor-free graphs have `delta(G) >= 8`**
     (Corollary 4), a 4CT bounded-order bound `N_0(ceil(C))` for minimum `HC_7`
     hosts (Corollary 5), and **Full Norin–Thomas for `K_7`**: every
     seven-connected `K_7`-minor-free graph on at least
     `N_7 = N_0(max{1, 3 Theta - 1})` vertices is two-apex planar (Corollary 6).
     The [Lean 4.35 formalisation](paper/k7-seven-connected-two-apex/lean/README.md)
     verifies Theorem 1.1 and all three corollaries unconditionally with zero
     external theorem premises (including the Four Colour Theorem via
     `FourColorPlanarity`, across 34,945 audited first-party declarations under
     `--trust=0` and `leanchecker`).
   - [High-order tangles in seven-connected `K_7`-minor-free graphs](results/hc7_high_order_tangle_two_apex.md)
     ([GREEN audit](results/hc7_high_order_tangle_two_apex_audit.md),
     [collar verifier](active/experiments/hc7_concentrated_probe/verify_collar.py),
     [pinwheel routing verifier](active/experiments/hc7_concentrated_probe/verify_pinwheel_routing.py))
     proves purely structurally (no colouring assumptions, no WQO) that there is
     an absolute integer `Theta` such that **every seven-connected
     `K_7`-minor-free graph with a tangle of order at least `Theta`
     (equivalently `tw(G) >= 3 Theta`) is two-apex planar**, closing the
     high-order tangle half of Norin–Thomas for `K_7`.
4. **Rung 4 (GMST-free all-order `HC_7` & `K_7`-Jørgensen — OPEN):**
   Push past the asymptotic threshold `N_7` to all finite graphs without GMST
   (starting from all-order 3-apex planar and split-planar 2-apex pullbacks plus
   7-contractible-edge / 7-cut reductions, guided by the
   [finite census](active/experiments/hc7_jorgensen7_census/FINDINGS.md) showing
   zero exceptions through `n <= 14` and zero `delta >= 8` through `n <= 15`).

   The [archived World A/B pullback probes](archive/hc7_world_ab_all_order_probes/README.md)
   prove planarising-pair rigidity and partial attachment and disk closures,
   and record restricted `t=6` Jørgensen cone reductions and severe limits on
   contractions that preserve seven-connectivity.

## Integrated `HC_7` claims

| Claim | Status and scope |
|---|---|
| [Bounded-treewidth two-apex planarity and Norin–Thomas for `K_7`](results/hc7_bounded_treewidth_two_apex.md) | Audited written proof ([GREEN audit](results/hc7_bounded_treewidth_two_apex_audit.md), verified [finite model checker](active/experiments/hc7_bounded_tw_probe/verify_models.py)). Proves purely structurally (no WQO) an explicit order bound `N_0(w)` such that every seven-connected `K_7`-minor-free graph with `tw(G) <= w` and `|V(G)| >= N_0(w)` is two-apex planar (Main Theorem), bypassing the refuted printed KNTW (L6) with a self-contained return lemma. Yields **finiteness of seven-connected `K_7`-minor-free graphs with `delta(G) >= 8`** (Corollary 4), a 4CT order bound `N_0(ceil(C))` for minimum `HC_7` hosts (Corollary 5), and—combining with the audited high-order tangle theorem—**Full Norin–Thomas for `K_7`**: every seven-connected `K_7`-minor-free graph on at least `N_7 = N_0(max{1, 3 Theta - 1})` vertices is two-apex planar (Corollary 6). |
| [High-order tangles in seven-connected `K_7`-minor-free graphs force two-apex planarity](results/hc7_high_order_tangle_two_apex.md) | Audited written proof ([GREEN audit](results/hc7_high_order_tangle_two_apex_audit.md), verified [collar checker](active/experiments/hc7_concentrated_probe/verify_collar.py) and [pinwheel routing checker](active/experiments/hc7_concentrated_probe/verify_pinwheel_routing.py)). Proves purely structurally (no colouring assumptions, no WQO) that there is an absolute integer `Theta` such that **every seven-connected `K_7`-minor-free graph with a tangle of order at least `Theta` (equivalently `tw(G) >= 3 Theta`) is globally two-apex planar**, closing the entire high-order tangle half of Norin–Thomas (2010) via annular minimal separators + DeVos–Seymour disk bounds (Lemma 1), deletion-robust Euler curvature in anchored torsos (Lemma 3), Liu–Thomas spider packing + flow augmentation (Lemma 4), and a 104-rung circular ladder into Norin–Thomas Theorem (10.2) (Lemma 5). |
| [Constant treewidth and bounded order for `HC_7`, structural `delta >= 8` treewidth bound, and dispersed two-apex planarity](results/hc7_constant_treewidth_and_bounded_order.md) | Audited written proof ([GREEN audit](results/hc7_constant_treewidth_and_bounded_order_audit.md), verified [charge checker](active/experiments/hc7_s0_constant_tw_probe/verify_charges.py) and [family checker](active/experiments/hc7_s0_constant_tw_probe/verify_families.py)). Proves **WQO-free, unconditionally computable uniform constants `C, N`** (bypassing the Arnon-refuted KTW 2.8 via GSW Flat Mesh Theorem 6.2 + KTW 11.4 post-Claim-1) such that **every minor-minimal counterexample to `HC_7` (at all minimum degrees, including `delta(G) = 7`) satisfies `tw(G) <= C` and `|V(G)| <= N`** (Theorem A), via anchored internally 4-connected plane torso + Fabila-Monroy–Wood Theorem 9 facial cover (Lemma A.1) and multi-pair two-star discharging with exact `2|S|` Euler face-length cancellation (Lemma A.2). Purely structurally, proves **`tw(G) <= C` for every seven-connected `K_7`-minor-free graph with `delta(G) >= 8`** (Corollary A.3), linear two-apex patch bounds across nested separating triangles (Theorem 1), **global two-apex planarity for two dispersed apices on `S_0`** (Theorem 3), a 97 common-neighbour cap for any four vertices (Proposition 4), and the single-dispersed-vertex dichotomy (Theorem 9). |
| [Projective-plane tangle elimination and sphere-only high-order tangles](results/hc7_projective_plane_tangle_elimination.md) | Audited written proof ([GREEN audit](results/hc7_projective_plane_tangle_elimination_audit.md), verified [finite cuff checker](active/experiments/hc7_n1_tangle_probe/verify_cuff_model.py)). Proves purely structurally—combining a `97·2^{|A|}` low-contact component bound (Lemma 1), Möbius-band rooted `K_5` routing via Liu–Thomas Theorems 5.2 and 5.8 (Lemmas 2–4), pairwise common-neighbour Menger cuts with projective-plane Euler diameter collapse (Proposition 5), and tangle-preserving Thilikos–Wiederrecht Lemmas 28 and 31 vortex surgery (Proposition 6)—that there is a fixed projective-plane triangulation `P` such that **every seven-connected graph with a `P` minor contains `K_7`** (Theorem A), yielding a fixed representativity threshold `R_1`. Together with the Klein-bottle exclusion, **every sufficiently high-order Dvořák–Thomas Theorem 28 tangle arrangement of every seven-connected `K_7`-minor-free graph (and every minimum `HC_7` host) has surface strictly `S_0`** (Theorem B), which is structurally sharp by `K_2 \vee H` for 5-connected cylindrical triangulations `H` of unbounded treewidth. |
| [Klein-bottle tangle elimination & bounded independent-deletion hosts](results/hc7_klein_bottle_tangle_elimination.md) | Audited written proof ([GREEN audit](results/hc7_klein_bottle_tangle_elimination_audit.md)). Proves via Hegde–Thomas Theorem 2.1 on a flat equilateral Klein-bottle mesh `T_j` (all 10 enlargement types reduced to Types 1, 3, 5, each giving `K_7` via Koman's 1-crossing drawing) that every weakly 4-connected host with a `T`-minor embeds in `N_2` or contains `K_7` (Theorem 1). Hence **no seven-connected `K_7`-minor-free graph has a sufficiently representative Klein-bottle minor**, restricting every sufficiently high-order Dvořák–Thomas Theorem 28 tangle arrangement strictly to **`{S_0, N_1}` (Euler genus `<= 1`)** (Theorem 2). Also proves `|V(G)| <= N(g,h,k)` for minimum hosts embedding in Euler genus `<= g` after deleting an independent set of size `<= h` and `<= k` edges (Proposition 4), and proves the 4-connected `N_1 + 1` edge one-enlargement barrier, 4-deletion Klein-mesh obstruction, and conditional two-defect `N_1` closure (Propositions 5.1–5.3). |
| [Spherical piece-to-vortex bound, bounded-crossing order bounds, sharp exterior-path thresholds & Rung 2 barriers](results/hc7_spherical_piece_and_vortex_bounds.md) | Audited written proof ([GREEN audit](results/hc7_spherical_piece_and_vortex_bounds_audit.md)). Extends Rung 1 discharging globally to surfaces of Euler genus `<= 2` (Lemma 1.1) and proves `|V(F_i)| <= max{650, 2 beta(beta+1)}|X_i|` in every nondegenerate spherical piece (Theorem 1), completing the uniform linear bound and `X_i != empty` across all `{S_0, N_1, N_2}` (Corollary 1.2). Also proves explicit linear order bounds for bounded-crossing hosts (Theorem 2), sharp `(3,2,1)` metric-separated exterior-path thresholds on `{S_0, N_1, N_2}` including an explicit `N_1 + 1` edge obstruction (Theorem 3), and three explicit Rung 2 barriers: 14-vertex 7-connected `K_2 \vee I_{12}` (multicuff & cross-packing-1), unrooted high-face-width `N_2/N_1` cuff-cross, and arbitrarily deep degree-9 forced-trace planar disks (Propositions 4.1–4.3). |
| [Unconditional logarithmic treewidth, adjacent-apex disk bound, explicit `N(W)` and `N_1/N_2` piece bound](results/hc7_unconditional_log_treewidth.md) | Audited written proof ([GREEN audit](results/hc7_unconditional_log_treewidth_audit.md), verified [exact rational checker](results/hc7_rung1_discharging_check.py)). Proves `|W| <= 109|C| - 324` in Corollary 3.2's adjacent-apex planar disk at all `delta(G) >= 7` via a two-star contraction and two-hop discharging, giving **`tw(G) <= c_0 log(n + 1)` unconditionally for every `n`-vertex minimum `HC_7` host**; proves an explicit order bound `N(W)` at bounded treewidth via Bellenbaum–Diestel lean tree decompositions; proves `|V(F_i)| <= 7|X_i|` in every nondegenerate `N_1` or `N_2` piece (forcing `X_i != empty`); and proves explicit mixed-list parity-strip, padded degree-floor, and disk-Kempe barriers. Accompanied by the [adjacent-apex disk computational & torus-equality probe](active/experiments/hc7_rung1_disk_probe/README.md). |
| [Surface precolouring, low-genus obstructions and logarithmic treewidth at δ≥8](results/hc7_surface_precolouring_and_treewidth.md) | Audited written proof ([GREEN audit](results/hc7_surface_precolouring_and_treewidth_audit.md), verified [certificate checker](results/hc7_w2_surface_certificates.py)). Closes `HC_7` unconditionally whenever one vertex deletion leaves Euler genus `≤2` or an arbitrary independent deletion leaves a projective-planar graph; forces Euler genus `≥3` after any six-chromatic two-vertex deletion (covering every nonedge); proves `τ_{K₆}≥2, τ_{K₅}≥4, τ_{K₆⁻}≥3, τ_{K₃,₄}≥3` and `Δ(G[N(a)∩N(b)])≤3`; via Postle–Thomas Theorem 3.17 and Dvořák–Thomas Theorem 12 proves `tw(G)≤c log(n+1)` or a large adjacent-apex planar disk; and by disk Gauss–Bonnet kills that disk whenever `δ(G)≥8`, proving **`tw(G)≤c log(n+1)` for every minimum `HC_7` counterexample with `δ(G)≥8`**. Also proves explicit `K_{3,3,4}` (`μ=7`) and projective-plane packing barriers. |
| [Exact H₂ and H₃ degree and induced-path bounds](results/hc7_h2_h3_degree_and_path_bounds.md) | Audited written proof ([GREEN audit](results/hc7_h2_h3_degree_and_path_bounds_audit.md)). In exact H₂, each of `0,1,2` has degree `≥9` with all exterior neighbours on one nonseparating induced `3`–`4` path, `d(3),d(4)≥8`, at most one neighbour of `u` has degree `7`, and synchronised `i5`/`i6` colourings force crossed `3`–`6` and `4`–`5` paths. In exact H₃, the four-clique has degrees `≥8,8,9,9`. Both neighbourhood exclusions remain open. |
| [Three rooted responses in H₂](results/hc7_h2_three_pairs_facial_paths.md) | Audited unbounded implication: covering each of `0,1,2` gives `K_7` if one union of the three response paths and trees is planar after contracting `56` and adding `34`. |
| [Two-triangle degree-seven closure & spanning family](results/hc7_two_triangle_case_closure.md) | Audited written proofs ([spanning family](results/hc7_two_triangle_spanning_family.md), [audit](results/hc7_two_triangle_spanning_family_audit.md)). Excludes `K_1 ∨ (K_3 ∪̇ K_3)` and arbitrary cross edges between the two triangles (including 1, 2 or 3 independent cross edges); all four edge-minimal degree-seven neighbourhoods remain open. |
| [Split-clique degree-seven reductions](results/hc7_split_clique_mader_paths.md) | Audited written proofs ([six-path](results/hc7_split_clique_degree_eight_paths.md), [cycles](results/hc7_split_clique_common_neighbour_cycles.md), [seven-boundary cell](results/hc7_split_clique_seven_boundary_cell.md), [planar cell](results/hc7_planar_seven_boundary_cell.md), [three-contact](results/hc7_split_clique_three_contact.md), [Ore core](results/hc7_split_clique_ore_core.md), [flexible class](results/hc7_split_clique_flexible_entry.md)). Excludes `d(p)=7`, matching-complement `d(p)=8`, common-neighbour cycles, triangle-free/planar seven-boundary cells and three-contact branches in `K_3 ∪̇ K_4`; unrestricted split-clique remains open ([barriers](barriers/hc7_both_nonplanar_cell.md), [nucleus](barriers/hc7_flexible_nucleus_root_edge.md), [two-colouring](barriers/hc7_two_colouring_region.md)). |
| [Native HC₇, Kawarabayashi–Toft and Jørgensen oracle sweeps](active/experiments/hc7_hunter/README.md) & [generalized Jørgensen-`K_7` finite census](active/experiments/hc7_jorgensen7_census/FINDINGS.md) | Computer-assisted finite results (2 December 2026). Exhaustive certification through order `n <= 14` proves the only `K_7`-minor-free graphs with `delta(G) >= 7` (regardless of connectivity) are the two icosahedral joins (`K_2 \vee I_{12}` and `\bar{K}_2 \vee I_{12}`, both 7-connected and 2-apex planar), ruling out all `delta(G) >= 8` `K_7`-minor-free graphs through `n <= 15`, with zero counterexamples across 172,458 algebraic/symmetric/surface/7-cut/annealing inputs (`10 <= n <= 45`) alongside the earlier 350M+ Cayley/dihedral and 30.87M voltage-lift sweeps. |
| [Wave 1–2 remaining unaudited HC₇ working drafts](active/hc7_c21_rooted_density_construction.md#4-what-remains-towards-hc7) | Three remaining unaudited working drafts retained in `active/`: [short shores & δ=9 reductions](active/hc7_higher_rank_shores_working.md), [colouring-free H₁ subcases](active/hc7_w2_h1_structural_working.md), and [bipartite two-root closure & reconfiguration](active/hc7_w2_reconfig_edgelock_working.md). None settles `HC_7`; none is promoted to `results/` prior to separate audit. |
| [Bipartite components outside two roots' common neighbourhood](results/hc7_two_root_independent_omissions.md) | Audited unbounded case closure; in particular, two nonadjacent roots cannot both have independent nonneighbour sets in their deletion core. |
| [Two-root Kempe minimum](barriers/hc7_two_root_kempe_minimum.md) & [fixed-class edge barrier](barriers/hc7_fixed_edge_colour_class.md) | Audited 34- and 36-vertex barriers ruling out one-step Kempe / fixed-quotient-class shortcuts. |
| [Complement separators & edge contractions](results/hc7_stable_set_join_reduction.md) | Audited written proof: independent deletions and contracted-edge colour-class deletions leave connected complement; above rank `(1,1)` the complement is three-connected. |
| [Spanning shore structure](results/hc7_spanning_deficient_shores.md) | Audited written proofs ([distinct rows](results/hc7_distinct_interior_rows.md), [short-interior linear forest](results/hc7_short_interior_linear_forest.md), [gated row path](results/hc7_gated_row_spine.md), [edge-shore rank change](results/hc7_edge_shore_three_connections.md), [codegree & density](results/hc7_edge_shore_codegree_density.md)). Forces induced-path shores, distinct fifth rows, and at `δ≥9` at most one codegree-`≥5` pair (necessarily a nonedge). |
| [Seven-vertex cuts in `7`-contraction-critical graphs](paper/seven-cuts-k7/main.pdf) & [earlier component structure](results/hc7_seven_cut_components.md) | Complete theorem ([Zenodo v1](https://doi.org/10.5281/zenodo.25396435), [Section 6 RUP supplement](paper/seven-cuts-k7/supplement/README.md), [Lean 4.35 guide](paper/seven-cuts-k7/README.md)) superseding the earlier component-only reductions ([trees](results/hc7_seven_cut_tree_components.md), [bipartite](results/hc7_seven_cut_bipartite_components.md), [triangle-free odd cycle](results/hc7_seven_cut_triangle_free_odd_cycle.md)): every seven-cut in a `7`-contraction-critical graph leaves two components, one of which is a single vertex of degree seven, forcing `8`-connectivity whenever `delta(G) >= 8` and giving the exact edge-contraction `7`-connectivity criterion. |
| [Dense singleton core](barriers/hc7_dense_singleton_core.md) & [prescribed singleton pivot](barriers/hc7_edge_shore_prescribed_pivot.md) | Explicit 40- and 34-vertex barriers with finite checks. |

## Completed theorems

### 1. Six-colourability and sharp extremal bounds for `K_7^-`-minor-free graphs

Every `K_7^-`-minor-free graph is six-colourable (Norin–Totschnig Conjecture 21),
strengthening both Norin–Totschnig (`K_7^\vee`) and Dvořák–Norin–Rahman
(`K_7^=`). The proof builds on the rooted-density and reducible-fragment
machinery of Dvořák and Dvořák–Norin–Rahman (plus Chang–Deng–Tang–Yang's
independent rooted two-helper theorem), combining the
[five-rooted two-helper theorem](results/five_root_one_missing_contact.md), the
[sharp `4n - 7` 4-bilight bound](results/hc7minus_sharp_bilight_density.md), the
[five-connected `4n - 8` equality theorem](paper/k7minus-six-colour/fiveconnected.tex)
(unique exception `K_{2,2,2,2}`, sharp at `4n - 9` via `K_3 \vee C_{n-3}`), and
the [elementary nine-vertex quotient lemma](results/hc7_k7minus_degree7_quotient_hand_proof.md).

**Complete Lean 4 formalisation:** `85` modules, `0` `sorry`s, `0` custom axioms,
verifying all four main theorems (`rootedHelpers`, `extremal_seven_complete`,
`sharp_and_C21_complete`, `fiveConnectedException_complete`), both all-order
sharpness families, finite vertex Menger and Mader's atom theorem, taking only
the six named published external literature theorems as explicit parameters
(with three finite certificate checks via `Lean.ofReduceBool`).
[Manuscript](paper/k7minus-six-colour/main.pdf) ·
[Audit](paper/k7minus-six-colour/main_audit.md) ·
[Original global proof](results/hc7_k7minus_bilight_extremal.md) ·
[Lean project](paper/k7minus-six-colour/lean/README.md)

### 2. Universal bipartite contractibility

**Written proof; two separate GREEN internal audits.** Every scheme of every
finite simple bipartite target `H` contains an `H`-minor rooted at all
prescribed vertices, with no degree, order, path-length or multiplicity bound
([proof](results/bipartite_contractibility_via_matroid_reduction.md),
[first audit](results/bipartite_contractibility_via_matroid_reduction_audit.md),
[second audit](results/bipartite_contractibility_via_matroid_reduction_second_audit.md)).
This answers Kündgen–Pelsmajer–Ramamurthi Section 8 (Questions 2–4), proves
property `(*)` of Kriesell–Mohr for all bipartite graphs, and supplies a valid
proof of Biswal–Lee–Rao Lemma 3.2 (whose prefix construction Lemmas 3.5–3.6 are
[refuted](barriers/bipartite_flow_prefix_construction.md)). For schemes with
paths of length at most three, the same matroid-union reduction gives a sharp
[intrinsic radius-two bound](results/bipartite_short_scheme_radius.md).
Unbounded [odd-cycle attachment counterexamples](barriers/triangle_free_bipartite_attachment_counterexample.md)
refute the triangle-free and canonical two-copy sufficiency proposals.
[Scope comparison](paper/bipartite-contractibility/citation_novelty_review.md)

## Manuscript status

- **Principal paper, written proof with RUP supplement and Lean 4.35 formalisation.**
  [Seven-vertex cuts in 7-contraction-critical graphs](paper/seven-cuts-k7/main.pdf)
  (37 A4 pages, 18 December 2026) ·
  [Zenodo DOI: 10.5281/zenodo.25396435](https://doi.org/10.5281/zenodo.25396435) ·
  [source](paper/seven-cuts-k7/main.tex) ·
  [checksums](paper/seven-cuts-k7/SHA256SUMS) ·
  [verification guide](paper/seven-cuts-k7/README.md) ·
  [supplement receipt](paper/seven-cuts-k7/logs/supplement-check.txt) ·
  [Lean fresh replay receipt](paper/seven-cuts-k7/logs/PaperFourMain.fresh.replay).
  `supplement/check.py` replays all 103 RUP certificates and 7 minor-model
  checks in ~17 seconds. The Lean 4.35 closure (`1,429` modules, `0` `sorry`s,
  standard axioms `[propext, Classical.choice, Quot.sound]` only) is
  independently kernel-replayed via `leanchecker --fresh` conditional on the
  explicit cited external theorems listed in `README.md`. A separate manuscript
  audit of this exact PDF is outstanding.
- **Principal paper, written proof with a finite enumeration.**
  [Every graph with no K7 minor is seven-colourable](paper/k7-seven-colour/main.pdf)
  (19 A4 pages, 12 December 2026) ·
  [Zenodo DOI: 10.5281/zenodo.25137601](https://doi.org/10.5281/zenodo.25137601) ·
  [source](paper/k7-seven-colour/main.tex) ·
  [checksums](paper/k7-seven-colour/SHA256SUMS) ·
  [verification guide](paper/k7-seven-colour/README.md).
  The Python checker reproduced 21 direct and 23 one-label certificates.
  The [Lean 4.19.0 replay](paper/k7-seven-colour/logs/lean.txt) rebuilt 114
  modules against pinned dependencies. The final theorem uses only
  `propext`, `Classical.choice` and `Quot.sound` as kernel axioms.
  The seven explicit premises remain external. A separate manuscript
  audit of this exact PDF is outstanding.
- **Principal paper, structural theorem with unconditional Lean 4.35 formalisation.**
  [Large seven-connected graphs with no K7 minor are two-apex](paper/k7-seven-connected-two-apex/main.pdf)
  (44 A4 pages, six figures, 4 December 2026) ·
  [arXiv:2612.07532](https://arxiv.org/abs/2612.07532) ·
  [LaTeX source](paper/k7-seven-connected-two-apex/main.tex) ·
  [manuscript audit](paper/k7-seven-connected-two-apex/main_audit.md) ·
  [unconditional Lean guide](paper/k7-seven-connected-two-apex/lean/README.md).
- **Principal paper, computation-free proof and Lean 4 companion.**
  [Every graph with no K7-minus minor is six-colourable](paper/k7minus-six-colour/main.pdf)
  (16 A4 pages, 2 December 2026) ·
  [arXiv:2612.04223](https://arxiv.org/abs/2612.04223) ·
  [Zenodo v3 DOI: 10.5281/zenodo.24781664](https://doi.org/10.5281/zenodo.24781664) ·
  [LaTeX source](paper/k7minus-six-colour/main.tex) ·
  [Manuscript audit](paper/k7minus-six-colour/main_audit.md) ·
  [Lean 4 companion](paper/k7minus-six-colour/lean/README.md).
- **Independent specialist paper:**
  [A matroid proof of bipartite contractibility](paper/bipartite-contractibility/main.pdf)
  (6 A4 pages, rewritten in British-English journal prose on 2 December 2026) ·
  [Zenodo DOI: 10.5281/zenodo.24784253](https://doi.org/10.5281/zenodo.24784253) ·
  [LaTeX source](paper/bipartite-contractibility/main.tex) ·
  [Manuscript audit](paper/bipartite-contractibility/main_audit.md) ·
  [Scope review](paper/bipartite-contractibility/citation_novelty_review.md).
- **Parked draft (no rewrite or submission planned):**
  [Paired clique minors from connected regions](paper/paired-clique-regions/main.pdf)
  ([audit](paper/paired-clique-regions/main_audit.md),
  [originality review](paper/paired-clique-regions/citation_novelty_review.md)).
- **Preserved precursors (retained for provenance)**
  [k7minus-low-degree](paper/k7minus-low-degree/README.md) (subsumed by C21 and
  `4n - 7`; retains reusable independent lemmas),
  [even-subdivision-contractibility](paper/even-subdivision-contractibility/README.md),
  and [k2n-contractibility](paper/k2n-contractibility/README.md). See
  [paper/README.md](paper/README.md) for the complete collection map.

## Preserved conditional routes and historical provenance

- **T44 (`K_{4,4}` minor in seven-connected graphs forces `K_7^-`):** parked;
  C21 was settled directly via rooted density. Open obligations and barriers
  are recorded in [hc7_k44_closure_frontier.md](active/hc7_k44_closure_frontier.md)
  and [hc7_k44_expanding_separator_roots.md](barriers/hc7_k44_expanding_separator_roots.md).
- **Superseded C21 density routes:**
  [exceptional-centre](active/hc7_k7minus_seven_exceptional_frontier.md) and
  [six-connected density](active/hc7_k7minus_sixconnected_4n_sparse_threecut_frontier.md)
  programmes remain preserved history (their `K_7^-`-free restrictions do not
  transfer to `HC_7`).
- **Precursor bipartite & minor results:** audited precursors
  ([independent-set reduction](results/general_scheme_independent_set_reduction.md),
  [odd-cycle edge](results/triangle_free_contractibility_odd_cycle_edge.md),
  [even subdivisions](results/even_subdivision_contractibility.md),
  [degree-three](results/degree_three_bipartite_weak_contractibility.md),
  [weak-to-rooted](results/bipartite_weak_to_rooted.md),
  [`K_{2,n}`](results/k2n_contractibility_via_matroid_packing.md)) and
  intermediate barriers are preserved in `results/` and `barriers/`.
- **Earlier chronology:** checked in the
  [chronology review](archive/research_chronology_review_2026-09-04.md) and
  earlier frozen ledger snapshots in [archive/](archive/).

## Trust boundary and navigation

Promoted proofs and adjacent audits are tied to exact source hashes. Finite
computations establish only their stated finite or explicitly reduced
conclusions. Internal audits do not establish external acceptance, priority or
comparative significance.

- [Active index](active/INDEX.md): sole primary target and direct dependencies.
- [Technical frontier](active/hc7_c21_rooted_density_construction.md#4-what-remains-towards-hc7):
  global `HC_7` obligation, Wave 1–2 synthesis and open barriers.
- [Bipartite contractibility frontier](active/bipartite_contractibility_frontier.md):
  completed bipartite theorem, application limits and refuted routes.
- [Results](results/README.md), [manuscripts](paper/README.md) and
  [archive](archive/): navigation and preserved provenance.
