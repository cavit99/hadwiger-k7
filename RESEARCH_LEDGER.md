# Hadwiger `K_7` research ledger

**Last updated:** 2 December 2026. This is the sole authority for current
research status. Internal audits are not external peer review.

**Standing:** `HC_7` and T44 are not proved. Norin–Totschnig Conjecture 21
now has a [written proof](results/hc7_k7minus_bilight_extremal.md) with two
separate hash-pinned internal audits: every finite `K7^-`-minor-free graph
is six-colourable. The proof includes an unbounded extremal theorem and an
elementary nine-vertex quotient lemma. This is not external peer review or a
historical priority determination. The sharp density theorem below now
strengthens the edge bound in that proof. Conjecture 19 was resolved externally.

OpenAI's general counterexample now has a public Lean formalisation.
The arbitrarily large examples have independence number at most two. By
Ramsey's theorem sufficiently large members already contain a literal
`K7`, leaving the fixed seven-vertex target open. The October review
records the original release and the companion linear list-colouring
result. [Formalisation](https://github.com/EdouardBonnet/hadwiger-counterexample) ·
[October release review](archive/openai_math_review_2026-10-07/README.md)

The six-colouring theorem strengthens the colouring conclusions of both
Norin–Totschnig and Dvořák–Norin–Rahman and meets the alternative research
objective. The principal manuscript now gives exact edge bounds for both
five-connected and 4-bilight graphs. It uses the rooted and separation
theorems of Dvořák–Norin–Rahman. Chang, Deng, Tang and Yang's
Theorem 3.3 gives the same rooted two-helper theorem. Their Theorem 1.1
forces `K7` with two independent edges deleted at `4n−9` in a
five-connected graph. The cycle joins at that edge count exhibit
their minor and avoid `K7^-`. [External comparison](https://arxiv.org/html/2609.26041v1)

## Three-level frontier

1. **Global obligation.** Prove that every `K7`-minor-free graph is
   six-colourable. In a hypothetical minimum counterexample, C21 gives a
   spanning model with one missing adjacency. Its complement has no
   clique separator, and a separator inducing a clique minus one edge
   gives two singleton deficient shores. Above singleton rank the
   complement is three-connected.
   [Complement-separator theorem](results/hc7_stable_set_join_reduction.md)
2. **Conditional refinement.** Minimize the sorted shore orders in the
   original host. The shores are induced paths. Any two interiors use
   distinct fifth rows, and each gated interior has an endpoint-private
   exceptional bag. At length two or three the interior row neighbours
   induce a linear forest. After minimizing the fifth-row order with the
   shores fixed, its gated part is an induced path with at least four
   neighbours in the exceptional bag. At rank `(2,2)` both edge deletions
   are six-chromatic. At rank `(1,2)` a five-chromatic edge deletion
   survives only at minimum degree seven or eight.
   [Minimum spanning model](results/hc7_spanning_deficient_shores.md) ·
   [Technical frontier](active/hc7_c21_rooted_density_construction.md#4-what-remains-towards-hc7)
3. **Immediate laboratory.** At nonadjacent singleton shores, separate
   omitted colour classes leave a five-chromatic graph after deleting
   their union in any counterexample. Outside the common neighbourhood,
   the bipartite case closes when the roots are connected there or all
   components disjoint from them are singletons. Minimizing the number
   of marked neighbours can leave one, with all five two-colour paths,
   even when a second Kempe exchange extends both roots. At a sparse edge,
   all five paths can persist in every five-colouring of a fixed remainder
   while a different quotient class frees an endpoint. The open step is
   a joint extension or a single model with all 21 contacts in the
   original host.
   [Two-root theorem](results/hc7_two_root_independent_omissions.md) ·
   [Extremal nonedge barrier](barriers/hc7_two_root_kempe_minimum.md) ·
   [Fixed-class edge barrier](barriers/hc7_fixed_edge_colour_class.md)

## Integrated `HC_7` claims

| Claim | Status and scope |
|---|---|
| [Surface precolouring, low-genus obstructions and logarithmic treewidth at δ≥8](results/hc7_surface_precolouring_and_treewidth.md) | Audited written proof ([GREEN audit](results/hc7_surface_precolouring_and_treewidth_audit.md), with verified [surface certificate checker](results/hc7_w2_surface_certificates.py)). Closes `HC_7` unconditionally whenever one vertex deletion leaves Euler genus `≤2` or an arbitrary independent deletion leaves a projective-planar graph; forces Euler genus `≥3` after any six-chromatic two-vertex deletion (covering every nonedge); proves `τ_{K₆}≥2, τ_{K₅}≥4, τ_{K₆⁻}≥3, τ_{K₃,₄}≥3` and `Δ(G[N(a)∩N(b)])≤3`; via Postle–Thomas Theorem 3.17 and Dvořák–Thomas Theorem 12 forces either `tw(G)≤c log(n+1)` or a large adjacent-apex planar disk; and by disk Gauss–Bonnet kills that disk whenever `δ(G)≥8`, proving **`tw(G)≤c log(n+1)` for every minimum `HC_7` counterexample with `δ(G)≥8`**. Also records explicit `K_{3,3,4}` (`μ=7`) and projective-plane packing barriers. |
| [Exact H₂ and H₃ degree and induced-path bounds](results/hc7_h2_h3_degree_and_path_bounds.md) | Audited written proof ([GREEN audit](results/hc7_h2_h3_degree_and_path_bounds_audit.md)). In exact H₂, each of `0,1,2` has degree `≥9` with all exterior neighbours on one nonseparating induced `3`–`4` path, `d(3),d(4)≥8`, at most one neighbour of `u` has degree `7`, and synchronized `i5`/`i6` colourings force crossed `3`–`6` and `4`–`5` paths. In exact H₃, the four-clique has degrees `≥8,8,9,9`. Both neighbourhood exclusions remain open. |
| [Three rooted responses in the degree-seven neighbourhood H₂](results/hc7_h2_three_pairs_facial_paths.md) | Audited unbounded implication. Covering each of 0,1,2 gives a seven-clique minor if one union of the three response paths and trees is planar after contracting 56 and adding 34. Whether all such unions can be nonplanar in a seven-connected host excluding the minor remains open. |
| [Native HC₇, Kawarabayashi–Toft and Jørgensen oracle sweeps](active/experiments/hc7_hunter/README.md) | Computer-assisted finite results (2 December 2026, 16-core C++20/CaDiCaL). Zero counterexamples across 350M+ Cayley/dihedral sets (`n≤55`), 30.87M voltage-lift / nonabelian-Cayley / genus-2 & `N₃` evaluations (`n≤64`), and 3.8B+ local proposals. All `20,000/20,000` tested sparse edges (`codeg=2,4`) across `10,000` eligible double-apex hosts unlocked across all quotient classes. No seven-connected 2-apex planar graph contains an exact H₁ vertex; H₂/H₃ 2-apex rooted coverage is capped at `5/9` at every order. |
| [Wave 1–2 remaining unaudited HC₇ working drafts](active/hc7_c21_rooted_density_construction.md#4-what-remains-towards-hc7) | Three remaining unaudited working drafts retained in `active/`: [short shores & δ=9 reductions](active/hc7_higher_rank_shores_working.md), [colouring-free H₁ subcases](active/hc7_w2_h1_structural_working.md), and [bipartite two-root closure & reconfiguration](active/hc7_w2_reconfig_edgelock_working.md). None settles HC₇; none is promoted to `results/` prior to separate audit. |
| [Bipartite components outside two roots' common neighbourhood](results/hc7_two_root_independent_omissions.md) | Audited unbounded case closure. In particular, two nonadjacent roots cannot both have independent sets of nonneighbours in their deletion core in a counterexample. |
| [Two-root Kempe minimum](barriers/hc7_two_root_kempe_minimum.md) | Audited 34-vertex barrier. One marked neighbour, a maximum omitted class of size six among minimizers, all locks in the same colouring and a shortest two-exchange extension. |
| [All five paths at one fixed edge class](barriers/hc7_fixed_edge_colour_class.md) | Audited 36-vertex barrier at codegree four. Every five-colouring of the fixed remainder has all the paths, and a different class allows an extension. |
| [Complement separators and edge contractions](results/hc7_stable_set_join_reduction.md) | Audited written proof. Independent deletions and contracted-edge colour-class deletions leave connected complement under the stated hypotheses. |
| [Distinct interior rows](results/hc7_distinct_interior_rows.md) | Audited written proof. The exceptional bag is endpoint-private, and the two interiors use different rows. |
| [Short-interior linear forest](results/hc7_short_interior_linear_forest.md) | Audited written proof. At lengths two and three the interior row neighbours induce a linear forest, and critical-host interior degrees are at least eight. |
| [Induced gated row path](results/hc7_gated_row_spine.md) | Audited written proof. With the shores fixed and the row minimized, the short case gives a path between the gates and at least four neighbours in the private bag. |
| [Seven-cut and five-cut structure](results/hc7_seven_cut_components.md) | Audited written proof. Exactly two components survive. Neither has order two. The disk-side extension uses nonadjacent deleted roots. |
| [Tree components](results/hc7_seven_cut_tree_components.md) | Audited written proof with an eleven-vertex finite lemma. Used by the bipartite theorem. |
| [Bipartite components](results/hc7_seven_cut_bipartite_components.md) | Audited written proof with finite checks. Every nonsingleton seven-cut component contains an odd cycle. |
| [Triangle-free components with an odd cycle](results/hc7_seven_cut_triangle_free_odd_cycle.md) | Audited written proof with finite certificates. Together with the bipartite result, every nonsingleton seven-cut component contains a triangle. |
| [Edge-shore rank change](results/hc7_edge_shore_three_connections.md) | Audited written proof. At rank `(2,2)` each edge has at most two common neighbours. |
| [Edge-shore codegree and density](results/hc7_edge_shore_codegree_density.md) | Audited written proof. At minimum degree at least eight, pairs of codegree at least five intersect pairwise. At nine or more at most one such pair survives, and it is a nonedge. |
| [Dense singleton core](barriers/hc7_dense_singleton_core.md) | Explicit 40-vertex barrier, with a finite construction check. |
| [Prescribed singleton pivot](barriers/hc7_edge_shore_prescribed_pivot.md) | Explicit 34-vertex barrier, with finite colouring and connectivity checks. |

## Completed five-connected equality theorem

Every five-connected graph of order `n≥6` with `e≥4n−8` contains a
`K7^-` minor, with the unique exception `K2,2,2,2`. That graph has
24 edges on eight vertices. Once it is excluded, the exact maximum
avoiding edge count is `4n−9` at every order, attained by
`K3 ∨ C(n−3)`. The proof closes the two balanced five-cuts by a
smaller five-connected minor. In the degree-five case a second
contraction exposes a diamond giving a full `K7`, or forces every
degree-five neighbourhood to be a matching. An edge and a minimal
nontrivial five-fragment can then be chosen so that singleton fragments
cannot spoil the final cut argument. This is a written proof with
a separate reconstruction on the exact source. The 4-bilight maximum
remains `4n−8` at every order from eight.
Lean now verifies all four main theorems of the manuscript (`0` `sorry`s,
`0` `axiom`s across 85 modules): the five-rooted two-helper theorem
(`C21.Graph.rootedHelpers`, including finite Menger and Mader's atom theorem,
using only `[propext, Classical.choice, Quot.sound]`), the sharp `4n−7`
4-bilight bound (`extremal_seven_complete`), the C21 six-colourability
theorem (`sharp_and_C21_complete`), and the arbitrary-order five-connected
`4n−8` equality theorem with unique exception `K2,2,2,2`
(`fiveConnectedException_complete`), together with both all-order avoiding
families. The complete top-level theorems take only the named published
external literature theorems as explicit parameters, and use three finite
checks evaluated by Lean's native compiler (`Lean.ofReduceBool`).
[Manuscript equality theorem](paper/k7minus-six-colour/fiveconnected.tex) ·
[Manuscript audit](paper/k7minus-six-colour/main_audit.md) ·
[4-bilight proof](results/hc7minus_sharp_bilight_density.md) ·
[Lean verification and external parameters](paper/k7minus-six-colour/lean/README.md)

## Earlier degree-seven construction

In the split neighbourhood `N(u)=P∪D`, with `P=K3` anticomplete to
`D=K4`, five disjoint paths now force `K7` whenever a vertex `p∈P`
has four mutually adjacent exterior neighbours. Criticality gives this
configuration whenever `d(p)=7`, ruling out the old singleton minimum
shore. At `d(p)=8` a sixth path reserves one of the five exterior
neighbours. If their missing edges form a matching, that vertex supplies
the last contact, including when they induce `K_{2,2,1}`. The proofs
work at arbitrary host order. The outstanding case includes an exterior
five-cycle, where the reserved vertex and an adjacent endpoint together
reach only two of the other three cycle vertices using cycle edges.
[Five-path theorem](results/hc7_split_clique_mader_paths.md) ·
[Six-path theorem](results/hc7_split_clique_degree_eight_paths.md)

A cycle among the common exterior neighbours of any two vertices of
`P` and any two of `D` also forces `K7`. The construction gives all
seven bags even if the original cycle separates the four marked roots.
Thus all eighteen choices induce forests in a surviving split host.
[Cycle theorem](results/hc7_split_clique_common_neighbour_cycles.md)

The entire degree-seven neighbourhood `K1 join (K3 dotunion K3)` now has
[a written case-closure proof](results/hc7_two_triangle_case_closure.md)
with a fresh separate whole-chain internal audit. This excludes both
`chi(G-{u,r})=5` and `6`, not merely the selected six-chromatic branch.
Its structural theorem gives a `K5` model meeting the two triangles in
every bag, or an apex planar graph. The original host either extends that
model to `K7` or admits a six-colouring. No proper-minor criticality is
transferred, and no finite computation is used. This is one complete
unbounded neighbourhood case, not the whole degree-seven case or HC7.

The [spanning-family theorem](results/hc7_two_triangle_spanning_family.md)
now permits arbitrary edges between the two triangles, with a
[separate internal audit](results/hc7_two_triangle_spanning_family_audit.md).
After the known degree restrictions on the boundary complement, this
also excludes one, two or three independent cross edges. These three
neighbourhoods belong to both the split-clique and spindle families of
spanning supergraphs. All four edge-minimal neighbourhoods remain open.
The [non-bipartite complement examples](barriers/hc7_degree7_three_kempe_models.md)
realize the proposed Kempe paths and five bags in seven-connected,
six-colourable hosts. A [split-clique example](barriers/hc7_split_clique_all_responses.md)
realizes all twelve contraction responses in a four-connected host.
The exact remaining path and branch-set requirements are in the
[degree-seven frontier](active/hc7_c21_rooted_density_construction.md#which-supergraphs-of-the-four-minimal-neighbourhoods-are-excluded).

The [previous concentrated attack](active/hc7_c21_rooted_density_construction.md#next-attack-the-split-clique-neighbourhood)
is the other exceptional neighbourhood, `K3 dotunion K4`. Its original
critical host has a common exterior for all four choices of a vertex in
the four-clique. A new working construction retains two disjoint bags
and an actual four-rooted remainder: a rooted `K4` there would give `K7`.
Its web description and decreasing bag exchanges preserve the original
contacts. The [seven-boundary cell theorem](results/hc7_split_clique_seven_boundary_cell.md),
with a separate internal audit, now excludes every triangle-free cell
of the selected type, and every cell whose vertices all have at least
five boundary neighbours. A second [audited construction](results/hc7_planar_seven_boundary_cell.md)
closes the planar case by a six-colouring of the whole original graph.
The remaining minimum exact cell has a nonplanar completed side and
internal triangles. A [new explicit barrier](barriers/hc7_both_nonplanar_cell.md)
rules out closing it from nonplanarity of both overlapping sides alone;
its finite hypotheses are checked, without a separate audit. The attempted
proper-minor colourings still lack an extension through the restored cell.
A separate five-colour reduction now has an
[audited three-contact closure](results/hc7_split_clique_three_contact.md).
After contracting any edge from the centre to its triangle, delete the
contracted root's other colour-class vertices. If the component containing
the remaining triangle edge misses any four-clique vertex, nine paths
from the same colouring form a fully rooted K3,3 scheme and yield K7.
Thus that component must contact all four clique vertices for every
choice of contracted edge and colouring. This closes one unbounded
branch; the remaining four-contact construction is open. The proposed
component exchanges can lose connecting vertices and do not yet give
a monotone reduction. The subsequent fixed-colour-class construction
retains that component across two edge-response repairs. An
[audited Ore-core exclusion](results/hc7_split_clique_ore_core.md)
now closes one resulting literal-five-clique configuration for arbitrary
host order. The [universal flexible-class reduction](results/hc7_split_clique_flexible_entry.md),
with a separate internal audit, removes the special edge-response premise:
every hypothetical split-clique host admits a fixed deleted colour class
and two five-colourings giving opposite endpoints of the remaining triangle
edge the fifth colour. Every minimal list obstruction contains that edge
and contacts all four clique vertices. A
[local counterexample](barriers/hc7_flexible_nucleus_root_edge.md) shows that
even these properties and K7 exclusion do not make deletion of the root
edge colourable; it does not satisfy the original critical-host hypotheses.
The general obstruction still needs a joint minor construction or an
original-host colouring lift. A further
[explicit counterexample](barriers/hc7_two_colouring_region.md) rules out
extracting K7 from the two complete selected path systems and one strongly
connected disagreement region alone. Current work retains the whole colouring
condition; its triangle subcase now reduces to actual
four-chromatic induced layers, with compatible augmentation still unproved.
The [7 October construction](active/hc7_split_clique_global_colour_lifts.md)
gives an unaudited original-host colouring lift in the no-rooted-K4
alternative at an exterior six-cut. Its minimum-shore refinement now
retains triangle vertices that move onto the cut. The new whole-host
construction contracts an independent anti-neighbourhood into disjoint
stars. It gives explicit colouring lifts and minor models for several
configurations, including an independent anti-neighbourhood of order at most two,
without bounding the host order. The general independent case and its
extension to arbitrary anti-neighbourhoods remain open. These are working
deductions, not a separately audited case closure or a valid induction.
The paired global exchange restores both full colourings, but the
[maximum-class barrier](barriers/hc7_flexible_nucleus_root_edge.md#maximum-flexibility-does-not-force-an-exchange)
prevents forcing augmentation from fixed-class data alone. The current
[proper-minor repair](active/hc7_split_clique_global_colour_lifts.md#repairing-a-clique-contraction-colouring-in-the-original-host)
contracts the central four-clique, then changes the exterior after
deleting its contracted vertex. A new barrier shows why retaining
quotient colourability throughout is too restrictive. The explicit
two-step repair restores all of G when its component-avoidance conditions
hold; forcing them, or constructing compatible minor bags from their
failure, remains unproved. No new case closure or valid induction follows.
The whole split-clique case, other degree-seven
configurations, and degrees eight and nine remain open for full HC7.

## Completed C21 construction

The [rooted helper theorem](results/five_root_one_missing_contact.md) gives
five prescribed-root bags and two root-free helpers with at most one missing
helper contact in every 4-light five-rooted graph of rooted four-density at
least two. Its computation-free proof uses a degree reduction, a rooted-star
construction and Mader's atom theorem in an auxiliary padded graph.

The [global proof](results/hc7_k7minus_bilight_extremal.md) handles the
obstruction that the rooted result alone did not settle. A minimum
4-bilight counterexample has a consistent high-density side at each five-cut.
The new degree-five construction and an inclusion-minimal-fragment lemma
exclude all five-cuts. Six-connectivity then permits every low-triangle
contraction; the remaining degree-six and degree-seven neighbourhoods
finish the contradiction. Every minor reduction decreases order or the
lexicographic pair `(order, size)` and lifts through disjoint connected
preimages. No quotient inherits chromatic criticality.

Dvořák–Norin–Rahman [Theorem 1.6](https://arxiv.org/html/2609.17760v1#S1)
puts a hypothetical minor-minimal non-six-colourable `K7^-`-minor-free graph
inside this extremal class. That critical-graph reduction was also obtained
independently in the repository by 1 August 2026; the
[dated proofs](paper/k7minus-six-colour/README.md#source-map-and-provenance)
give the same conclusion together with Mader's connectivity theorem.
Their Theorem 1.1 proves C19, not C21;
the new result also proves their stated Conjecture 1.5. Their small-root,
reducible-fragment and rooted-density machinery are explicit external
inputs. The final degree-seven reduction now uses an
[elementary quotient lemma](results/hc7_k7minus_degree7_quotient_hand_proof.md):
five maximal complement types and nine marked cases, with explicit models
and a [separate internal audit](results/hc7_k7minus_degree7_quotient_hand_proof_audit.md).
It replaces the computational premise without changing the theorem.
The original 232-case proof and verifier remain preserved cross-checks;
the current proof applies to hosts of arbitrary order without computation.

The earlier six-cut case analysis is superseded by the global theorem.
Its [proved cases](results/hc7_c21_triangle_boundary_sixcut.md) and
[audited barriers](barriers/five_root_helper_completion.md) remain valid.
In particular, density one still does not force the stronger rooted helper
model: the proof excludes the global obstruction without asserting that
false local extension.

The [frozen C19 plan](archive/hc7_c19_campaign_before_external_resolution_2026-09-21.md)
and [global working draft](archive/hc7_c21_global_composition_working_2026-09-21.md)
preserve the previous constructions and their nonclosures. Prior finite
helper searches are not inputs to the rooted theorem.

## Current frontier and completed campaign

**Written proof; two separate GREEN internal audits.** Every scheme of
every finite simple bipartite target `H` contains an `H`-minor rooted at
all prescribed vertices. There is no degree, order, path-length or
intersection-multiplicity bound. The
[proof](results/bipartite_contractibility_via_matroid_reduction.md),
[first audit](results/bipartite_contractibility_via_matroid_reduction_audit.md)
and [second audit](results/bipartite_contractibility_via_matroid_reduction_second_audit.md)
cover the full statement, including `K_{3,3}`, all `K_{m,n}` and bipartite
theta graphs. It answers Kündgen--Pelsmajer--Ramamurthi's bipartite scheme
questions in Section 8.

The proof uses matroid union to allocate disjoint trees spanning all
required projection components. Either they directly give the rooted
model, or their simultaneous contraction produces a smaller valid scheme.
Host order strictly decreases; fixed disjoint preimages preserve every
root and lift the final model. Both original shores may expand. The
[technical explanation](active/bipartite_contractibility_frontier.md#the-decisive-reduction)
records the ownership argument.

**Written quantitative refinement; separate GREEN internal audit.** For
[schemes with paths of length at most three](results/bipartite_short_scheme_radius.md),
every final bag has intrinsic radius at most two at its original root.
The bound is sharp. At length five the same reduction can create a
root-free component of unbounded intrinsic diameter; this defeats that
invariant, not bounded-radius existence. The refinement does not close
the HC7-related objective or substantiate comparable significance.

**Written corollary.** This independently proves the intended rooted
existence assertion of Biswal--Lee--Rao, Lemma 3.2, under the arXiv v2
independent-intersection convention. Their prefix construction's
intermediate Lemmas 3.5 and 3.6 remain
[refuted](barriers/bipartite_flow_prefix_construction.md). The published
definition's apparent reversal is a separate issue. The corollary makes
no new spectral, separator or bounded-depth claim.

**Assessment.** The [primary-source comparison](paper/bipartite-contractibility/citation_novelty_review.md)
substantiates a universal independent proof and its exact application to
Lee's later flow lemma, including fractional flows and initially
noninjective terminal maps. BLR already intended all roots to be retained;
private four-cycles remove its minimum-degree restriction. Flexible root
families also follow by augmentation. These are not new statement-level
advantages over that intended assertion. Property `(*)` is an equivalent
formulation. Later specialised constructions bypass the disputed
extraction step for some clique-flow applications without proving the
universal rooted theorem. The repair is assessed as a substantial
specialist contribution below NT's demonstrated advance, even granting
first-valid-proof credit; historical firstness remains unresolved.
This earlier bipartite result alone does not meet the benchmark. The C21
assessment above concerns the subsequent colouring theorem. The
[active index](active/INDEX.md) retains `HC_7` as the sole primary target;
C21 does not by itself imply it.

## Durable results and preserved proofs

**Unbounded counterexamples; written proofs and a separate GREEN audit.**
For every odd `ell>=5`, join `C_ell` to `K_{3,4}` at a vertex in its
three-vertex shore. The
[explicit scheme](barriers/triangle_free_bipartite_attachment_counterexample.md)
has `ell+8` nonroots, whereas any fully rooted model would require
`ell+9`. The target is triangle-free, has no skewed theta and has only
one odd cycle. Moreover, every subgraph passes the canonical two-copy
test. Thus both proposed sufficiency statements are false. The proof
allows arbitrary branch-set allocation; its exhaustive finite checker
only confirms the smallest example. The former
[classification campaign](archive/bipartite_contractibility_frontier_2026-09-05_before_attachment_obstruction.md)
is frozen.

The following audited inputs retain their exact statements:

- [Independent-set scheme reduction and pseudoforest host theorem](results/general_scheme_independent_set_reduction.md):
  valid for arbitrary targets under their stated host hypotheses.
- [Necessary odd-cycle-edge condition and series-class parity theorem](results/triangle_free_contractibility_odd_cycle_edge.md):
  the proposed converse is refuted; these necessary results are unchanged.
- [Even subdivisions](results/even_subdivision_contractibility.md),
  [degree three with one shore's roots preserved](results/degree_three_bipartite_weak_contractibility.md),
  [weak-to-rooted equivalence](results/bipartite_weak_to_rooted.md) and
  [`K_{2,n}` contractibility](results/k2n_contractibility_via_matroid_packing.md):
  preserved precursor proofs, now covered by the universal conclusion.

Earlier [odd-subdivision](barriers/triangle_free_odd_subdivision_contractibility.md),
[attachment](barriers/scheme_articulation_colour_fibre.md),
[singleton-shore](barriers/bipartite_scheme_singleton_shore_barrier.md) and
prefix-construction barriers retain their precise intermediate scopes.
They do not refute the universal bipartite theorem, `HC_7` or T44.

The [selected-results map](results/README.md) also preserves the five-root
partial-routing theorem, the four-root `K_4^-` theorem and audited
critical-host results. It is navigation, not a second status ledger.

## Manuscript status

**Principal manuscript, revised 1 December 2026:**
[Every graph with no K7-minus minor is six-colourable](paper/k7minus-six-colour/main.pdf),
by Cavit Erginsoy. [Zenodo DOI: 10.5281/zenodo.24720654](https://doi.org/10.5281/zenodo.24720654) ·
[Source](paper/k7minus-six-colour/main.tex) ·
[Separate internal manuscript audit](paper/k7minus-six-colour/main_audit.md) ·
[Build and verification instructions](paper/k7minus-six-colour/README.md).
The 16-page draft includes the C21 argument, the sharp 4-bilight theorem,
the five-connected equality theorem and the elementary nine-vertex lemma.
The linked audit identifies the exact sources, external inputs and PDF.

**Fresh collection assessment, 21 September 2026:** retain three current
papers: C21 as the principal contribution, the seven-page
[bipartite proof/repair](paper/bipartite-contractibility/main.pdf), and the
six-page [paired-region theorem](paper/paired-clique-regions/main.pdf).
The latter two remain mathematically independent of C21. The bipartite
paper is a substantial specialist contribution, with a sharp radius-two
refinement; the paired-region criterion is a useful specialist theorem
for arbitrary terminal-set size. Neither has demonstrated NT-comparable
colouring reach. Their existing audits and qualified priority assessments
remain applicable to the exact revisions they identify.

The 17-page [structural draft](paper/k7minus-low-degree/main.pdf) is now
**a preserved precursor**. C21 excludes its hypothetical critical host.
The uniform five-connected bound `e≥4n−7` also excludes its broader defect
theorem's `r>=6, e>=4n` class. Minimum-degree-eight, no-`K5`, degree counts
and the critical-host seven-cut conclusion are therefore not additional
current advances beyond C21. Its [independent supporting lemmas](paper/k7minus-low-degree/README.md#surviving-independent-content)
retain their exact scopes; some apply without a colouring or density
hypothesis. The audited manuscript and provenance remain unchanged.

The five-page [even-subdivision](paper/even-subdivision-contractibility/README.md)
and four-page [K2,n](paper/k2n-contractibility/README.md) papers also remain
preserved precursors. Do not create replacement manuscripts merely to
retain their number. The [collection map](paper/README.md) records this
organisation and version-specific length comparisons. The 21 September
editorial pass adds C21 proof motivation and precise NT/DNR attribution,
and names Cavit Erginsoy in both specialist papers and their PDF metadata.
All three current PDFs were rebuilt, visually checked and covered by
updated editorial-diff audits. The mathematical arguments and precursor
PDFs are unchanged; this is not a further theorem or external review.

The wheel/colouring and attachment-counterexample packages remain parked;
no new manuscript or significance claim follows from this reclassification.

## Preserved conditional routes and historical check

The [T44 frontier](active/hc7_k44_closure_frontier.md) retains three separate
obligations: singleton separator completion, nonsingleton connected
two-sided boundary allocation, and the nonliteral branch-model lift.
An induction must also preserve its full hypothesis class and decrease a
well-founded parameter. Closing only the literal residues would not prove
T44. The [root-expansion result and local barrier](barriers/hc7_k44_expanding_separator_roots.md)
close only the stated fixed-model subcase; global model reselection remains
possible. The critical-host refinement has two safe contractions, with no
closed unbounded induction. The latest independent audit confirms that
equal-endpoint colourings exist in both connectivity cases, while a cut
through an internal branch edge meets at most six model bags. The full
boundary-colouring families are now explicit; converting their
incompatibility into a terminal model remains unproved. The former
C19 construction had a short literal-core proof but lacked a decreasing
arbitrary-model exchange. Its external resolution does not repair that
exchange. C21 is now proved by the separate rooted-density chain above;
our former C19 construction remains incomplete.

The [exceptional-centre programme](active/hc7_k7minus_seven_exceptional_frontier.md)
and [six-connected density programme](active/hc7_k7minus_sixconnected_4n_sparse_threecut_frontier.md)
are superseded by the global theorem. Their local model and colouring
mechanisms remain historical nonclosures; a global conclusion does not
prove those stronger local assertions. Their old restrictions cannot be
imported into an HC7 counterexample, which may contain `K7^-`.

After scrutiny of the C21 proof, the next discovery focus is an actual
minor-minimal non-six-colourable `K7`-minor-free host, retaining its proper-minor
six-colourings alongside a changeable `K7^-` model. The required model
completion or colouring lift is unproved. The [technical frontier](active/hc7_c21_rooted_density_construction.md#4-what-remains-towards-hc7)
keeps the density-only barriers and valid surviving inputs beside that
obligation. This is no claim of a small residual gap or a success probability.

The [chronology review](archive/research_chronology_review_2026-09-04.md)
was checked against initial commit `a14eb38`, fortnightly snapshots
`df001e9`, `92b8722`, `f85e51c`, T44 checkpoint `2c17559` and intervening
retractions, including off-main `15f824c`. The
[previous ledger](archive/RESEARCH_LEDGER_2026-09-05_before_documentation_cleanup.md)
preserves the fuller account and earlier result inventory.

## Trust boundary and navigation

Promoted proofs and adjacent audits are tied to exact source hashes.
Finite computations establish only their stated finite or explicitly
reduced conclusions. Internal audits do not establish external acceptance,
priority or comparative significance.

- [Active index](active/INDEX.md): sole primary target and direct dependencies.
- [Technical frontier](active/bipartite_contractibility_frontier.md):
  global target, completed theorem, application limits and refuted routes.
- [Results](results/README.md) and [manuscripts](paper/README.md): navigation.
- [Archive](archive/): preserved history, retractions and frozen directions.
