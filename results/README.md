# Selected completed proofs

**Role:** reader navigation only.  This is not a second research ledger and
it is not an exhaustive catalogue of `results/`.  Current status is governed
by [`../RESEARCH_LEDGER.md`](../RESEARCH_LEDGER.md), and the sole live proof
spine is mapped in [`../active/INDEX.md`](../active/INDEX.md).

Directory placement does not establish a claim.  The entries below have
written proofs and adjacent hash-pinned internal audits.  An internal audit
is not external peer review.

The universal bipartite theorem subsumes the earlier bipartite target
families below. Each precursor retains its original proof and exact scope;
the limitations of an earlier argument are not current open bipartite cases.

## Standalone and reusable theorems

| Theorem | Proof and audit | Exact scope |
|---|---|---|
| Sharp edge bound for a `K7^-` minor | [Proof](hc7minus_sharp_bilight_density.md) · [Audit](hc7minus_sharp_bilight_density_audit.md) | Every 4-bilight graph on `n≥3` vertices with `e≥4n−7` contains `K7^-`. For each `n≥8`, a 4-bilight graph with `4n−8` edges avoids it. |
| Every `K7^-`-minor-free graph is six-colourable | [Proof](hc7_k7minus_bilight_extremal.md) · [Audit](hc7_k7minus_bilight_extremal_audit.md) · [Second audit](hc7_k7minus_bilight_extremal_second_audit.md) | Proves C21. Every 4-bilight graph on `n>=3` vertices with `e>=4n-2` contains `K7^-`; the proof applies at arbitrary order and includes a finite nine-vertex quotient lemma. HC7 and historical priority are not claimed. |
| Every finite bipartite graph is contractible | [Proof](bipartite_contractibility_via_matroid_reduction.md) · [GREEN audit](bipartite_contractibility_via_matroid_reduction_audit.md) · [second GREEN audit](bipartite_contractibility_via_matroid_reduction_second_audit.md) · [manuscript](../paper/bipartite-contractibility/main.pdf) | Every scheme yields the fully prescribed rooted minor. No degree, order or path-length bound. The intended BLR flow assertion follows independently; priority and comparative significance remain qualified. |
| Two helpers with at most one missing contact | [Proof](five_root_one_missing_contact.md) · [Audit](five_root_one_missing_contact_audit.md) · [Second audit](five_root_one_missing_contact_second_audit.md) | Every finite 4-light five-rooted graph of rooted four-density at least two has the five prescribed-root bags and two root-free helpers, with at least ten of eleven contacts involving a helper. Root–root contacts are not required. This is a computation-free input to the complete C21 proof. |
| Three-edge bipartite schemes have rooted models of intrinsic radius two | [Proof](bipartite_short_scheme_radius.md) · [GREEN audit](bipartite_short_scheme_radius_audit.md) | Every bag stays within two edges of its original root, internally. Radius one is insufficient. No bound for longer schemes is established. |
| Degree at most three on one bipartition side forces a minor retaining all prescribed roots on the opposite side | [Proof](degree_three_bipartite_weak_contractibility.md) · [GREEN audit](degree_three_bipartite_weak_contractibility_audit.md) | Includes weak contractibility of every `K_{3,n}` and every bipartite subcubic target; does not retain all roots on the degree-bounded side. |
| Universal weak and rooted bipartite contractibility are equivalent | [Proof](bipartite_weak_to_rooted.md) · [GREEN audit](bipartite_weak_to_rooted_audit.md) | An exact polynomial reduction with pendant four-cycles forces prescribed roots in an enlarged target. Neither universal statement is proved by the reduction. |
| Every bipartite graph with degree at most two on one specified side is contractible | [Proof](even_subdivision_contractibility.md) · [GREEN cold audit](even_subdivision_contractibility_audit.md) · [separate GREEN proof and qualified novelty audit](even_subdivision_contractibility_literature_audit.md) | Includes every replacement of the edges of an arbitrary loopless multigraph by paths of positive even length, a family of unbounded treewidth. |
| Every complete bipartite graph `K_{2,n}` is contractible | [Proof](k2n_contractibility_via_matroid_packing.md) · [GREEN audit](k2n_contractibility_via_matroid_packing_audit.md) · [four-page DRAFT](../paper/k2n-contractibility/main.pdf) | Computation-free; answers the `K_{2,4}` half of Kündgen--Pelsmajer--Ramamurthi's Section 8, Question 2. |
| Four literal root edges complete five-root partial routing | [Proof](llru_question61_via_km_property_star.md) · [GREEN audit](llru_question61_via_km_property_star_audit.md) · [second GREEN cold audit](llru_question61_via_km_property_star_second_cold_audit.md) | Answers Lafferty--Liu--Rolek--Yu Question 6.1 and gives their stated eight-connectivity threshold `k>=11`.  It is an application of Kriesell--Mohr property `(*)`. |
| Every three-connected graph has a rooted `K_4^-` minor at any four prescribed roots | [Proof](rooted_k4minus_four_roots.md) · [GREEN audit](rooted_k4minus_four_roots_audit.md) | Elementary unbounded proof.  The missing quotient edge is not prescribed, and the model need not span. |
| Colourful sets reduce to three-connected marked minors | [Proof](colourful_five_wheel.md) · [GREEN audit](colourful_five_wheel_audit.md) | For every k>=4, preserve k-chromaticity and a universally colourful set through fixed disjoint marked preimages. At k=5 this gives five colourful-set-rooted wheel bags without connectivity; in six colours any whole class can be reserved. No sixth bag or C19 closure is proved. |
| Four clique roots extend to a five-root wheel | [Proof](hc7_rooted_wheel_extension.md) · [GREEN audit](hc7_rooted_wheel_extension_audit.md) · [second GREEN audit](hc7_rooted_wheel_extension_second_audit.md) | In any three-connected graph, a K4 rooted at four of five prescribed vertices gives a W4 rooted at all five. W4 is a four-cycle with a universal hub; the hub is not prescribed. The fifth root may lie in the initial K4 model. |
| Relative degree and boundary bounds force a five-root wheel | [Proof](five_root_relative_degree_six_wheel.md) · [GREEN audit](five_root_relative_degree_six_wheel_audit.md) | Five roots, at least three nonroots, nonroot degree at least six and every nonempty nonroot subset boundary at least five. No root triangle or pre-existing K4 is required; the hub is unspecified. It supplies no additional exterior contacts. |
| Four-connected graphs excluding `K6-2K2` are four-colourable, except K5 | [Proof](four_connected_five_chromatic_minor.md) · [GREEN audit](four_connected_five_chromatic_minor_audit.md) | No order bound. In a four-connected nonplanar graph, any vertex of degree at least five can be a singleton in Q6; thus Q6-free members are planar or four-regular. The universal-vertex six-chromatic case is closed. General attachment is unproved; novelty is unassessed. |
| Q-free transfers retain the missing pair and expose an actual separator | [Proof](hc7_q_free_rotation_separator.md) · [GREEN audit](hc7_q_free_rotation_separator_audit.md) | Under the two connected-union and adjacent-centre hypotheses, arbitrary transfer components reduce to one gate. A vertex of that gate and three whole row bags separate the two centres from their missing rows; no small vertex-cut bound or C19 closure follows. |
| Three-edge responses retain colouring constraints and admit smaller cores | [Recolouring](hc7_common_response_recolouring.md) · [Audit](hc7_common_response_recolouring_audit.md) · [Reduction](hc7_three_edge_response_reduction.md) · [Audit](hc7_three_edge_response_reduction_audit.md) | Recolouring forces actual cross-colour edges. Allowing marked endpoints to merge gives a three-connected five-critical response with a fixed minor lift; its path case reduces to a triangle. The terminal Q construction remains open. |
| Five prescribed roots containing a triangle force a rooted wheel under internal five-connectivity and at least two nonroots | [Proof, Lemma 1](hc7_degree8_two_triangle_exterior.md) · [GREEN audit](hc7_degree8_two_triangle_exterior_audit.md) | No separate degree hypothesis; stopping the root-preserving contraction at two nonroots strengthens the [earlier wheel theorem](hc7_five_root_wheel.md). |
| Nonroot degree seven, with at most five degree-six exceptions, strengthens the five-root wheel to `K_5^-` | [Proof](hc7_five_root_almost_clique.md) · [GREEN audit](hc7_five_root_almost_clique_audit.md) | Under the same rooted boundary and triangle hypotheses, nine contacts survive; the triangle endpoint of the possible missing pair can be designated in advance. No extra helper is guaranteed. |
| Five-root `K_5^-` with unrestricted degree-six nonroots | [Proof](hc7_five_root_degree_six.md) · [GREEN audit](hc7_five_root_degree_six_audit.md) | A nonempty nonroot set, internal five-connectivity and a root triangle suffice when every nonroot has degree at least six. At least two triangle roots can be the missing-edge endpoint; this theorem does not prescribe a particular one. |
| Full regions turn a linkage into a paired clique | [Proof](paired_clique_one_sided_regions.md) · [GREEN audit](paired_clique_one_sided_regions_audit.md) | For disjoint k-sets R,S, a k-linkage and k−1 connected regions full to R, avoiding R and covering S with at least one S terminal each, give k pairwise adjacent R/S-paired bags. This strengthens the [two-sided theorem](paired_clique_full_regions.md); no C19 application is established. |

The later [odd-cycle attachment counterexamples](../barriers/triangle_free_bipartite_attachment_counterexample.md),
with a [separate GREEN audit](../barriers/triangle_free_bipartite_attachment_counterexample_audit.md),
refute triangle-free sufficiency and hereditary canonical-test sufficiency.
Every subgraph of each target passes the canonical two-copy test, while an
explicit scheme has no fully rooted minor. The bipartite theorem is unaffected.

## Spanning `K_7^-` reductions towards `HC_7`

These audited reductions apply to a hypothetical minimum counterexample to `HC_7` (via C21) or to general graphs under their stated hypotheses; `HC_7` itself remains open.

| Theorem | Proof and audit | Exact scope |
|---|---|---|
| Deficient shores of a minimum spanning `K_7^-` model | [Proof](hc7_spanning_deficient_shores.md) · [Audit](hc7_spanning_deficient_shores_audit.md) | Minimizing sorted shore sizes makes both deficient branch sets induced paths; a nonsingleton path reserves two private rows per endpoint and sends all interior outside edges to the fifth row. |
| Two nonadjacent roots over a complete join | [Proof](hc7_two_root_join_reduction.md) · [Audit](hc7_two_root_join_reduction_audit.md) | If `J=G-{a,b}` (`ab` nonadjacent) has `χ(J)=6` and disconnected complement, `G` is six-colourable or contains `K_7`; hence `G-{a,b}` has connected complement in any minimum `HC_7` counterexample. |
| Two adjacent roots over a complete join | [Proof](hc7_adjacent_root_join_reduction.md) · [Audit](hc7_adjacent_root_join_reduction_audit.md) | If `J=G-{x,y}` (`xy` an edge) has `χ(J)≤6` and disconnected complement in three-connected `G`, then `G` is six-colourable, contains `K_7`, or has a spanning `K_7^-` model with singleton deficient shores; thus any minimum `HC_7` counterexample without singleton shores has three-connected complement. |
| Two fifth-row gates for a deficient path interior | [Proof](hc7_interior_path_two_gates.md) · [Audit](hc7_interior_path_two_gates_audit.md) | For a deficient induced path of length `k≥2`, two vertices in the fifth row separate its interior's row neighbours from four of the five foreign bags, forcing at least three distinct neighbours in the unique remaining foreign bag. |
| Common-neighbour separators and `K_4`-minor exclusion | [Proof](hc7_edge_shore_common_neighbour_separator.md) · [Audit](hc7_edge_shore_common_neighbour_separator_audit.md) | For any two vertices `x,y` on a nonsingleton deficient path, `C=N(x)∩N(y)` contains no separator of `G-{x,y}`, has `Δ(G[C])≤3`, excludes `K_4` as a minor, and is three-colourable. |
| Complement separators and edge-contraction colour classes | [Proof](hc7_stable_set_join_reduction.md) · [Audit](hc7_stable_set_join_reduction_audit.md) | No clique separates the complement of a minimum host. A separator inducing a clique minus one edge gives singleton shores. Every edge-contraction colour-class deletion leaves a five-chromatic graph with connected complement. |
| Distinct fifth rows for deficient interiors | [Proof](hc7_distinct_interior_rows.md) · [Audit](hc7_distinct_interior_rows_audit.md) | The exceptional bag is endpoint-private. Two nonempty interiors use different fifth rows. In the gated row a path between gates cannot be disjoint from a path between the two prescribed contacts. |
| Linear forest on the row neighbours of a short interior | [Proof](hc7_short_interior_linear_forest.md) · [Audit](hc7_short_interior_linear_forest_audit.md) | At path length two or three, all interior row neighbours together induce a linear forest. The interior vertices have degree at least eight in a minimum host. |
| Cutvertices and the induced gated row path | [Proof](hc7_gated_row_spine.md) · [Audit](hc7_gated_row_spine_audit.md) | With both shores fixed and the fifth row minimized, the gated row is an induced path for shore lengths two and three. If the gated row is a path and has exactly three neighbours in the exceptional bag, proper-minor six-colourability forces a six-colouring of the host. |
| Seven-vertex cuts and cuts after deleting two vertices | [Proof](hc7_seven_cut_components.md) · [Audit](hc7_seven_cut_components_audit.md) | Each seven-cut of a minimum host leaves two components, neither of order two. A nonsingleton disk side of a five-cut at nonadjacent roots gives a colouring. At minimum degree eight or more each side gives a wheel rooted at any five of the seven cut vertices. |
| Tree components behind a seven-cut | [Proof](hc7_seven_cut_tree_components.md) · [Audit](hc7_seven_cut_tree_components_audit.md) · [Verifier](../active/hc7_seven_cut_tree_verify.py) · [Independent enumeration](../active/hc7_seven_cut_tree_independent.py) | A tree component of any order at least two gives a six-colouring or a `K_7` minor under the stated host hypotheses. The proof uses a finite lemma on eleven vertices. |
| Bipartite components behind a seven-cut | [Proof](hc7_seven_cut_bipartite_components.md) · [Audit](hc7_seven_cut_bipartite_components_audit.md) · [Verifier](../active/hc7_seven_cut_bipartite_verify.py) · [Independent enumeration](../active/hc7_seven_cut_bipartite_independent.py) | A nonsingleton bipartite component of any order gives a six-colouring or a `K_7` minor. A smallest such component reduces to three connected pieces or a four-cycle with a finite check. |
| Triangle-free components containing an odd cycle | [Proof](hc7_seven_cut_triangle_free_odd_cycle.md) · [Audit](hc7_seven_cut_triangle_free_odd_cycle_audit.md) · [Minor certificates](../active/experiments/hc7_seven_cut_odd_cycle_models.json) | Five pieces of an odd cycle give a finite minor problem with 13,613,670 verified attachments. Together with the bipartite result this forces a triangle in every nonsingleton seven-cut component of a minimum host. |
| Changing the deficient pair at an edge shore | [Proof](hc7_edge_shore_three_connections.md) · [Audit](hc7_edge_shore_three_connections_audit.md) | At rank `(2,2)` each edge has at most two common neighbours, and deleting either edge’s endpoints in a minimum host leaves a six-chromatic graph. |
| Rooted density and edge-shore codegree | [Proof](hc7_edge_shore_codegree_density.md) · [Audit](hc7_edge_shore_codegree_density_audit.md) | Above singleton rank, pairs of codegree at least five intersect pairwise at minimum degree eight or more. At nine or more there is at most one, which must be a nonedge. At that minimum degree an edge-shore deletion is six-chromatic and its common nonneighbours contain an edge. |
| Colouring outside the common neighbourhood of nonadjacent roots | [Proof](hc7_two_root_independent_omissions.md) · [Audit](hc7_two_root_independent_omissions_audit.md) | For nonadjacent `a,b` with `D=N(a)∩N(b)`, if `G−D` is bipartite (and either `a,b` share a component or all non-root components are singletons), then `G` is six-colourable or contains `K_7`; hence at least one root misses both ends of an edge in `G−{a,b}` in every counterexample. |
| Three rooted responses at the H₂ triangle | [Proof](hc7_h2_three_pairs_facial_paths.md) · [Audit](hc7_h2_three_pairs_facial_paths_audit.md) | In a host excluding `K7`, coverage of the three triangle vertices forces nonplanarity on every selected union of three paths and three trees after contracting `56` and adding `34`. No order, connectivity or colouring assumption is needed for this implication. |
| Spanning two-triangle degree-seven neighbourhoods | [Proof](hc7_two_triangle_spanning_family.md) · [Audit](hc7_two_triangle_spanning_family_audit.md) | Every seven-connected graph with `χ(G)≥7` and a degree-seven vertex whose neighbourhood contains `K_1 ∨ (K_3 ∪̇ K_3)` as a spanning subgraph (arbitrary cross edges between the triangles) contains a `K_7` minor. |

## Structural results for the `K_7^-` critical host

These results are preserved inputs and earlier checkpoints; the complete
C21 theorem above excludes the hypothetical critical host.

The [structural manuscript](../paper/k7minus-low-degree/main.pdf) is now
a preserved precursor, with its [audit](../paper/k7minus-low-degree/main_audit.md)
unchanged. Its critical-host and density-restricted defect hypotheses
describe empty classes under the new theorems. Its
[independent supporting lemmas](../paper/k7minus-low-degree/README.md#surviving-independent-content)
retain their separate scopes.

| Theorem | Proof and audit | Consequence |
|---|---|---|
| A low-codegree edge at every degree-eight vertex in a six-connected target-free graph | [Proof](hc7_k7minus_sixconnected_degree_eight_low_codegree.md) · [two GREEN internal audits](hc7_k7minus_sixconnected_degree_eight_low_codegree_audit.md) | Uses a deterministic finite local lemma and an unbounded host reduction; proves the defect ladder `D(G)>=20+kappa(G)` and upgrades the critical-host count to `n_8>=27+tau`. |
| Capacity of a seven-vertex cut in the critical host | [Proof](hc7_k7minus_critical_seven_cut_capacity.md) · [GREEN audit](hc7_k7minus_critical_seven_cut_capacity_audit.md) | Leaves two or three components and sharply constrains their boundary-full connected subgraphs and boundary colouring. |
| Three-component `3,2,2` seven-cut colouring | [Proof](hc7_k7minus_three_component_seven_cut_exclusion.md) · [GREEN audit](hc7_k7minus_three_component_seven_cut_exclusion_audit.md) | Seven-connectivity, proper-minor six-colourability and the stated boundary partition suffice; no excluded-minor hypothesis. Its old C21 critical-host consequence is superseded. |
| Safe literal-core contractions in the critical host | [First safe edge](hc7_k44_critical_safe_contraction.md) · [preservation refinement](hc7_k44_safe_contraction_preservation.md) · [GREEN audit](hc7_k44_safe_contraction_preservation_audit.md) | The first safe quotient is seven-connected. Exterior order at least eight gives a second safe contraction preserving seven-connectivity. No unbounded induction or literal T44 closure follows. |

The C21 critical-host consequences are historical, not further restrictions
on an HC7 counterexample. Only independently stated hypotheses may be reused.

The [five-root density application](hc7_five_root_density_sixcut.md), with
its [GREEN audit](hc7_five_root_density_sixcut_audit.md), closes every
three-component six-cut with four, five or six boundary edges in the
six-connected `4n` target. This uses the external five-root universality
theorem. The remaining cases in that former programme are now subsumed
by the global density theorem; their stronger local assertions do not follow.
The [triangle-boundary construction](hc7_c21_triangle_boundary_sixcut.md),
with its [audit](hc7_c21_triangle_boundary_sixcut_audit.md), also closes the
three-edge triangle case for arbitrary component orders.

## Results towards Conjecture 19

Here `Q=K_7-2K_2`, with two independent edges deleted. The conjecture
asserts that every Q-minor-free graph is six-colourable. It is resolved by
[Dvořák–Norin–Rahman, Theorem 1.1](https://arxiv.org/html/2609.17760v1),
not by the work below. These are preserved results from our earlier attack.
The
[cycle-case theorem](hc7_degree8_cycle_triangle_closure.md), with
[two](hc7_degree8_cycle_triangle_closure_audit.md)
[GREEN audits](hc7_degree8_cycle_triangle_closure_second_audit.md), closes
the entire five-cycle-and-triangle case for arbitrary host order.
The [wheel theorem's colouring corollary](hc7_rooted_wheel_extension.md#7-colourful-sets-and-the-double-critical-branch)
gives Q in every five-connected seven-chromatic graph with an edge xy
such that `chi(G-{x,y})=5`. Thus the remaining two-triangle critical-host
branch has `chi(G-{x,y})=6`. The
[exterior colour bound](hc7_two_triangle_exterior_colour_bound.md), with
[two](hc7_two_triangle_exterior_colour_bound_audit.md)
[GREEN audits](hc7_two_triangle_exterior_colour_bound_second_audit.md),
also closes the entire four-chromatic exterior branch: under the actual
structural hypotheses `chi(G)<=max{4,chi(G-N[v])+2}`. Hence the remaining
exterior had chromatic number five or six. The external density theorem
now excludes that host directly.

The [global codegree theorem](hc7_global_edge_codegree.md), with its
[audit](hc7_global_edge_codegree_audit.md), bounds every edge's common
neighbours by four and permits two arbitrary consecutive contractions
without creating a literal K5-minus. A suitable paired-clique quotient
retains six-connectivity and at most one degree-seven vertex; further
iteration and the global minor construction remain unproved.

The
[cycle-and-triangle](hc7_degree8_cycle_exterior.md) and
[two-triangle](hc7_degree8_two_triangle_exterior.md) exterior theorems, with
their [first](hc7_degree8_cycle_exterior_audit.md) and
[second](hc7_degree8_two_triangle_exterior_audit.md) GREEN audits, make
`G-N[v]` connected and full to all eight neighbours in both
spanning configurations. The cycle case also gives exterior minimum degree
five. Neither theorem supplies the remaining simultaneous allocation.
The [cycle-complement theorem](hc7_cycle_triangle_complement_three_connectivity.md),
with [two](hc7_cycle_triangle_complement_three_connectivity_audit.md)
[GREEN audits](hc7_cycle_triangle_complement_three_connectivity_second_audit.md),
excludes every two-cut of `G-v-C` and supplies an input to the cycle-case
closure above.
The [two-triangle separator theorem](hc7_two_triangle_separator_allocation.md),
with its [GREEN audit](hc7_two_triangle_separator_allocation_audit.md), makes
each A-side two-connected and its minimal torso four-connected. Building
on it, the [complement theorem](hc7_two_triangle_complement_four_connectivity.md),
with [two](hc7_two_triangle_complement_four_connectivity_audit.md)
[GREEN audits](hc7_two_triangle_complement_four_connectivity_second_audit.md),
closes the entire three-cut case: both `G-v-A` and `G-v-B` are four-connected.
Its explicit region and port constructions preserve disjoint original bags.
The [spanning-helper theorem](hc7_two_triangle_exterior_helpers.md), with
its [GREEN audit](hc7_two_triangle_exterior_helpers_audit.md), now makes
the exterior plus `x,y` two-connected and gives two spanning x/y-rooted
parts with all but at most one contact to either specified triangle.
The [two-response theorem](hc7_two_triangle_two_responses.md), with its
[GREEN audit](hc7_two_triangle_two_responses_audit.md), strengthens this:
at most one root of either triangle can occur in an exterior four-boundary
of its complementary deletion, so at least two root deletions succeed.
These responses do not give a common partition for both triangles or the
additional division of the parts needed for the global construction.
The [central-root normalization](hc7_seven_boundary_path_allocation.md),
with its [GREEN audit](hc7_seven_boundary_path_allocation_audit.md),
concentrates a remaining seven-boundary model on three port bags and one
path; distinct boundary contacts in those bags are still not guaranteed.
The [reserved-neighbour theorem](hc7_two_triangle_reserved_neighbours.md),
with its [GREEN audit](hc7_two_triangle_reserved_neighbours_audit.md),
keeps three of four additional neighbours outside a four-rooted clique.
Its four-failure alternative gives an explicit `Q` construction; the
successful rooted-clique alternative still requires a compatible helper.
The [whole-colour-class reservation](hc7_critical_colour_class_reservation.md),
with its [GREEN audit](hc7_critical_colour_class_reservation_audit.md),
keeps all four additional neighbours outside a rooted four-clique under
the critical colouring hypotheses. It also supplies actual-root K5 schemes
for every independent triple reservation, in both matching branches.
The [scheme-to-wheel deduction](k5_scheme_rooted_wheel.md), with its
[separate internal audit](k5_scheme_rooted_wheel_audit.md), gives a wheel
on all five roots of every K5-scheme, without prescribing the hub.
It therefore reserves the entire independent colour class containing the
triple, as well as v. The
[remaining simultaneous construction](../active/hc7_k44_closure_frontier.md#75-a-neighbourhood-contact-construction)
would choose the triple and wheel so that one component outside the wheel
bags in `G-v` contains the whole triple. This would give Q, but is unproved.
Fully rooted K5 extraction and other seven-bag constructions remain
alternative open routes.

The [colour-path completion](hc7_cycle_colour_path_completion.md), with
its [GREEN audit](hc7_cycle_colour_path_completion_audit.md), extends the
[marked-scheme proof](hc7_marked_k33_scheme_completion.md): any two extra
root connections or the two crossed colour paths suffice. It reduces every
reserved-triple colouring to one two-pair pattern by a single Kempe swap.
The simultaneous endpoint choice in that pattern remains open.

## Selected foundational inputs to the preserved T44 campaign

T44 remains open. Its direct proved inputs are maintained in the
[technical frontier](../active/hc7_k44_closure_frontier.md).
The following are selected foundational results:

- [branch-model normal forms and the double-cone theorem](hc7_k44_branch_model_and_double_cone.md), with [audit](hc7_k44_branch_model_and_double_cone_audit.md);
- [the restriction on exact seven-cut boundaries](hc7_k44_fourconnected_seven_boundary_double_cone.md), with [audit](hc7_k44_fourconnected_seven_boundary_double_cone_audit.md);
- [connectivity of the exterior of a literal `K_{4,4}`](hc7_literal_k44_exterior_threeconnectivity.md), with [audit](hc7_literal_k44_exterior_threeconnectivity_audit.md);
- [four-portal triangle completion](hc7_k44_four_portal_triangle_completion.md), with [audit](hc7_k44_four_portal_triangle_completion_audit.md);
- [the three-portal `K_4` dichotomy](hc7_k44_three_portal_k4_tetrahedral_dichotomy.md), with [audit](hc7_k44_three_portal_k4_tetrahedral_dichotomy_audit.md); and
- [the weighted-splitter small-atom reduction](hc7_k44_weighted_splitter_small_atom_reduction.md), with [audit](hc7_k44_weighted_splitter_small_atom_reduction_audit.md).

The [local-normal-forms cold audit](hc7_k44_closure_local_normal_forms_audit.md)
checks its five named statements at pinned revisions and states explicitly
what it does not prove.  The later direct literal reductions—positive-atom
elimination, the minimum-blocker theorem, the contraction trace, both trace
eliminations, and the joint-contact separator theorem—are navigated from the
technical frontier. The unproved completion obligations remain in the
[T44 technical frontier](../active/hc7_k44_closure_frontier.md).

The audited [three-support bond and three-cut
reduction](hc7_k44_three_support_bond_and_threecut_reduction.md) lowers the
terminal threshold to any three split supports, eliminates the entire
four-connected nonsingleton case and proves that every surviving three-cut
has exactly two components.  The adjacent [two-component support normal
form](hc7_k44_two_component_threecut_support_normal_form.md) reduces those
cuts to two exact support-incidence types and then to a smallest
three-support side with a four-connected triangle-boundary torso.  Neither
result proves the remaining torso bisection lemma.

The earlier nonsingleton two-helper criterion also has an audited
[spanning and split-count normal form](hc7_k44_spanning_two_helper_split_count.md):
unused blocker components can be absorbed without increasing defect, after
which the exact threshold is three split supports when the second side sees
`b` and four when it misses `b`.  This remains useful bookkeeping, but the
later `b`-independent three-support construction supersedes it as the live
terminal threshold.

## Finding other material

The directory also contains route-internal lemmas, finite results, audit
notes and historical promoted claims.  Use the repository search and context
tools described in [`../tools/README.md`](../tools/README.md), then check the
ledger and the adjacent audit before relying on a result.  Frozen proof
routes are navigated from the ledger; refuted intermediate principles belong
in [`../barriers/`](../barriers/), and superseded work belongs in
[`../archive/`](../archive/).
