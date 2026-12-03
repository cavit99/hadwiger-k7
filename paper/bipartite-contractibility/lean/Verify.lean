import BipartiteContractibility
import Lean.Util.CollectAxioms

/-! Print each manuscript result's transitive axioms and reject any axiom
outside Lean's standard classical foundations. -/

open Lean Elab Command in
elab "#verify_axioms " id:ident : command => do
  elabCommand (← `(command| #print axioms $id))
  let name ← liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for axiomName in ← collectAxioms name do
    unless allowed.contains axiomName do
      throwErrorAt id "Unexpected axiom {axiomName} in {name}"

open BipartiteContractibility

#verify_axioms Scheme.normalise
#verify_axioms RootPreservingMinor.lift
#verify_axioms contractible_iff_propertyStar
#verify_axioms LabelledGraph.forest_iff_edge_deletion
#verify_axioms exists_maximizing_packing
#verify_axioms packing_upper_bound
#verify_axioms graphic_union_rank
#verify_axioms graphic_union_equality_spans
#verify_axioms EndpointColouring.projection
#verify_axioms EndpointColouring.projection_connected
#verify_axioms EndpointColouring.projection_rank_sum_eq_left_labels
#verify_axioms Projection.minor
#verify_axioms Projection.endpoint
#verify_axioms Projection.card_drop
#verify_axioms Projection.card_lt
#verify_axioms Projection.simultaneous_shore_contraction
#verify_axioms Projection.root_adj_of_all
#verify_axioms bipartite_contractible
#verify_axioms bipartite_propertyStar
#verify_axioms bipartite_radius_two
#verify_axioms Examples.starHost_order
#verify_axioms Examples.starScheme_length
#verify_axioms Examples.star_no_radius_one
#verify_axioms Examples.star_radius_two_attained
#verify_axioms twoNeighbours_iff_degree_ge_two
#verify_axioms IndependentFlow.toScheme
#verify_axioms bipartite_flow_minor
#verify_axioms bipartite_flow_minor_of_degree
#verify_axioms addDemandCycles_bipartition
#verify_axioms addDemandCycles_twoNeighbours
#verify_axioms Scheme.addPrivateCycles
#verify_axioms RootedModel.restrictPrivateCycles
#verify_axioms private_four_cycle_reduction
#verify_axioms bipartite_flow_iff_bipartite_contractibility
#verify_axioms Examples.squareHost_order
#verify_axioms Examples.square_paths_independent
#verify_axioms Examples.squareFlow
#verify_axioms Examples.blr_prefix_singleton
#verify_axioms Examples.blr_right_formula
#verify_axioms Examples.blr_lemma_3_6_counterexample
#verify_axioms Examples.blr_right_overlap
#verify_axioms Examples.square_replacement_rooted_minor
