import Paper2.ExtTW2022
import Lean

open Lean Elab Command

/-- Reject any proof dependency outside Lean's standard axioms. -/
elab "#check_tw_axioms " decl:ident : command => do
  let name ← resolveGlobalConstNoOverload decl
  elabCommand (← `(#print axioms $decl))
  for ax in ← collectAxioms name do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwErrorAt decl "Unexpected axiom {ax} in {name}"

#check_tw_axioms Paper2.ExtTW2022.exists_minimum_separator_linkage
#check_tw_axioms Paper2.ExtTW2022.isTight_or_large_linkage
#check_tw_axioms Paper2.ExtTW2022.grounded_side_disjoint_interior_closure_cells
#check_tw_axioms Paper2.ExtTW2022.shallowVortexGridOneIso
#check_tw_axioms Paper2.ExtTW2022.shallowVortexGrid_one_isMinor_iff
#check_tw_axioms Paper2.ExtTW2022.walk_start_mem_disc_of_avoids_boundary
#check_tw_axioms Paper2.ExtTW2022.noose_meets_rim_vortex_walk
#check_tw_axioms Paper2.ExtTW2022.separator_eq_sources_of_two_arms
#check_tw_axioms Paper2.ExtTW2022.grounded_block_ne_of_accumulation
#check_tw_axioms Paper2.ExtTW2022.grounded_trace_vertex_mem_iff
#check_tw_axioms Paper2.ExtTW2022.exists_vortexFree_rendition_of_arranged_pieces
#check_tw_axioms Paper2.ExtTW2022.exists_vortexFree_rendition_of_no_cross
#check_tw_axioms Paper2.ExtTW2022.cyclicPermPullback
#check_tw_axioms Paper2.ExtTW2022.exists_relabelled_disc_rendition
#check_tw_axioms Paper2.ExtTW2022.vortexFreeSide_zero_of_vortexFree_rendition
#check_tw_axioms Paper2.ExtTW2022.vortexFreeSide_of_no_cross_on_retained_side
#check_tw_axioms Paper2.ExtTW2022.vortexFreeSide_orderOne_of_no_cross
#check_tw_axioms Paper2.ExtTW2022.nest_nodeCount_eq_of_forced_rim
#check_tw_axioms Paper2.ExtTW2022.not_mem_interior_closure_cells_of_finite
#check_tw_axioms Paper2.ExtTW2022.exists_separation_of_path_separator
#check_tw_axioms Paper2.ExtTW2022.exists_transport_disc_rendition
#check_tw_axioms Paper2.ExtTW2022.geometric_arm_meets_noose
#check_tw_axioms Paper2.ExtTW2022.geometric_arms_le_noose_boundary
#check_tw_axioms Paper2.ExtTW2022.not_isTight_of_geometric_arms
#check_tw_axioms Paper2.ExtTW2022.nest_nodeCount_eq_of_geometric_reach
#check_tw_axioms Paper2.ExtTW2022.FiniteCellExample.linkage_bound
#check_tw_axioms Paper2.ExtTW2022.FiniteCellExample.separator_bound
#check_tw_axioms Paper2.ExtTW2022.FiniteCellExample.cycle_vertices_eq_rim
#check_tw_axioms Paper2.ExtTW2022.cyclicPermOnSubtype
#check_tw_axioms Paper2.ExtTW2022.cyclicPermOnSubtype_apply_val
#check_tw_axioms Paper2.ExtTW2022.exists_restricted_natural_order
#check_tw_axioms Paper2.ExtTW2022.FiniteCellExample.not_tight_and_no_smaller_nest
#check_tw_axioms Paper2.ExtTW2022.FiniteCellExample.vortexDepthAtMost_zero_of_no_cell_edges
#check_tw_axioms Paper2.ExtTW2022.FiniteCellExample.not_twLemma28_finiteCells_of_realisation
#check_tw_axioms Paper2.ExtTW2022.exists_reachable_shore_of_path_separator
#check_tw_axioms Paper2.ExtTW2022.exists_vortexFree_rendition_of_retained_vertices
#check_tw_axioms Paper2.ExtTW2022.vortexFreeSide_of_small_rim_separator
#check_tw_axioms Paper2.ExtTW2022.twLemma31_of_small_rim_separator
#check_tw_axioms Paper2.ExtTW2022.exists_linkage_to_tight_boundary
#check_tw_axioms Paper2.ExtTW2022.exists_interval_separator_of_twDepthAtMost
#check_tw_axioms Paper2.ExtTW2022.isMinor_of_subdivision
#check_tw_axioms Paper2.ExtTW2022.disjoint_node_edges_of_small_cells
#check_tw_axioms Paper2.ExtTW2022.rim_cycle_edge_arcs_disjoint
#check_tw_axioms Paper2.ExtTW2022.rim_cycle_walks_do_not_cross
#check_tw_axioms Paper2.ExtTW2022.exists_cross_walks
#check_tw_axioms Paper2.ExtTW2022.exists_rim_cycle_indices_of_cross
#check_tw_axioms Paper2.ExtTW2022.exists_crossed_cycle_support
#check_tw_axioms Paper2.ExtTW2022.isMinor_clique_four_of_crossed_cycle
#check_tw_axioms Paper2.ExtTW2022.twLemma31_orderOne
