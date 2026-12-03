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
