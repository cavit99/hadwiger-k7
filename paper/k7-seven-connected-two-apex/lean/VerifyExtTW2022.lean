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
