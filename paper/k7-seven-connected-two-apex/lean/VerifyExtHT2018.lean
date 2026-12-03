import Paper2.ExtHT2018
import Lean

open Lean Elab Command

/-- Reject dependencies outside Lean's three standard axioms. -/
elab "#check_ht_axioms " decl:ident : command => do
  let name ← resolveGlobalConstNoOverload decl
  elabCommand (← `(#print axioms $decl))
  for ax in ← collectAxioms name do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwErrorAt decl "Unexpected axiom {ax} in {name}"

#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.exists_minorModel_ordered
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.isMinor
#check_ht_axioms Paper2.Surfaces.HegdeThomas.exists_minorModel_addEdgeAlong
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.enlargement_of_branch_jump
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.enlargement_of_branch_cross
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.exists_disk_of_pairwise_confluent
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.enlargement_of_jump_of_clique_disks
#check_ht_axioms Paper2.Surfaces.HegdeThomas.IsBridge.exists_attachment_walk
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.exists_bridge_assignment_of_clique_disks
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.clique_in_triangular_disk
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.enlargement_of_jump
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_bridge_assignment
