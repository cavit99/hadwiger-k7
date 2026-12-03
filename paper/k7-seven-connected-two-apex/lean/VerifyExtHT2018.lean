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
#check_ht_axioms Paper2.Surfaces.WeaklyFourConnected.small_strict_shore
#check_ht_axioms Paper2.Surfaces.HegdeThomas.boundsUnboundedFace_of_closedDomain
#check_ht_axioms Paper2.Surfaces.HegdeThomas.boundsUnboundedFace_of_ruralSociety
#check_ht_axioms Paper2.Surfaces.HegdeThomas.boundsUnboundedFace_or_cross
#check_ht_axioms Paper2.Surfaces.HegdeThomas.bridgePatch_owns_interior
#check_ht_axioms Paper2.Surfaces.HegdeThomas.locallyPlanar_or_assigned_cross
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.image_triangle_isCircuit
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_face_cross
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.ofHom
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.image_ofHom_verts
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_locallyPlanar_of_subgraph
