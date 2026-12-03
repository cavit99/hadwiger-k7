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
#check_ht_axioms Paper2.Surfaces.HegdeThomas.boundsUnboundedFace_or_cross_of_weaklyFourConnected
#check_ht_axioms Paper2.Surfaces.HegdeThomas.locallyPlanar_or_assigned_cross_of_weaklyFourConnected
#check_ht_axioms Paper2.Surfaces.HegdeThomas.exists_minorContacts
#check_ht_axioms Paper2.Surfaces.HegdeThomas.MinorContacts.exists_split_minor
#check_ht_axioms Paper2.Surfaces.HegdeThomas.tree_contact_split_or_arms
#check_ht_axioms Paper2.Surfaces.HegdeThomas.BranchArms.exists_subdivision
#check_ht_axioms Paper2.Surfaces.HegdeThomas.MinorContacts.split_or_arms
#check_ht_axioms Paper2.Surfaces.HegdeThomas.subdivision_or_split_minor
#check_ht_axioms Paper2.Surfaces.HegdeThomas.exists_conforming_expansion_subdivision_or_nonconforming_split
#check_ht_axioms Paper2.Surfaces.WeaklyFourConnected.small_opposite_shore
#check_ht_axioms Paper2.Surfaces.WeaklyFourConnected.exists_escape
#check_ht_axioms Paper2.Surfaces.HegdeThomas.outside_bridgePatch
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.exists_replaceSegment
#check_ht_axioms Paper2.Surfaces.HegdeThomas.Subdivision.exists_nonconfluent_branch_of_outside
#check_ht_axioms Paper2.Surfaces.HegdeThomas.crossing_length_ge_four
#check_ht_axioms Paper2.Surfaces.HegdeThomas.crossing_order_of_length_four
#check_ht_axioms Paper2.Surfaces.HegdeThomas.exists_escape_from_crossed_patch
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_face_outside
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_face_cross_with_escape
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_K7_of_four_rim_paths
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_K7_of_four_vertex_cross
#check_ht_axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_locallyPlanar_or_K7_of_short_rims
