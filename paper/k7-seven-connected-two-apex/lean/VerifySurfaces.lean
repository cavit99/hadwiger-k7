import Paper2.Surfaces
import Lean

open Lean Elab Command

/-- Run the standard printer and reject proof dependencies outside Lean's
three standard axioms. -/
elab "#check_surface_axioms " decl:ident : command => do
  let name ← resolveGlobalConstNoOverload decl
  elabCommand (← `(#print axioms $decl))
  for ax in ← collectAxioms name do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwErrorAt decl "Unexpected axiom {ax} in {name}"

#check_surface_axioms Paper2.Surfaces.MinorCertificate.model
#check_surface_axioms Paper2.Surfaces.kleinMeshJumpModel
#check_surface_axioms Paper2.Surfaces.kleinCutCompletedModel
#check_surface_axioms Paper2.Surfaces.projectiveCuffModel
#check_surface_axioms Paper2.Surfaces.kleinMeshJump_hasK7Minor
#check_surface_axioms Paper2.Surfaces.kleinCutCompleted_hasK7Minor
#check_surface_axioms Paper2.Surfaces.projectiveFaces_edge_incidence
#check_surface_axioms Paper2.Surfaces.projectiveCuff_hasK7Minor

#check_surface_axioms Paper2.Surfaces.LooplessMultigraph.endpoint_adj
#check_surface_axioms Paper2.Surfaces.LooplessMultigraph.liftMinor
#check_surface_axioms Paper2.Surfaces.LooplessMultigraph.isMinor_underlying
#check_surface_axioms Paper2.Surfaces.RespectfulTangle.faceWidth
#check_surface_axioms Paper2.Surfaces.weaklyFourConnected_of_four
#check_surface_axioms Paper2.Surfaces.weaklyFourConnected_of_seven
#check_surface_axioms Paper2.Surfaces.minDegree_of_connected
#check_surface_axioms Paper2.Surfaces.not_minDegree_seven_of_edgeBound
#check_surface_axioms Paper2.Surfaces.extendClique
#check_surface_axioms Paper2.Surfaces.k7_of_rooted_six
#check_surface_axioms Paper2.Surfaces.k7_of_rooted_five

#check_surface_axioms Paper2.Surfaces.diameter_of_ball_cover
#check_surface_axioms Paper2.Surfaces.ncard_high_degree_of_euler
#check_surface_axioms Paper2.Surfaces.projective_core_order_of_cover
#check_surface_axioms Paper2.Surfaces.LiteralDrawing.designated_face_preservation

#check_surface_axioms Paper2.Surfaces.klein_obstruction_of_minDegree
#check_surface_axioms Paper2.Surfaces.cor_3_3_of_triangulation
#check_surface_axioms Paper2.Surfaces.projective_faceWidth_exclusion
#check_surface_axioms Paper2.Surfaces.ArrangementSkeleton.isMinor
#check_surface_axioms Paper2.Surfaces.theorem_3_8_of_triangulations
#check_surface_axioms Paper2.Surfaces.spherical_skeleton_of_high_tangle

#check_surface_axioms Paper2.Surfaces.projectiveFaces_vertex_links
#check_surface_axioms Paper2.Surfaces.jump_ray_disjoint
#check_surface_axioms Paper2.Surfaces.doubleSplitRay_nonintersecting
#check_surface_axioms Paper2.Surfaces.doubleSplitRay_misses_split_vertices

#check_surface_axioms Paper2.Surfaces.attachPrefixes
#check_surface_axioms Paper2.Surfaces.rooted_five_of_prefixes
#check_surface_axioms Paper2.Surfaces.ncard_uncovered_after_cuts
#check_surface_axioms Paper2.Surfaces.ball_cover_with_singletons
#check_surface_axioms Paper2.Surfaces.LiteralDrawing.boundary_uses_whole_edges
#check_surface_axioms Paper2.Surfaces.VortexCutResult.disc_portion
#check_surface_axioms Paper2.Surfaces.cell_interior_empty
#check_surface_axioms Paper2.Surfaces.excludes_shallow_vortex_grid

#check_surface_axioms Paper2.Surfaces.PersistentRegions.hit_card_le
#check_surface_axioms Paper2.Surfaces.PersistentRegions.hit_mono
#check_surface_axioms Paper2.Surfaces.PersistentRegions.inHost_connected
#check_surface_axioms Paper2.Surfaces.PersistentRegions.inHost_avoids
#check_surface_axioms Paper2.Surfaces.PersistentRegions.inHost_nested
#check_surface_axioms Paper2.Surfaces.PersistentRegions.isTangle
#check_surface_axioms Paper2.Surfaces.PersistentRegions.hostTangle
#check_surface_axioms Paper2.Surfaces.PersistentRegions.model_in_induced
#check_surface_axioms Paper2.Surfaces.PersistentRegions.no_planar_large_shore

#check_surface_axioms Paper2.Surfaces.projective_core_order_of_cut_regions
#check_surface_axioms Paper2.Surfaces.spherical_skeleton_of_hasTangle
