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
