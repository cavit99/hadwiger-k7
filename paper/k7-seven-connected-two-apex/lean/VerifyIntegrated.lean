import Paper2
import Paper2.ExtHT2018
import Paper2.HighTangle
import Paper2.Integration.FullPaperAssembly
import Paper2.Integration.Verify
import Paper2.Surfaces
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command Paper2.Integration in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    let userName := privateToUserName name
    if (`Paper2).isPrefixOf userName then
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom declaration {name}"
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on unexpected axiom {axiomName}"
      count := count + 1
  for name in [``theorem_1_1_of_bounded, ``corollary_1_2_of_bounded, ``corollary_1_3_of_bounded,
      ``corollary_1_4_of_bounded] do
    let axioms ← collectAxioms name
    for axiomName in allowed do
      unless axioms.contains axiomName do
        throwError "{name} is missing expected axiom {axiomName}"
  logInfo m!"Audited {count} Paper 2 declarations"

#print axioms Paper2.Surfaces.theorem_3_8
#print axioms Paper2.Integration.surfaceExternalInputs_of_HT2018
#print axioms Paper2.Integration.dt2014RootedMinor
#print axioms Paper2.Integration.projectiveEuler
#print axioms Paper2.Integration.Koman.kleinMissing_drawing
#print axioms Paper2.Integration.Koman.koman1969
#print axioms Paper2.Integration.dt2014_28Placed
#print axioms Paper2.Integration.dt2014_32Statement
#print axioms Paper2.Integration.placedDT2014_28_projection

#print axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_HT2018
#print axioms Paper2.HighTangle.annulus
#print axioms Paper2.HighTangle.theorem_4_9
#print axioms Paper2.Integration.surfaceExternalInputs
#print axioms Paper2.Integration.annulusRerouting
#print axioms Paper2.Integration.klein_triangulation_exclusion_unconditional
#print axioms Paper2.Integration.theorem_3_2_unconditional
#print axioms Paper2.Integration.corollary_3_3_unconditional
#print axioms Paper2.Integration.theorem_3_8_unconditional
#print axioms Paper2.Integration.sphereOnlyTangle_unconditional
#print axioms Paper2.Integration.vortexSurgery_unconditional
#print axioms Paper2.Integration.theorem_4_9_of_kntw18
#print axioms Paper2.Integration.theorem_5_7_unconditional
#print axioms Paper2.Integration.theorem_1_1_of_kntw18
#print axioms Paper2.Integration.corollary_1_2_of_kntw18
#print axioms Paper2.Integration.corollary_1_3_of_kntw18
#print axioms Paper2.Integration.corollary_1_4_of_kntw18

#print axioms Paper2.Integration.theorem_1_1_of_bounded
#print axioms Paper2.Integration.corollary_1_2_of_bounded
#print axioms Paper2.Integration.corollary_1_3_of_bounded
#print axioms Paper2.Integration.corollary_1_4_of_bounded
