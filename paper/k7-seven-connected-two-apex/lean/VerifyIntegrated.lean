import Paper2
import Paper2.HighTangle
import Paper2.Integration.Verify
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command in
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
  logInfo m!"Audited {count} Paper 2 declarations"

#print axioms Paper2.Surfaces.theorem_3_8
#print axioms Paper2.Integration.surfaceExternalInputs_of_HT2018
#print axioms Paper2.Integration.dt2014RootedMinor
#print axioms Paper2.Integration.projectiveEuler
#print axioms Paper2.Integration.Koman.kleinMissing_drawing
#print axioms Paper2.Integration.Koman.koman1969
#print axioms Paper2.Integration.dt2014_28Placed
#print axioms Paper2.Integration.dt2014_32Statement
#print axioms Paper2.Integration.theorem_3_8_of_pending
#print axioms Paper2.Integration.placedDT2014_28_projection
#print axioms Paper2.Integration.vortexSurgery_of_pending
#print axioms Paper2.Integration.sphereOnlyTangle_of_pending
