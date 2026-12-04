import Paper2.ExtKNTW18Nest.StartingCut
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_starting_cut" : command => do
  let env ← getEnv
  let some moduleIdx := env.getModuleIdx? `Paper2.ExtKNTW18Nest.StartingCut
    | throwError "Missing StartingCut module"
  let trusted := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, constant) in env.constants.toList do
    if env.getModuleIdxFor? name == some moduleIdx then
      match constant with
      | .axiomInfo _ => throwError "Unexpected axiom in StartingCut: {name}"
      | .thmInfo _ =>
        for axiomName in ← collectAxioms name do
          unless trusted.contains axiomName do
            throwError "{name} depends on unexpected axiom {axiomName}"
        unless isPrivateName name || name.isInternal do
          elabCommand (← `(command| #print axioms $(mkIdent name)))
          count := count + 1
      | _ => pure ()
  if count == 0 then
    throwError "No public theorems found in StartingCut"

#audit_starting_cut
