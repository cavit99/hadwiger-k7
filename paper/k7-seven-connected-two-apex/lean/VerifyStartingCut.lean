import Paper2.ExtKNTW18Nest.StartingCutAnnulus
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_starting_cut" : command => do
  let env ← getEnv
  let modules := #[`Paper2.ExtKNTW18Nest.StartingCut,
    `Paper2.ExtKNTW18Nest.StartingCutGluing, `Paper2.ExtKNTW18Nest.StartingCutLinkage,
    `Paper2.ExtKNTW18Nest.StartingCutStrict, `Paper2.ExtKNTW18Nest.StartingCutAnnulus]
  let moduleIndices ← modules.mapM fun name => do
    let some idx := env.getModuleIdx? name | throwError "Missing module {name}"
    pure idx
  let trusted := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, constant) in env.constants.toList do
    if (env.getModuleIdxFor? name).any moduleIndices.contains then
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
