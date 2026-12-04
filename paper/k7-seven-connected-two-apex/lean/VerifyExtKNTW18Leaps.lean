import Paper2.ExtKNTW18Leaps
import Paper2.ExtKNTW18Leaps.EndpointExample
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_ext_kntw18_leaps" : command => do
  let env ← getEnv
  let theorems := env.constants.toList.filterMap fun (name, constant) =>
    match constant with
    | .thmInfo _ =>
      if name.toString.startsWith "Paper2.ExtKNTW18Leaps." && !isPrivateName name &&
          !name.isInternal then some name else none
    | _ => none
  if theorems.isEmpty then
    throwError "No public proofs found in Paper2.ExtKNTW18Leaps"
  let trusted := [`propext, `Classical.choice, `Quot.sound]
  let target := `Paper2.ExtKNTW18Leaps.leapUpgradeAtDepth25Simple
  unless theorems.contains target do
    throwError "Missing unconditional leap upgrade"
  let targetAxioms ← collectAxioms target
  for expected in trusted do
    unless targetAxioms.contains expected do
      throwError "{target} is missing expected axiom {expected}"
  for name in theorems.toArray.qsort (fun a b => a.toString < b.toString) do
    for axiomName in ← collectAxioms name do
      unless trusted.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"Audited {theorems.length} public KNTW leap and nest proofs"

#audit_ext_kntw18_leaps
