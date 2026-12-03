import Paper2
import Paper2.Integration.Verify
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_paper2" : command => do
  let env ← getEnv
  let theorems := env.constants.toList.filterMap fun (name, constant) =>
    match constant with
    | .thmInfo _ =>
      if name.toString.startsWith "Paper2." && !isPrivateName name && !name.isInternal then
        some name
      else none
    | _ => none
  let trusted := [`propext, `Classical.choice, `Quot.sound]
  for name in theorems.toArray.qsort (fun a b => a.toString < b.toString) do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless trusted.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"Audited {theorems.length} public Paper2 theorems"

#audit_paper2

#print axioms GraphMinor.GM14.Whitney.exists_faces
