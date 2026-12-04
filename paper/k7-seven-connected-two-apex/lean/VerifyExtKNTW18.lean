import Paper2.ExtKNTW18
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_ext_kntw18" : command => do
  let env ← getEnv
  let theorems := env.constants.toList.filterMap fun (name, constant) =>
    match constant with
    | .thmInfo _ =>
      if name.toString.startsWith "Paper2.ExtKNTW18." && !isPrivateName name &&
          !name.isInternal then some name else none
    | _ => none
  if theorems.isEmpty then
    throwError "No public KNTW 1.8 proofs found"
  let trusted := [`propext, `Classical.choice, `Quot.sound]
  for name in theorems.toArray.qsort (fun a b => a.toString < b.toString) do
    for axiomName in ← collectAxioms name do
      unless trusted.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"Audited {theorems.length} public KNTW 1.8 development proofs"

#check (Paper2.ExtKNTW18.not_bounded_depth_classification :
  ¬ Paper2.ExtKNTW18.UnnestedBoundedDepthCosmopolitanClassification)

#audit_ext_kntw18
