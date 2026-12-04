import Paper2.ExtKNTW18Nest
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

#check Paper2.ExtKNTW18Nest.compatible_start_kntw_lemma_9_3
#check Paper2.ExtKNTW18Nest.split_nest_obstruction_or_leap_or_nested_bounded_depth
#check Paper2.ExtKNTW18Nest.kntwlarge_1_8_simple_of_two_s_plus_one

elab "#audit_ext_kntw18_nest" : command => do
  let env ← getEnv
  let constants := env.constants.toList
  for (name, constant) in constants do
    if name.toString.startsWith "Paper2.ExtKNTW18Nest." ||
        name.toString.startsWith "_private.Paper2.ExtKNTW18Nest." then
      if let .axiomInfo _ := constant then
        throwError "Unexpected axiom declared in KNTW nest files: {name}"
  let proofs := constants.filterMap fun (name, constant) =>
    if !name.toString.startsWith "Paper2.ExtKNTW18Nest." || isPrivateName name ||
        name.isInternal then none
    else match constant with
      | .thmInfo _ => some name
      | _ => none
  if proofs.isEmpty then
    throwError "No public proofs found in Paper2.ExtKNTW18Nest"
  let trusted := [`propext, `Classical.choice, `Quot.sound]
  for name in proofs.toArray.qsort (fun a b => a.toString < b.toString) do
    for axiomName in ← collectAxioms name do
      unless trusted.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"Audited {proofs.length} public KNTW nest proofs"

#audit_ext_kntw18_nest
