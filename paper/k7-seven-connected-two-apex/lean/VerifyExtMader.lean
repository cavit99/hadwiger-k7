import Paper2.ExtMader
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_ext_mader" theoremName:ident : command => do
  let name := theoremName.getId
  unless ((← getEnv).find? name).isSome do
    throwError "unknown declaration {name}"
  let axioms ← collectAxioms name
  for axiomName in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
      throwError "{name} depends on unexpected axiom {axiomName}"
  elabCommand (← `(command| #print axioms $(mkIdent name)))

#audit_ext_mader Paper2.sanity_K8
#audit_ext_mader Paper2.sanity_K7
#audit_ext_mader Paper2.joinTwo_isTwoApex
