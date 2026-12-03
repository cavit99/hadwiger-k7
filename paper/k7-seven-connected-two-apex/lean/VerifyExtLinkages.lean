import Paper2.ExtLinkages
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_ext_linkages" : command => do
  let env ← getEnv
  let theorems := env.constants.toList.filterMap fun (name, constant) =>
    match constant with
    | .thmInfo _ =>
      if name.toString.startsWith "Paper2.ExtLinkages." && !isPrivateName name &&
          !name.isInternal then some name else none
    | _ => none
  if theorems.isEmpty then
    throwError "No public external input proofs found"
  let required := [
    `Paper2.ExtLinkages.oriented_obstruction_minor_transfer,
    `Paper2.ExtLinkages.crossed_paths_or_gridlet_minor_of_nested_society,
    `Paper2.ExtLinkages.separated_doublecross_disjoint_connector_minor_of_nested_society,
    `Paper2.ExtLinkages.separated_doublecross_joined_toes_leave_annulus,
    `Paper2.ExtLinkages.turtle_one_leg_one_boundary_minor_of_deep_nest,
    `Paper2.ExtLinkages.turtle_boundary_ends_minor_of_deep_nest,
    `Paper2.ExtLinkages.turtle_neck_path_or_disjoint_split,
    `Paper2.ExtLinkages.turtle_disjoint_bodies_neck_path_minor_of_deep_nest]
  for name in required do
    unless theorems.contains name do
      throwError "Missing exported theorem {name}"
  let trusted := [`propext, `Classical.choice, `Quot.sound]
  for name in theorems.toArray.qsort (fun a b => a.toString < b.toString) do
    for axiomName in ← collectAxioms name do
      unless trusted.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"Audited {theorems.length} public external input proofs"

#audit_ext_linkages
