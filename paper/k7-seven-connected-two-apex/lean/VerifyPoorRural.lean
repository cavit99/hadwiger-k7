import Paper2.ExtKNTW18.PoorRuralRegions
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command Paper2.ExtKNTW18

elab "#audit_poor_rural " name:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
  let axioms ← collectAxioms name
  let expected := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.size == expected.size && expected.all axioms.contains do
    throwError "{name} has axiom dependencies {axioms.toList}; expected {expected.toList}"
  elabCommand (← `(command| #print axioms $(mkIdent name)))

#audit_poor_rural OrderedMinimumBumpRegions.disjoint_roots
#audit_poor_rural OrderedMinimumBumpRegions.left_vertices_in_other_right
#audit_poor_rural OrderedMinimumBumpRegions.exiting_bump_avoiding_spokes
#audit_poor_rural OrderedMinimumBumpRegions.exiting_bumps_and_spokes
