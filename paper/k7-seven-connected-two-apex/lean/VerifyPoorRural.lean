import Paper2.ExtKNTW18.PoorRuralRegions
import Paper2.ExtKNTW18.PoorRuralTruncations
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
#audit_poor_rural OrderedMinimumBumpRegions.poor_regions_or_exiting_bumps_and_spokes
#audit_poor_rural HasOrderedTruncationLinkage.refl
#audit_poor_rural HasOrderedTruncationLinkage.trans
#audit_poor_rural HasOrderedTruncationLinkage.lift_transaction
#audit_poor_rural HasOrderedTruncationLinkage.depth
#audit_poor_rural HasOrderedTruncationLinkage.lift_windmill
#audit_poor_rural nearlyRural_or_obstruction_of_windmill_in_linked_truncation
#audit_poor_rural exists_minimum_ordered_linked_planarTruncation
