module

import Paper2.HighTangle
import Lean

#print axioms Paper2.HighTangle.linkable_insert
#print axioms Paper2.HighTangle.linkable_extend
#print axioms Paper2.HighTangle.linkable_iff_sourceLinkage
#print axioms Paper2.HighTangle.Linkable.mono
#print axioms Paper2.HighTangle.linkable_add_block
#print axioms Paper2.HighTangle.pack_fans
#print axioms Paper2.HighTangle.pack_fans_same_label

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [
      ``Paper2.HighTangle.linkable_insert,
      ``Paper2.HighTangle.linkable_extend,
      ``Paper2.HighTangle.linkable_iff_sourceLinkage,
      ``Paper2.HighTangle.Linkable.mono,
      ``Paper2.HighTangle.linkable_add_block,
      ``Paper2.HighTangle.pack_fans,
      ``Paper2.HighTangle.pack_fans_same_label] do
    for axiomName in ← liftCoreM (collectAxioms theoremName) do
      unless allowed.contains axiomName do
        throwError m!"{theoremName} depends on disallowed axiom {axiomName}"
