import Section6Pilot.Attach36646
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00

namespace Section6Pilot.Assemble36646
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask36646 Attach36646
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
structure LastRows (v : Nat → Prop) : Prop where
  c31023 : v 5 → ¬ v 71 → False
  c31026 : v 128 → ¬ v 194 → False
  c31311 : v 15 → ¬ v 97 → False
  c31314 : v 138 → ¬ v 220 → False
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 36646)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) (hr : LastRows (val t A B rest)) :
    R36646.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨no 68 (by decide), no 70 (by decide)⟩, ⟨no 94 (by decide), no 96 (by decide)⟩⟩, ⟨⟨row581 h.agree rest, row582 h.agree rest⟩, ⟨row675 h.agree rest, row676 h.agree rest⟩⟩⟩, ⟨⟨⟨row684 h.agree rest, row815 h.agree rest⟩, ⟨row816 h.agree rest, row983 h.agree rest⟩⟩, ⟨⟨row984 h.agree rest, row990 h.agree rest⟩, ⟨row1131 h.agree rest, row1132 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1134 h.agree rest, row1233 h.agree rest⟩, ⟨row1234 h.agree rest, row1379 h.agree rest⟩⟩, ⟨⟨row1380 h.agree rest, row1382 h.agree rest⟩, ⟨row1511 h.agree rest, row1512 h.agree rest⟩⟩⟩, ⟨⟨⟨row1615 h.agree rest lit h.crit h.sep h.cut ha hb, row1616 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row1624 h.agree rest, row1724 h.agree rest⟩⟩, ⟨⟨row1858 h.agree rest, row2030 h.agree rest⟩, ⟨row2176 h.agree rest, row2276 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2424 h.agree rest, row2554 h.agree rest⟩, ⟨row2658 h.agree rest lit h.crit h.sep h.cut ha hb, row12571 h.agree rest⟩⟩, ⟨⟨row12573 h.agree rest, row12661 h.agree rest⟩, ⟨row12663 h.agree rest, row12793 h.agree rest⟩⟩⟩, ⟨⟨⟨row12795 h.agree rest, row12909 h.agree rest⟩, ⟨row12911 h.agree rest, row13051 h.agree rest⟩⟩, ⟨⟨row13055 h.agree rest, row13153 h.agree rest⟩, ⟨row13155 h.agree rest, row13311 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨row13315 h.agree rest, row13477 h.agree rest⟩, ⟨row13479 h.agree rest, row13613 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨hr.c31023, hr.c31026⟩, ⟨hr.c31311, hr.c31314⟩⟩⟩⟩⟩
#print axioms inputs
end Section6Pilot.Assemble36646
