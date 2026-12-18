import Section6Pilot.Attach104011
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00

namespace Section6Pilot.Assemble104011
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104011 Attach104011
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
structure LastRows (v : Nat → Prop) : Prop where
  c17307 : v 87 → ¬ v 101 → False
  c17308 : v 6 → ¬ v 9 → False
  c17311 : v 92 → ¬ v 95 → False
  c17314 : v 6 → ¬ v 65 → False
  c17315 : v 6 → ¬ v 55 → False
  c17327 : v 21 → ¬ v 61 → False
  c17330 : v 107 → ¬ v 147 → False
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 104011)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) (hr : LastRows (val t A B rest)) :
    R104011.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 5 (by decide), no 8 (by decide)⟩⟩, ⟨⟨no 14 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 25 (by decide)⟩⟩⟩, ⟨⟨⟨no 26 (by decide), no 29 (by decide)⟩, ⟨no 35 (by decide), no 40 (by decide)⟩⟩, ⟨⟨no 43 (by decide), no 44 (by decide)⟩, ⟨no 50 (by decide), no 51 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 54 (by decide), no 60 (by decide)⟩, ⟨no 63 (by decide), no 64 (by decide)⟩⟩, ⟨⟨row391 h.agree rest, row396 h.agree rest⟩, ⟨row397 h.agree rest, row404 h.agree rest⟩⟩⟩, ⟨⟨⟨row405 h.agree rest, row412 h.agree rest⟩, ⟨row413 h.agree rest, row481 h.agree rest⟩⟩, ⟨⟨row489 h.agree rest, row493 h.agree rest⟩, ⟨row498 h.agree rest, row502 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row508 h.agree rest, row509 h.agree rest⟩, ⟨row595 h.agree rest, row603 h.agree rest⟩⟩, ⟨⟨row604 h.agree rest, row605 h.agree rest⟩, ⟨row607 h.agree rest, row610 h.agree rest⟩⟩⟩, ⟨⟨⟨row617 h.agree rest, row620 h.agree rest⟩, ⟨row708 h.agree rest, row709 h.agree rest⟩⟩, ⟨⟨row714 h.agree rest, row730 h.agree rest⟩, ⟨row738 h.agree rest, row822 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row823 h.agree rest, row828 h.agree rest⟩, ⟨row844 h.agree rest, row852 h.agree rest⟩⟩, ⟨⟨row937 h.agree rest, row939 h.agree rest⟩, ⟨row945 h.agree rest, row946 h.agree rest⟩⟩⟩, ⟨⟨⟨row947 h.agree rest, row952 h.agree rest⟩, ⟨row959 h.agree rest, row962 h.agree rest⟩⟩, ⟨⟨row1051 h.agree rest, row1059 h.agree rest⟩, ⟨row1063 h.agree rest, row1068 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1072 h.agree rest, row1078 h.agree rest⟩, ⟨row1079 h.agree rest, row1173 h.agree rest⟩⟩, ⟨⟨row1178 h.agree rest, row1179 h.agree rest⟩, ⟨row1186 h.agree rest, row1187 h.agree rest⟩⟩⟩, ⟨⟨⟨row1194 h.agree rest, row1195 h.agree rest⟩, ⟨row1262 h.agree rest lit h.crit h.sep h.cut ha hb, row1263 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4349 h.agree rest, row4355 h.agree rest⟩, ⟨row4359 h.agree rest, row4447 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4449 h.agree rest, row4457 h.agree rest⟩, ⟨row4561 h.agree rest, row4567 h.agree rest⟩⟩, ⟨⟨row4571 h.agree rest, row4675 h.agree rest⟩, ⟨row4789 h.agree rest, row4903 h.agree rest⟩⟩⟩, ⟨⟨⟨row4909 h.agree rest, row4913 h.agree rest⟩, ⟨row5017 h.agree rest, row5027 h.agree rest⟩⟩, ⟨⟨row5029 h.agree rest, row5131 h.agree rest⟩, ⟨row5137 h.agree rest, row5141 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5229 h.agree rest lit h.crit h.sep h.cut ha hb, row7210 h.agree rest⟩, ⟨row7224 h.agree rest, row7300 h.agree rest⟩⟩, ⟨⟨row7316 h.agree rest, row7418 h.agree rest⟩, ⟨row7426 h.agree rest, row7536 h.agree rest⟩⟩⟩, ⟨⟨⟨row7544 h.agree rest, row7650 h.agree rest⟩, ⟨row7658 h.agree rest, row7760 h.agree rest⟩⟩, ⟨⟨row7768 h.agree rest, row7870 h.agree rest⟩, ⟨row7886 h.agree rest, row7992 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row8006 h.agree rest, row8076 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row16638 h.agree rest, row16716 h.agree rest⟩⟩, ⟨⟨row16792 h.agree rest, row16868 h.agree rest⟩, ⟨row16876 h.agree rest, row16878 h.agree rest⟩⟩⟩, ⟨⟨⟨row16958 h.agree rest, row16960 h.agree rest⟩, ⟨row17034 h.agree rest, row17042 h.agree rest⟩⟩, ⟨⟨row17044 h.agree rest, row17126 h.agree rest⟩, ⟨row17220 h.agree rest, row17294 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨hr.c17307, hr.c17308⟩, ⟨hr.c17311, hr.c17314⟩⟩, ⟨⟨hr.c17315, hr.c17327⟩, hr.c17330⟩⟩⟩
#print axioms inputs
end Section6Pilot.Assemble104011
