import Section6Pilot.Attach112614
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00

namespace Section6Pilot.Assemble112614
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112614 Attach112614
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
structure LastRows (v : Nat → Prop) : Prop where
  c8591 : v 427 → ¬ v 3 → False
  c8592 : v 427 → ¬ v 28 → False
  c8599 : v 2 → ¬ v 427 → ¬ v 6 → False
  c8601 : v 2 → ¬ v 427 → ¬ v 3 → False
  c8602 : v 428 → ¬ v 48 → False
  c8603 : v 428 → ¬ v 73 → False
  c8605 : v 428 → ¬ v 66 → False
  c8607 : v 428 → ¬ v 55 → False
  c8610 : v 47 → ¬ v 428 → ¬ v 51 → False
  c8613 : v 2 → ¬ v 28 → False
  c8614 : v 2 → ¬ v 21 → False
  c8615 : v 2 → ¬ v 10 → False
  c8616 : v 47 → ¬ v 73 → False
  c8617 : v 47 → ¬ v 66 → False
  c8618 : v 47 → ¬ v 55 → False
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 112614)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) (hr : LastRows (val t A B rest)) :
    R112614.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨no 2 (by decide), no 5 (by decide)⟩, ⟨no 9 (by decide), no 14 (by decide)⟩⟩, ⟨⟨no 20 (by decide), no 24 (by decide)⟩, ⟨no 27 (by decide), no 34 (by decide)⟩⟩⟩, ⟨⟨⟨row218 h.agree rest, row222 h.agree rest⟩, ⟨row223 h.agree rest, row224 h.agree rest⟩⟩, ⟨⟨row227 h.agree rest, row229 h.agree rest⟩, ⟨row231 h.agree rest, row232 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row233 h.agree rest, row234 h.agree rest⟩, ⟨row271 h.agree rest, row272 h.agree rest⟩⟩, ⟨⟨row273 h.agree rest, row274 h.agree rest⟩, ⟨row275 h.agree rest, row276 h.agree rest⟩⟩⟩, ⟨⟨⟨row324 h.agree rest, row328 h.agree rest⟩, ⟨row329 h.agree rest, row330 h.agree rest⟩⟩, ⟨⟨row333 h.agree rest, row335 h.agree rest⟩, ⟨row337 h.agree rest, row338 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row339 h.agree rest, row340 h.agree rest⟩, ⟨row397 h.agree rest, row398 h.agree rest⟩⟩, ⟨⟨row399 h.agree rest, row400 h.agree rest⟩, ⟨row401 h.agree rest, row402 h.agree rest⟩⟩⟩, ⟨⟨⟨row453 h.agree rest, row454 h.agree rest⟩, ⟨row455 h.agree rest, row456 h.agree rest⟩⟩, ⟨⟨row461 h.agree rest, row462 h.agree rest⟩, ⟨row501 h.agree rest, row502 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row547 h.agree rest, row548 h.agree rest⟩, ⟨row549 h.agree rest, row550 h.agree rest⟩⟩, ⟨⟨row555 h.agree rest, row556 h.agree rest⟩, ⟨row601 h.agree rest, row602 h.agree rest⟩⟩⟩, ⟨⟨⟨row641 h.agree rest lit h.crit h.sep h.cut ha hb, row642 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row7797 h.agree rest, row7798 h.agree rest⟩⟩, ⟨⟨row7801 h.agree rest, row7802 h.agree rest⟩, ⟨row7804 h.agree rest, row7811 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7812 h.agree rest, row7861 h.agree rest⟩, ⟨row7862 h.agree rest, row7867 h.agree rest⟩⟩, ⟨⟨row7868 h.agree rest, row7869 h.agree rest⟩, ⟨row7870 h.agree rest, row7903 h.agree rest⟩⟩⟩, ⟨⟨⟨row7904 h.agree rest, row7959 h.agree rest⟩, ⟨row7960 h.agree rest, row8029 h.agree rest⟩⟩, ⟨⟨row8030 h.agree rest, row8075 h.agree rest⟩, ⟨row8076 h.agree rest, row8121 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row8122 h.agree rest, row8125 h.agree rest⟩, ⟨row8126 h.agree rest, row8127 h.agree rest⟩⟩, ⟨⟨row8128 h.agree rest, row8157 h.agree rest⟩, ⟨row8158 h.agree rest, row8161 h.agree rest⟩⟩⟩, ⟨⟨⟨row8162 h.agree rest, row8164 h.agree rest⟩, ⟨row8171 h.agree rest, row8172 h.agree rest⟩⟩, ⟨⟨row8207 h.agree rest lit h.crit h.sep h.cut ha hb, row8208 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨hr.c8591, hr.c8592⟩⟩⟩⟩⟩, ⟨⟨⟨⟨hr.c8599, hr.c8601⟩, ⟨hr.c8602, hr.c8603⟩⟩, ⟨⟨hr.c8605, hr.c8607⟩, ⟨hr.c8610, hr.c8613⟩⟩⟩, ⟨⟨⟨hr.c8614, hr.c8615⟩, ⟨hr.c8616, hr.c8617⟩⟩, hr.c8618⟩⟩⟩⟩
#print axioms inputs
end Section6Pilot.Assemble112614
