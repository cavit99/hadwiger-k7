import Section6Pilot.Attach112459
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00

namespace Section6Pilot.Assemble112459
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112459 Attach112459
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
structure LastRows (v : Nat → Prop) : Prop where
  c8796 : v 54 → ¬ v 57 → False
  c8799 : v 1 → ¬ v 29 → False
  c8800 : v 1 → ¬ v 14 → False
  c8801 : v 1 → ¬ v 7 → False
  c8802 : v 54 → ¬ v 82 → False
  c8803 : v 54 → ¬ v 67 → False
  c8804 : v 54 → ¬ v 60 → False
  c8805 : v 20 → ¬ v 36 → False
  c8806 : v 20 → ¬ v 35 → False
  c8808 : v 73 → ¬ v 89 → False
  c8809 : v 73 → ¬ v 88 → False
  c8812 : v 20 → ¬ v 25 → False
  c8815 : v 73 → ¬ v 78 → False
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 112459)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) (hr : LastRows (val t A B rest)) :
    R112459.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 3 (by decide)⟩, ⟨no 6 (by decide), no 10 (by decide)⟩⟩, ⟨⟨no 13 (by decide), no 17 (by decide)⟩, ⟨no 19 (by decide), no 21 (by decide)⟩⟩⟩, ⟨⟨⟨no 24 (by decide), no 28 (by decide)⟩, ⟨no 34 (by decide), no 35 (by decide)⟩⟩, ⟨⟨no 41 (by decide), no 42 (by decide)⟩, ⟨row241 h.agree rest, row249 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row250 h.agree rest, row253 h.agree rest⟩, ⟨row256 h.agree rest, row307 h.agree rest⟩⟩, ⟨⟨row311 h.agree rest, row313 h.agree rest⟩, ⟨row317 h.agree rest, row318 h.agree rest⟩⟩⟩, ⟨⟨⟨row319 h.agree rest, row320 h.agree rest⟩, ⟨row333 h.agree rest, row334 h.agree rest⟩⟩, ⟨⟨row373 h.agree rest, row374 h.agree rest⟩, ⟨row379 h.agree rest, row381 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row382 h.agree rest, row387 h.agree rest⟩, ⟨row437 h.agree rest, row438 h.agree rest⟩⟩, ⟨⟨row443 h.agree rest, row445 h.agree rest⟩, ⟨row446 h.agree rest, row451 h.agree rest⟩⟩⟩, ⟨⟨⟨row501 h.agree rest, row502 h.agree rest⟩, ⟨row507 h.agree rest, row509 h.agree rest⟩⟩, ⟨⟨row510 h.agree rest, row515 h.agree rest⟩, ⟨row565 h.agree rest, row566 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row571 h.agree rest, row573 h.agree rest⟩, ⟨row574 h.agree rest, row579 h.agree rest⟩⟩, ⟨⟨row629 h.agree rest, row633 h.agree rest⟩, ⟨row635 h.agree rest, row639 h.agree rest⟩⟩⟩, ⟨⟨⟨row640 h.agree rest, row641 h.agree rest⟩, ⟨row642 h.agree rest, row655 h.agree rest⟩⟩, ⟨⟨row656 h.agree rest, row695 h.agree rest⟩, ⟨row703 h.agree rest, row704 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row707 h.agree rest, row710 h.agree rest⟩, ⟨row761 h.agree rest lit h.crit h.sep h.cut ha hb, row762 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1639 h.agree rest, row1640 h.agree rest⟩, ⟨row1645 h.agree rest, row1646 h.agree rest⟩⟩⟩, ⟨⟨⟨row1650 h.agree rest, row1652 h.agree rest⟩, ⟨row1706 h.agree rest, row1711 h.agree rest⟩⟩, ⟨⟨row1712 h.agree rest, row1781 h.agree rest⟩, ⟨row1782 h.agree rest, row1784 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1786 h.agree rest, row1835 h.agree rest⟩, ⟨row1836 h.agree rest, row1840 h.agree rest⟩⟩, ⟨⟨row1844 h.agree rest, row1846 h.agree rest⟩, ⟨row1899 h.agree rest, row1900 h.agree rest⟩⟩⟩, ⟨⟨⟨row1904 h.agree rest, row1908 h.agree rest⟩, ⟨row1910 h.agree rest, row1973 h.agree rest⟩⟩, ⟨⟨row1974 h.agree rest, row1976 h.agree rest⟩, ⟨row1978 h.agree rest, row2028 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2033 h.agree rest, row2034 h.agree rest⟩, ⟨row2093 h.agree rest, row2094 h.agree rest⟩⟩, ⟨⟨row2099 h.agree rest, row2100 h.agree rest⟩, ⟨row2104 h.agree rest, row2106 h.agree rest⟩⟩⟩, ⟨⟨⟨row2159 h.agree rest lit h.crit h.sep h.cut ha hb, row2160 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨hr.c8796, hr.c8799⟩⟩, ⟨⟨hr.c8800, hr.c8801⟩, ⟨hr.c8802, hr.c8803⟩⟩⟩⟩, ⟨⟨⟨hr.c8804, hr.c8805⟩, ⟨hr.c8806, hr.c8808⟩⟩, ⟨⟨hr.c8809, hr.c8812⟩, hr.c8815⟩⟩⟩⟩⟩
#print axioms inputs
end Section6Pilot.Assemble112459
