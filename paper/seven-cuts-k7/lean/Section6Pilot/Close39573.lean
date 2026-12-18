import Section6Pilot.Attach39573
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39573
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39573 Attach39573
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 39573)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) : R39573.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 8 (by decide)⟩, ⟨no 12 (by decide), no 20 (by decide)⟩⟩, ⟨⟨no 28 (by decide), no 36 (by decide)⟩, ⟨no 40 (by decide), no 48 (by decide)⟩⟩⟩, ⟨⟨⟨no 59 (by decide), no 60 (by decide)⟩, ⟨no 68 (by decide), no 69 (by decide)⟩⟩, ⟨⟨no 73 (by decide), no 81 (by decide)⟩, ⟨no 85 (by decide), no 86 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨row519 h.agree rest, row533 h.agree rest⟩, ⟨row539 h.agree rest, row545 h.agree rest⟩⟩, ⟨⟨row623 h.agree rest, row643 h.agree rest⟩, ⟨row651 h.agree rest, row657 h.agree rest⟩⟩⟩, ⟨⟨⟨row769 h.agree rest, row783 h.agree rest⟩, ⟨row789 h.agree rest, row791 h.agree rest⟩⟩, ⟨⟨row893 h.agree rest, row911 h.agree rest⟩, ⟨row919 h.agree rest, row921 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1029 h.agree rest, row1043 h.agree rest⟩, ⟨row1049 h.agree rest, row1055 h.agree rest⟩⟩, ⟨⟨row1153 h.agree rest, row1171 h.agree rest⟩, ⟨row1179 h.agree rest, row1185 h.agree rest⟩⟩⟩, ⟨⟨⟨row1289 h.agree rest, row1303 h.agree rest⟩, ⟨row1305 h.agree rest, row1311 h.agree rest⟩⟩, ⟨⟨row1425 h.agree rest, row1439 h.agree rest⟩, ⟨row1445 h.agree rest, row1451 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1551 h.agree rest lit h.crit h.sep h.cut ha hb, row1554 h.agree rest⟩, ⟨row1558 h.agree rest, row1562 h.agree rest⟩⟩, ⟨⟨row1564 h.agree rest, row1658 h.agree rest⟩, ⟨row1662 h.agree rest, row1666 h.agree rest⟩⟩⟩, ⟨⟨⟨row1668 h.agree rest, row1804 h.agree rest⟩, ⟨row1810 h.agree rest, row1812 h.agree rest⟩⟩, ⟨⟨row1814 h.agree rest, row1928 h.agree rest⟩, ⟨row1934 h.agree rest, row1936 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1938 h.agree rest, row2064 h.agree rest⟩, ⟨row2070 h.agree rest, row2072 h.agree rest⟩⟩, ⟨⟨row2074 h.agree rest, row2188 h.agree rest⟩, ⟨row2194 h.agree rest, row2196 h.agree rest⟩⟩⟩, ⟨⟨⟨row2198 h.agree rest, row2324 h.agree rest⟩, ⟨row2330 h.agree rest, row2332 h.agree rest⟩⟩, ⟨⟨row2334 h.agree rest, row2460 h.agree rest⟩, ⟨row2466 h.agree rest, row2468 h.agree rest⟩⟩⟩⟩, ⟨row2470 h.agree rest, row2586 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩
#print axioms inputs

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39573 i j = true) : False := by
  have agree : Realizes G t 39573 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39573 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun _ => False
  let v := val t A B rest
  exact R39573.unsat v (inputs lit h ha hb rest)
#print axioms exclude
end Section6Pilot.Assemble39573
