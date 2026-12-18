import Section6Pilot.Attach104022
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch04
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104022
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104022 Attach104022
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 104022)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) : R104022.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨no 41 (by decide), no 47 (by decide)⟩, ⟨no 48 (by decide), no 52 (by decide)⟩⟩, ⟨⟨no 56 (by decide), no 75 (by decide)⟩, ⟨no 76 (by decide), row474 h.agree rest⟩⟩⟩, ⟨⟨⟨row475 h.agree rest, row479 h.agree rest⟩, ⟨row568 h.agree rest, row569 h.agree rest⟩⟩, ⟨⟨row571 h.agree rest, row573 h.agree rest⟩, ⟨row577 h.agree rest, row595 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row703 h.agree rest, row704 h.agree rest⟩, ⟨row705 h.agree rest, row855 h.agree rest⟩⟩, ⟨⟨row856 h.agree rest, row857 h.agree rest⟩, ⟨row957 h.agree rest, row958 h.agree rest⟩⟩⟩, ⟨⟨⟨row959 h.agree rest, row1051 h.agree rest⟩, ⟨row1052 h.agree rest, row1053 h.agree rest⟩⟩, ⟨⟨row1123 h.agree rest, row1125 h.agree rest⟩, ⟨row1129 h.agree rest, row1150 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1151 h.agree rest, row1272 h.agree rest⟩, ⟨row1273 h.agree rest, row1340 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1341 h.agree rest lit h.crit h.sep h.cut ha hb, row6476 h.agree rest⟩, ⟨row6554 h.agree rest, row6624 h.agree rest⟩⟩⟩, ⟨⟨⟨row6758 h.agree rest, row6850 h.agree rest⟩, ⟨row6968 h.agree rest, row7070 h.agree rest⟩⟩, ⟨⟨row7218 h.agree rest, row7304 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row10566 h.agree rest, row10567 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row10680 h.agree rest, row10681 h.agree rest⟩, ⟨row10752 h.agree rest, row10753 h.agree rest⟩⟩, ⟨⟨row10886 h.agree rest, row10887 h.agree rest⟩, ⟨row10984 h.agree rest, row10985 h.agree rest⟩⟩⟩, ⟨⟨⟨row11104 h.agree rest, row11105 h.agree rest⟩, ⟨row11242 h.agree rest, row11243 h.agree rest⟩⟩, ⟨⟨row11386 h.agree rest, row11387 h.agree rest⟩, ⟨row11468 h.agree rest lit h.crit h.sep h.cut ha hb, row11469 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14034 h.agree rest, row14036 h.agree rest⟩, ⟨row14118 h.agree rest, row14120 h.agree rest⟩⟩, ⟨⟨row14200 h.agree rest, row14354 h.agree rest⟩, ⟨row14462 h.agree rest, row14568 h.agree rest⟩⟩⟩, ⟨⟨⟨row14664 h.agree rest, row14678 h.agree rest⟩, ⟨row14680 h.agree rest, row14834 h.agree rest⟩⟩, ⟨⟨row14844 h.agree rest, row14846 h.agree rest⟩, ⟨row14928 h.agree rest lit h.crit h.sep h.cut ha hb, Direct104022.row26648 h aux⟩⟩⟩⟩, ⟨⟨⟨Direct104022.row26652 h aux, Direct104022.row26656 h aux⟩, ⟨Direct104022.row26660 h aux, Direct104022.row26664 h aux⟩⟩, Direct104022.row26668 h aux⟩⟩⟩
#print axioms inputs

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104022 i j = true) : False := by
  have agree : Realizes G t 104022 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104022 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun _ => False
  let v := val t A B rest
  exact R104022.unsat v (inputs lit h ha hb rest)
#print axioms exclude
end Section6Pilot.Assemble104022
