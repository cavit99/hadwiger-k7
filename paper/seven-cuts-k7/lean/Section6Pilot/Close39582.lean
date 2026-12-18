import Section6Pilot.Attach39582
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch01
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39582
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39582 Attach39582
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 39582)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) : R39582.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨no 40 (by decide), no 65 (by decide)⟩, ⟨no 66 (by decide), row455 h.agree rest⟩⟩, ⟨⟨row456 h.agree rest, row539 h.agree rest⟩, ⟨row540 h.agree rest, row637 h.agree rest⟩⟩⟩, ⟨⟨⟨row638 h.agree rest, row747 h.agree rest⟩, ⟨row748 h.agree rest, row839 h.agree rest⟩⟩, ⟨⟨row840 h.agree rest, row949 h.agree rest⟩, ⟨row950 h.agree rest, row1053 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1054 h.agree rest, row1223 h.agree rest⟩, ⟨row1224 h.agree rest, row1307 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1308 h.agree rest lit h.crit h.sep h.cut ha hb, row7925 h.agree rest⟩, ⟨row7926 h.agree rest, row8009 h.agree rest⟩⟩⟩, ⟨⟨⟨row8010 h.agree rest, row8075 h.agree rest⟩, ⟨row8077 h.agree rest, row8078 h.agree rest⟩⟩, ⟨⟨row8219 h.agree rest, row8221 h.agree rest⟩, ⟨row8222 h.agree rest, row8311 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8319 h.agree rest, row8320 h.agree rest⟩, ⟨row8421 h.agree rest, row8431 h.agree rest⟩⟩, ⟨⟨row8432 h.agree rest, row8559 h.agree rest⟩, ⟨row8560 h.agree rest, row8697 h.agree rest⟩⟩⟩, ⟨⟨⟨row8698 h.agree rest, row8765 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row8766 h.agree rest lit h.crit h.sep h.cut ha hb, row15136 h.agree rest⟩⟩, ⟨⟨row15226 h.agree rest, row15296 h.agree rest⟩, ⟨row15430 h.agree rest, row15538 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row15658 h.agree rest, row15758 h.agree rest⟩, ⟨row15882 h.agree rest, row15962 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨Direct39582.row22025 h aux, Direct39582.row22029 h aux⟩, ⟨Direct39582.row22033 h aux, Direct39582.row22037 h aux⟩⟩⟩, ⟨Direct39582.row22041 h aux, Direct39582.row22045 h aux⟩⟩⟩⟩
#print axioms inputs

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39582 i j = true) : False := by
  have agree : Realizes G t 39582 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39582 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun _ => False
  let v := val t A B rest
  exact R39582.unsat v (inputs lit h ha hb rest)
#print axioms exclude
end Section6Pilot.Assemble39582
