import Section6Pilot.Attach35622
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble35622
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask35622 Attach35622
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 35622)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) : R35622.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 4 (by decide)⟩, ⟨no 8 (by decide), no 10 (by decide)⟩⟩, ⟨⟨no 14 (by decide), no 18 (by decide)⟩, ⟨no 20 (by decide), no 25 (by decide)⟩⟩⟩, ⟨⟨⟨no 30 (by decide), no 37 (by decide)⟩, ⟨no 49 (by decide), no 57 (by decide)⟩⟩, ⟨⟨no 64 (by decide), no 82 (by decide)⟩, ⟨no 84 (by decide), no 91 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 93 (by decide), no 101 (by decide)⟩, ⟨no 108 (by decide), no 116 (by decide)⟩⟩, ⟨⟨no 118 (by decide), row688 h.agree rest⟩, ⟨row700 h.agree rest, row702 h.agree rest⟩⟩⟩, ⟨⟨⟨row704 h.agree rest, row706 h.agree rest⟩, ⟨row802 h.agree rest, row816 h.agree rest⟩⟩, ⟨⟨row818 h.agree rest, row822 h.agree rest⟩, ⟨row944 h.agree rest, row946 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row978 h.agree rest, row988 h.agree rest⟩, ⟨row1152 h.agree rest, row1170 h.agree rest⟩⟩, ⟨⟨row1172 h.agree rest, row1176 h.agree rest⟩, ⟨row1328 h.agree rest, row1330 h.agree rest⟩⟩⟩, ⟨⟨⟨row1332 h.agree rest, row1334 h.agree rest⟩, ⟨row1454 h.agree rest, row1470 h.agree rest⟩⟩, ⟨⟨row1474 h.agree rest, row1476 h.agree rest⟩, ⟨row1638 h.agree rest, row1640 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1646 h.agree rest, row1656 h.agree rest⟩, ⟨row1788 h.agree rest, row1802 h.agree rest⟩⟩, ⟨⟨row1808 h.agree rest, row1810 h.agree rest⟩, ⟨row1930 h.agree rest lit h.crit h.sep h.cut ha hb, row1932 h.agree rest⟩⟩⟩, ⟨⟨⟨row1933 h.agree rest, row1935 h.agree rest⟩, ⟨row1937 h.agree rest, row1939 h.agree rest⟩⟩, ⟨⟨row2047 h.agree rest, row2051 h.agree rest⟩, ⟨row2053 h.agree rest, row2055 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2068 h.agree rest, row2189 h.agree rest⟩, ⟨row2191 h.agree rest, row2192 h.agree rest⟩⟩, ⟨⟨row2193 h.agree rest, row2195 h.agree rest⟩, ⟨row2197 h.agree rest, row2201 h.agree rest⟩⟩⟩, ⟨⟨⟨row2203 h.agree rest, row2397 h.agree rest⟩, ⟨row2401 h.agree rest, row2403 h.agree rest⟩⟩, ⟨⟨row2405 h.agree rest, row2420 h.agree rest⟩, ⟨row2561 h.agree rest, row2563 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2565 h.agree rest, row2567 h.agree rest⟩, ⟨row2574 h.agree rest, row2699 h.agree rest⟩⟩, ⟨⟨row2703 h.agree rest, row2705 h.agree rest⟩, ⟨row2707 h.agree rest, row2720 h.agree rest⟩⟩⟩, ⟨⟨⟨row2863 h.agree rest, row2865 h.agree rest⟩, ⟨row2867 h.agree rest, row2869 h.agree rest⟩⟩, ⟨⟨row2871 h.agree rest, row2873 h.agree rest⟩, ⟨row2884 h.agree rest, row3033 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨row3037 h.agree rest, row3039 h.agree rest⟩, ⟨row3041 h.agree rest, row3054 h.agree rest⟩⟩, ⟨row3174 h.agree rest lit h.crit h.sep h.cut ha hb, row3175 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩
#print axioms inputs

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 35622 i j = true) : False := by
  have agree : Realizes G t 35622 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 35622 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun _ => False
  let v := val t A B rest
  exact R35622.unsat v (inputs lit h ha hb rest)
#print axioms exclude
end Section6Pilot.Assemble35622
