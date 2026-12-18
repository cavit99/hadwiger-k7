import Section6Pilot.Attach35618
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch00
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble35618
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask35618 Attach35618
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 35618 i j = true) : False := by
  have agree : Realizes G t 35618 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 35618 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 1217 then witness t A {1,4,6} {0,3,5} 5 else
    if k = 1237 then witness t A {1,3,6} {0,4,5} 5 else
    if k = 1238 then witness t B {1,3,6} {0,4,5} 5 else
    False
  let v := val t A B rest
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  have l (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (i+1) ↔ both t A U W :=
    (Membership.left i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have r (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (ps.length+i+1) ↔ both t B U W :=
    (Membership.right i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have aux1217 : v 1217 ↔ witness t A {1,4,6} {0,3,5} 5 := by
    unfold v Attach35618.val Selector.valuation
    rw [Membership.selector 1217 (by decide)]
    rfl
  have aux1237 : v 1237 ↔ witness t A {1,3,6} {0,4,5} 5 := by
    unfold v Attach35618.val Selector.valuation
    rw [Membership.selector 1237 (by decide)]
    rfl
  have aux1238 : v 1238 ↔ witness t B {1,3,6} {0,4,5} 5 := by
    unfold v Attach35618.val Selector.valuation
    rw [Membership.selector 1238 (by decide)]
    rfl
  have c44113 : v 1217 → ¬ v 81 → False := by
    intro p deny
    exact deny ((l 80 (by decide) [0, 1, 2, 0, 1, 3, 1] rfl {1,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr (aux1217.mp p).1)
  have c44123 : v 75 → ¬ v 1217 → ¬ v 81 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,6} {0,3,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 74 (by decide) [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
      exact deny ((l 80 (by decide) [0, 1, 2, 0, 1, 3, 1] rfl {1,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35618 2 j ≠ true → j = 5 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux1217.mpr hand)
  have c44229 : v 1237 → ¬ v 108 → False := by
    intro p deny
    exact deny ((l 107 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr (aux1237.mp p).1)
  have c44239 : v 102 → ¬ v 1237 → ¬ v 108 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 101 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((l 107 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35618 2 j ≠ true → j = 5 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux1237.mpr hand)
  have c44240 : v 1238 → ¬ v 295 → False := by
    intro p deny
    exact deny ((r 107 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr (aux1238.mp p).1)
  have c44250 : v 289 → ¬ v 1238 → ¬ v 295 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 101 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((r 107 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35618 2 j ≠ true → j = 5 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux1238.mpr hand)
  exact R35618.unsat v (show R35618.Inputs v from ⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 4 (by decide)⟩, ⟨no 8 (by decide), no 10 (by decide)⟩⟩, ⟨⟨no 14 (by decide), no 18 (by decide)⟩, ⟨no 25 (by decide), no 30 (by decide)⟩⟩⟩, ⟨⟨⟨no 37 (by decide), no 47 (by decide)⟩, ⟨no 57 (by decide), no 74 (by decide)⟩⟩, ⟨⟨no 80 (by decide), no 84 (by decide)⟩, ⟨no 101 (by decide), no 107 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 111 (by decide), no 119 (by decide)⟩, ⟨no 121 (by decide), no 128 (by decide)⟩⟩, ⟨⟨no 145 (by decide), no 153 (by decide)⟩, ⟨no 155 (by decide), row857 h.agree rest⟩⟩⟩, ⟨⟨⟨row867 h.agree rest, row877 h.agree rest⟩, ⟨row997 h.agree rest, row1005 h.agree rest⟩⟩, ⟨⟨row1139 h.agree rest, row1141 h.agree rest⟩, ⟨row1383 h.agree rest, row1393 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1581 h.agree rest, row1593 h.agree rest⟩, ⟨row1749 h.agree rest, row1761 h.agree rest⟩⟩, ⟨⟨row1917 h.agree rest, row1937 h.agree rest⟩, ⟨row2099 h.agree rest, row2121 h.agree rest⟩⟩⟩, ⟨⟨⟨row2273 h.agree rest lit h.crit h.sep h.cut ha hb, row2275 h.agree rest⟩, ⟨row2407 h.agree rest, row2561 h.agree rest⟩⟩, ⟨⟨row2775 h.agree rest, row3011 h.agree rest⟩, ⟨row3187 h.agree rest, row3355 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3545 h.agree rest, row3691 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row7715 h.agree rest, row7725 h.agree rest⟩⟩, ⟨⟨row7737 h.agree rest, row7847 h.agree rest⟩, ⟨row7853 h.agree rest, row8075 h.agree rest⟩⟩⟩, ⟨⟨⟨row8079 h.agree rest, row8241 h.agree rest⟩, ⟨row8257 h.agree rest, row8423 h.agree rest⟩⟩, ⟨⟨row8437 h.agree rest, row8595 h.agree rest⟩, ⟨row8621 h.agree rest, row8807 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8821 h.agree rest, row8987 h.agree rest⟩, ⟨row9001 h.agree rest, row9131 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11813 h.agree rest, row11814 h.agree rest⟩, ⟨row11816 h.agree rest, row11818 h.agree rest⟩⟩⟩, ⟨⟨⟨row11946 h.agree rest, row11948 h.agree rest⟩, ⟨row11950 h.agree rest, row11951 h.agree rest⟩⟩, ⟨⟨row11952 h.agree rest, row11956 h.agree rest⟩, ⟨row11958 h.agree rest, row12158 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row12160 h.agree rest, row12162 h.agree rest⟩, ⟨row12171 h.agree rest, row12326 h.agree rest⟩⟩, ⟨⟨row12328 h.agree rest, row12330 h.agree rest⟩, ⟨row12332 h.agree rest, row12334 h.agree rest⟩⟩⟩, ⟨⟨⟨row12353 h.agree rest, row12506 h.agree rest⟩, ⟨row12508 h.agree rest, row12510 h.agree rest⟩⟩, ⟨⟨row12535 h.agree rest, row12536 h.agree rest⟩, ⟨row12656 h.agree rest, row12658 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12660 h.agree rest, row12662 h.agree rest⟩, ⟨row12668 h.agree rest, row12719 h.agree rest⟩⟩, ⟨⟨row12720 h.agree rest, row12886 h.agree rest⟩, ⟨row12888 h.agree rest, row12890 h.agree rest⟩⟩⟩, ⟨⟨⟨row12905 h.agree rest, row12920 h.agree rest⟩, ⟨row13054 h.agree rest, row13056 h.agree rest⟩⟩, ⟨⟨row13058 h.agree rest, row13060 h.agree rest⟩, ⟨row13062 h.agree rest, row13085 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row13100 h.agree rest, row13229 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row13230 h.agree rest lit h.crit h.sep h.cut ha hb, Direct35618.row42817 h aux⟩⟩, ⟨⟨Direct35618.row42819 h aux, Direct35618.row42945 h aux⟩, ⟨Direct35618.row42947 h aux, c44113⟩⟩⟩, ⟨⟨⟨c44123, c44229⟩, ⟨c44239, c44240⟩⟩, c44250⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble35618
