import Section6Pilot.Attach104030
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch04
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104030
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104030 Attach104030
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104030 i j = true) : False := by
  have agree : Realizes G t 104030 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104030 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 589 then witness t A {2,3,6} {1,4,5} 1 else
    if k = 590 then witness t B {2,3,6} {1,4,5} 1 else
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
  have aux589 : v 589 ↔ witness t A {2,3,6} {1,4,5} 1 := by
    unfold v Attach104030.val Selector.valuation
    rw [Membership.selector 589 (by decide)]
    rfl
  have aux590 : v 590 ↔ witness t B {2,3,6} {1,4,5} 1 := by
    unfold v Attach104030.val Selector.valuation
    rw [Membership.selector 590 (by decide)]
    rfl
  have c18801 : v 106 → ¬ v 107 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 27 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((r 28 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104030 0 j = true) j hj)
  have c18802 : v 589 → ¬ v 36 → False := by
    intro p deny
    exact deny ((l 35 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux589.mp p).1)
  have c18810 : v 28 → ¬ v 589 → ¬ v 36 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 27 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((l 35 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104030 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux589.mpr hand)
  have c18813 : v 590 → ¬ v 114 → False := by
    intro p deny
    exact deny ((r 35 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux590.mp p).1)
  have c18814 : v 590 → ¬ v 122 → False := by
    intro p deny
    exact deny ((r 43 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux590.mp p).2 2 (by decide)))
  have c18816 : v 590 → ¬ v 121 → False := by
    intro p deny
    exact deny ((r 42 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux590.mp p).2 3 (by decide)))
  have c18821 : v 106 → ¬ v 590 → ¬ v 114 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 27 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((r 35 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104030 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux590.mpr hand)
  have c18822 : v 106 → ¬ v 590 → ¬ v 111 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 27 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
      exact deny ((r 32 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104030 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux590.mpr hand)
  exact R104030.unsat v (show R104030.Inputs v from ⟨⟨⟨⟨⟨⟨⟨no 15 (by decide), no 27 (by decide)⟩, ⟨no 28 (by decide), no 32 (by decide)⟩⟩, ⟨⟨no 35 (by decide), no 36 (by decide)⟩, ⟨no 42 (by decide), no 43 (by decide)⟩⟩⟩, ⟨⟨⟨no 56 (by decide), row375 h.agree rest⟩, ⟨row380 h.agree rest, row381 h.agree rest⟩⟩, ⟨⟨row450 h.agree rest, row461 h.agree rest⟩, ⟨row475 h.agree rest, row477 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row551 h.agree rest, row556 h.agree rest⟩, ⟨row557 h.agree rest, row649 h.agree rest⟩⟩, ⟨⟨row658 h.agree rest, row659 h.agree rest⟩, ⟨row721 h.agree rest, row725 h.agree rest⟩⟩⟩, ⟨⟨⟨row734 h.agree rest, row735 h.agree rest⟩, ⟨row823 h.agree rest, row828 h.agree rest⟩⟩, ⟨⟨row829 h.agree rest, row892 h.agree rest⟩, ⟨row903 h.agree rest, row917 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row925 h.agree rest, row927 h.agree rest⟩, ⟨row1041 h.agree rest, row1044 h.agree rest⟩⟩, ⟨⟨row1045 h.agree rest, row1106 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row1107 h.agree rest lit h.crit h.sep h.cut ha hb, row3868 h.agree rest⟩⟩⟩, ⟨⟨⟨row3954 h.agree rest, row4018 h.agree rest⟩, ⟨row4126 h.agree rest, row4206 h.agree rest⟩⟩, ⟨⟨row4306 h.agree rest, row4382 h.agree rest⟩, ⟨row4482 h.agree rest, row4554 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row6490 h.agree rest, row6558 h.agree rest⟩, ⟨row6644 h.agree rest, row6756 h.agree rest⟩⟩, ⟨⟨row6838 h.agree rest, row6946 h.agree rest⟩, ⟨row7028 h.agree rest, row7174 h.agree rest⟩⟩⟩, ⟨⟨⟨row7234 h.agree rest lit h.crit h.sep h.cut ha hb, row9395 h.agree rest⟩, ⟨row9397 h.agree rest, row9475 h.agree rest⟩⟩, ⟨⟨row9477 h.agree rest, row9547 h.agree rest⟩, ⟨row9551 h.agree rest, row9651 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9671 h.agree rest, row9679 h.agree rest⟩, ⟨row9737 h.agree rest, row9755 h.agree rest⟩⟩, ⟨⟨row9857 h.agree rest, row9861 h.agree rest⟩, ⟨row9941 h.agree rest, row9945 h.agree rest⟩⟩⟩, ⟨⟨⟨row10065 h.agree rest, row10067 h.agree rest⟩, ⟨row10133 h.agree rest lit h.crit h.sep h.cut ha hb, row12783 h.agree rest⟩⟩, ⟨⟨row12863 h.agree rest, row12937 h.agree rest⟩, ⟨row13057 h.agree rest, row13147 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row13247 h.agree rest, row13333 h.agree rest⟩, ⟨row13453 h.agree rest, row13519 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨Direct104030.row18768 h aux, Direct104030.row18770 h aux⟩, ⟨Direct104030.row18772 h aux, Direct104030.row18776 h aux⟩⟩⟩, ⟨⟨⟨Direct104030.row18788 h aux, Direct104030.row18789 h aux⟩, ⟨Direct104030.row18792 h aux, Direct104030.row18793 h aux⟩⟩, ⟨⟨c18801, c18802⟩, ⟨c18810, c18813⟩⟩⟩⟩⟩, ⟨⟨c18814, c18816⟩, ⟨c18821, c18822⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104030
