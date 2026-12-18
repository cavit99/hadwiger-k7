import Section6Pilot.Attach104172
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch05
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104172
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104172 Attach104172
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104172 i j = true) : False := by
  have agree : Realizes G t 104172 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104172 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 659 then witness t A {1,3,5} {2,4,6} 2 else
    if k = 660 then witness t B {1,3,5} {2,4,6} 2 else
    if k = 661 then witness t A {2,4,6} {1,3,5} 1 else
    if k = 662 then witness t B {2,4,6} {1,3,5} 1 else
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
  have aux659 : v 659 ↔ witness t A {1,3,5} {2,4,6} 2 := by
    unfold v Attach104172.val Selector.valuation
    rw [Membership.selector 659 (by decide)]
    rfl
  have aux660 : v 660 ↔ witness t B {1,3,5} {2,4,6} 2 := by
    unfold v Attach104172.val Selector.valuation
    rw [Membership.selector 660 (by decide)]
    rfl
  have aux661 : v 661 ↔ witness t A {2,4,6} {1,3,5} 1 := by
    unfold v Attach104172.val Selector.valuation
    rw [Membership.selector 661 (by decide)]
    rfl
  have aux662 : v 662 ↔ witness t B {2,4,6} {1,3,5} 1 := by
    unfold v Attach104172.val Selector.valuation
    rw [Membership.selector 662 (by decide)]
    rfl
  have c22379 : v 659 → ¬ v 47 → False := by
    intro p deny
    exact deny ((l 46 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr (aux659.mp p).1)
  have c22387 : v 41 → ¬ v 659 → ¬ v 47 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 40 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
      exact deny ((l 46 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104172 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux659.mpr hand)
  have c22390 : v 660 → ¬ v 128 → False := by
    intro p deny
    exact deny ((r 46 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr (aux660.mp p).1)
  have c22391 : v 660 → ¬ v 140 → False := by
    intro p deny
    exact deny ((r 58 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr ((aux660.mp p).2 1 (by decide)))
  have c22393 : v 660 → ¬ v 137 → False := by
    intro p deny
    exact deny ((r 55 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr ((aux660.mp p).2 3 (by decide)))
  have c22398 : v 122 → ¬ v 660 → ¬ v 128 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 40 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
      exact deny ((r 46 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104172 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux660.mpr hand)
  have c22400 : v 122 → ¬ v 660 → ¬ v 123 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 40 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
      exact deny ((r 41 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104172 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux660.mpr hand)
  have c22401 : v 661 → ¬ v 59 → False := by
    intro p deny
    exact deny ((l 58 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux661.mp p).1)
  have c22402 : v 661 → ¬ v 47 → False := by
    intro p deny
    exact deny ((l 46 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux661.mp p).2 2 (by decide)))
  have c22404 : v 661 → ¬ v 46 → False := by
    intro p deny
    exact deny ((l 45 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux661.mp p).2 4 (by decide)))
  have c22409 : v 41 → ¬ v 661 → ¬ v 59 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 40 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
      exact deny ((l 58 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104172 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux661.mpr hand)
  have c22410 : v 41 → ¬ v 661 → ¬ v 56 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 40 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
      exact deny ((l 55 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104172 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux661.mpr hand)
  have c22411 : v 41 → ¬ v 661 → ¬ v 43 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 40 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
      exact deny ((l 42 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104172 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux661.mpr hand)
  have c22412 : v 662 → ¬ v 140 → False := by
    intro p deny
    exact deny ((r 58 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux662.mp p).1)
  have c22413 : v 662 → ¬ v 128 → False := by
    intro p deny
    exact deny ((r 46 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux662.mp p).2 2 (by decide)))
  have c22415 : v 662 → ¬ v 127 → False := by
    intro p deny
    exact deny ((r 45 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux662.mp p).2 4 (by decide)))
  have c22420 : v 122 → ¬ v 662 → ¬ v 140 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 40 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
      exact deny ((r 58 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104172 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux662.mpr hand)
  have c22421 : v 122 → ¬ v 662 → ¬ v 137 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 40 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
      exact deny ((r 55 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104172 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux662.mpr hand)
  have c22422 : v 122 → ¬ v 662 → ¬ v 124 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 40 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
      exact deny ((r 42 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104172 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux662.mpr hand)
  exact R104172.unsat v (show R104172.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 40 (by decide), no 41 (by decide)⟩, ⟨no 42 (by decide), no 45 (by decide)⟩⟩, ⟨⟨no 46 (by decide), no 49 (by decide)⟩, ⟨no 55 (by decide), no 58 (by decide)⟩⟩⟩, ⟨⟨⟨no 59 (by decide), row399 h.agree rest⟩, ⟨row400 h.agree rest, row411 h.agree rest⟩⟩, ⟨⟨row412 h.agree rest, row481 h.agree rest⟩, ⟨row482 h.agree rest, row558 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row565 h.agree rest, row566 h.agree rest⟩, ⟨row575 h.agree rest, row577 h.agree rest⟩⟩, ⟨⟨row665 h.agree rest, row666 h.agree rest⟩, ⟨row667 h.agree rest, row668 h.agree rest⟩⟩⟩, ⟨⟨⟨row737 h.agree rest, row738 h.agree rest⟩, ⟨row753 h.agree rest, row754 h.agree rest⟩⟩, ⟨⟨row852 h.agree rest, row859 h.agree rest⟩, ⟨row860 h.agree rest, row873 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row877 h.agree rest, row981 h.agree rest⟩, ⟨row982 h.agree rest, row1067 h.agree rest⟩⟩, ⟨⟨row1068 h.agree rest, row1069 h.agree rest⟩, ⟨row1070 h.agree rest, row1123 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1124 h.agree rest lit h.crit h.sep h.cut ha hb, row1130 h.agree rest⟩, ⟨row1141 h.agree rest, row1142 h.agree rest⟩⟩, ⟨⟨row1211 h.agree rest, row1212 h.agree rest⟩, ⟨row1218 h.agree rest, row1233 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1321 h.agree rest, row1322 h.agree rest⟩, ⟨row1395 h.agree rest, row1397 h.agree rest⟩⟩, ⟨⟨row1398 h.agree rest, row1467 h.agree rest⟩, ⟨row1483 h.agree rest, row1484 h.agree rest⟩⟩⟩, ⟨⟨⟨row1589 h.agree rest, row1590 h.agree rest⟩, ⟨row1677 h.agree rest, row1678 h.agree rest⟩⟩, ⟨⟨row1684 h.agree rest, row1701 h.agree rest⟩, ⟨row1798 h.agree rest, row1799 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1800 h.agree rest, row1853 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row1854 h.agree rest lit h.crit h.sep h.cut ha hb, row2565 h.agree rest⟩⟩, ⟨⟨row2647 h.agree rest, row2729 h.agree rest⟩, ⟨row2821 h.agree rest, row2893 h.agree rest⟩⟩⟩, ⟨⟨⟨row3009 h.agree rest, row3133 h.agree rest⟩, ⟨row3221 h.agree rest, row3277 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3279 h.agree rest, row3280 h.agree rest⟩, ⟨row3365 h.agree rest, row3366 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3415 h.agree rest, row3416 h.agree rest⟩, ⟨row3503 h.agree rest, row3504 h.agree rest⟩⟩, ⟨⟨row3599 h.agree rest, row3600 h.agree rest⟩, ⟨row3709 h.agree rest, row3710 h.agree rest⟩⟩⟩, ⟨⟨⟨row3815 h.agree rest, row3816 h.agree rest⟩, ⟨row3895 h.agree rest, row3896 h.agree rest⟩⟩, ⟨⟨row3995 h.agree rest lit h.crit h.sep h.cut ha hb, row3996 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row4062 h.agree rest, row4084 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4502 h.agree rest, row4536 h.agree rest⟩, ⟨row9006 h.agree rest, row9086 h.agree rest⟩⟩, ⟨⟨row9088 h.agree rest, row9178 h.agree rest⟩, ⟨row9180 h.agree rest, row9262 h.agree rest⟩⟩⟩, ⟨⟨⟨row9264 h.agree rest, row9334 h.agree rest⟩, ⟨row9336 h.agree rest, row9458 h.agree rest⟩⟩, ⟨⟨row9460 h.agree rest, row9550 h.agree rest⟩, ⟨row9552 h.agree rest, row9662 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row9718 h.agree rest lit h.crit h.sep h.cut ha hb, row9720 h.agree rest⟩, ⟨row9721 h.agree rest, row9802 h.agree rest⟩⟩, ⟨⟨row9803 h.agree rest, row9871 h.agree rest⟩, ⟨row9872 h.agree rest, row9989 h.agree rest⟩⟩⟩, ⟨⟨⟨row9990 h.agree rest, row10085 h.agree rest⟩, ⟨row10086 h.agree rest, row10173 h.agree rest⟩⟩, ⟨⟨row10174 h.agree rest, row10254 h.agree rest⟩, ⟨row10255 h.agree rest, row10380 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10381 h.agree rest, row10463 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row10464 h.agree rest lit h.crit h.sep h.cut ha hb, row10465 h.agree rest⟩⟩, ⟨⟨row10539 h.agree rest, row10623 h.agree rest⟩, ⟨row10723 h.agree rest, row10809 h.agree rest⟩⟩⟩, ⟨⟨⟨row10881 h.agree rest, row10991 h.agree rest⟩, ⟨row11123 h.agree rest, row11201 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16137 h.agree rest, row16138 h.agree rest⟩, ⟨row16201 h.agree rest, row16202 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row16269 h.agree rest, row16270 h.agree rest⟩, ⟨row16365 h.agree rest, row16366 h.agree rest⟩⟩, ⟨⟨row16443 h.agree rest, row16444 h.agree rest⟩, ⟨row16535 h.agree rest, row16536 h.agree rest⟩⟩⟩, ⟨⟨⟨row16637 h.agree rest, row16638 h.agree rest⟩, ⟨row16757 h.agree rest, row16758 h.agree rest⟩⟩, ⟨⟨row16823 h.agree rest lit h.crit h.sep h.cut ha hb, row16824 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨Direct104172.row22355 h aux, Direct104172.row22357 h aux⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Direct104172.row22359 h aux, Direct104172.row22363 h aux⟩, ⟨Direct104172.row22367 h aux, Direct104172.row22369 h aux⟩⟩, ⟨⟨Direct104172.row22371 h aux, Direct104172.row22375 h aux⟩, ⟨c22379, c22387⟩⟩⟩, ⟨⟨⟨c22390, c22391⟩, ⟨c22393, c22398⟩⟩, ⟨⟨c22400, c22401⟩, ⟨c22402, c22404⟩⟩⟩⟩, ⟨⟨⟨⟨c22409, c22410⟩, ⟨c22411, c22412⟩⟩, ⟨⟨c22413, c22415⟩, ⟨c22420, c22421⟩⟩⟩, c22422⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104172
