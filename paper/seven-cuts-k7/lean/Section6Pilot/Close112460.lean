import Section6Pilot.Attach112460
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch07
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112460
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112460 Attach112460
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112460 i j = true) : False := by
  have agree : Realizes G t 112460 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112460 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 603 then witness t A {1,4,5} {2,3,6} 2 else
    if k = 604 then witness t B {1,4,5} {2,3,6} 2 else
    if k = 605 then witness t A {2,3,6} {1,4,5} 1 else
    if k = 606 then witness t B {2,3,6} {1,4,5} 1 else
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
  have aux603 : v 603 ↔ witness t A {1,4,5} {2,3,6} 2 := by
    unfold v Attach112460.val Selector.valuation
    rw [Membership.selector 603 (by decide)]
    rfl
  have aux604 : v 604 ↔ witness t B {1,4,5} {2,3,6} 2 := by
    unfold v Attach112460.val Selector.valuation
    rw [Membership.selector 604 (by decide)]
    rfl
  have aux605 : v 605 ↔ witness t A {2,3,6} {1,4,5} 1 := by
    unfold v Attach112460.val Selector.valuation
    rw [Membership.selector 605 (by decide)]
    rfl
  have aux606 : v 606 ↔ witness t B {2,3,6} {1,4,5} 1 := by
    unfold v Attach112460.val Selector.valuation
    rw [Membership.selector 606 (by decide)]
    rfl
  have c19341 : v 603 → ¬ v 60 → False := by
    intro p deny
    exact deny ((l 59 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr (aux603.mp p).1)
  have c19344 : v 603 → ¬ v 49 → False := by
    intro p deny
    exact deny ((l 48 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux603.mp p).2 4 (by decide)))
  have c19349 : v 44 → ¬ v 603 → ¬ v 60 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 43 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((l 59 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112460 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux603.mpr hand)
  have c19350 : v 44 → ¬ v 603 → ¬ v 59 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 43 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((l 58 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {1,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112460 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux603.mpr hand)
  have c19352 : v 604 → ¬ v 137 → False := by
    intro p deny
    exact deny ((r 59 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr (aux604.mp p).1)
  have c19353 : v 604 → ¬ v 129 → False := by
    intro p deny
    exact deny ((r 51 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux604.mp p).2 1 (by decide)))
  have c19355 : v 604 → ¬ v 126 → False := by
    intro p deny
    exact deny ((r 48 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux604.mp p).2 4 (by decide)))
  have c19360 : v 121 → ¬ v 604 → ¬ v 137 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 43 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 59 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112460 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux604.mpr hand)
  have c19363 : v 605 → ¬ v 52 → False := by
    intro p deny
    exact deny ((l 51 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux605.mp p).1)
  have c19371 : v 44 → ¬ v 605 → ¬ v 52 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 43 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((l 51 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112460 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux605.mpr hand)
  have c19374 : v 606 → ¬ v 129 → False := by
    intro p deny
    exact deny ((r 51 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux606.mp p).1)
  have c19375 : v 606 → ¬ v 137 → False := by
    intro p deny
    exact deny ((r 59 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux606.mp p).2 2 (by decide)))
  have c19377 : v 606 → ¬ v 136 → False := by
    intro p deny
    exact deny ((r 58 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux606.mp p).2 3 (by decide)))
  have c19382 : v 121 → ¬ v 606 → ¬ v 129 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 43 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((r 51 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112460 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux606.mpr hand)
  have c19383 : v 121 → ¬ v 606 → ¬ v 126 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 43 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
      exact deny ((r 48 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112460 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux606.mpr hand)
  exact R112460.unsat v (show R112460.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 45 (by decide), no 48 (by decide)⟩, ⟨no 51 (by decide), no 52 (by decide)⟩⟩, ⟨⟨no 58 (by decide), no 59 (by decide)⟩, ⟨row399 h.agree rest, row400 h.agree rest⟩⟩⟩, ⟨⟨⟨row473 h.agree rest, row474 h.agree rest⟩, ⟨row573 h.agree rest, row574 h.agree rest⟩⟩, ⟨⟨row633 h.agree rest, row634 h.agree rest⟩, ⟨row693 h.agree rest, row694 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row777 h.agree rest, row778 h.agree rest⟩, ⟨row883 h.agree rest, row884 h.agree rest⟩⟩, ⟨⟨row981 h.agree rest, row982 h.agree rest⟩, ⟨row1029 h.agree rest lit h.crit h.sep h.cut ha hb, row1030 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1031 h.agree rest, row1032 h.agree rest⟩, ⟨row1113 h.agree rest, row1114 h.agree rest⟩⟩, ⟨⟨row1197 h.agree rest, row1203 h.agree rest⟩, ⟨row1204 h.agree rest, row1295 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1296 h.agree rest, row1299 h.agree rest⟩, ⟨row1300 h.agree rest, row1367 h.agree rest⟩⟩, ⟨⟨row1368 h.agree rest, row1375 h.agree rest⟩, ⟨row1376 h.agree rest, row1463 h.agree rest⟩⟩⟩, ⟨⟨⟨row1469 h.agree rest, row1470 h.agree rest⟩, ⟨row1599 h.agree rest, row1600 h.agree rest⟩⟩, ⟨⟨row1661 h.agree rest, row1662 h.agree rest⟩, ⟨row1717 h.agree rest lit h.crit h.sep h.cut ha hb, row1718 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row2365 h.agree rest, row2366 h.agree rest⟩, ⟨row2447 h.agree rest, row2448 h.agree rest⟩⟩, ⟨⟨row2531 h.agree rest, row2536 h.agree rest⟩, ⟨row2565 h.agree rest, row2629 h.agree rest⟩⟩⟩, ⟨⟨⟨row2630 h.agree rest, row2633 h.agree rest⟩, ⟨row2634 h.agree rest, row2701 h.agree rest⟩⟩, ⟨⟨row2702 h.agree rest, row2709 h.agree rest⟩, ⟨row2710 h.agree rest, row2797 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2802 h.agree rest, row2827 h.agree rest⟩, ⟨row2933 h.agree rest, row2934 h.agree rest⟩⟩, ⟨⟨row2995 h.agree rest, row2996 h.agree rest⟩, ⟨row3051 h.agree rest lit h.crit h.sep h.cut ha hb, row3052 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row3700 h.agree rest, row3703 h.agree rest⟩, ⟨row3704 h.agree rest, row3787 h.agree rest⟩⟩, ⟨⟨row3788 h.agree rest, row3791 h.agree rest⟩, ⟨row3792 h.agree rest, row3851 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3852 h.agree rest, row3931 h.agree rest⟩, ⟨row3932 h.agree rest, row4023 h.agree rest⟩⟩, ⟨⟨row4024 h.agree rest, row4103 h.agree rest⟩, ⟨row4104 h.agree rest, row4209 h.agree rest⟩⟩⟩, ⟨⟨⟨row4210 h.agree rest, row4217 h.agree rest⟩, ⟨row4218 h.agree rest, row4302 h.agree rest⟩⟩, ⟨⟨row4305 h.agree rest, row4306 h.agree rest⟩, ⟨row4405 h.agree rest lit h.crit h.sep h.cut ha hb, row4406 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7175 h.agree rest, row7176 h.agree rest⟩, ⟨row7242 h.agree rest, row7269 h.agree rest⟩⟩, ⟨⟨row7333 h.agree rest, row7334 h.agree rest⟩, ⟨row7411 h.agree rest, row7412 h.agree rest⟩⟩⟩, ⟨⟨⟨row7479 h.agree rest, row7480 h.agree rest⟩, ⟨row7577 h.agree rest, row7578 h.agree rest⟩⟩, ⟨⟨row7664 h.agree rest, row7701 h.agree rest⟩, ⟨row7755 h.agree rest, row7756 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row7809 h.agree rest lit h.crit h.sep h.cut ha hb, row7810 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨Direct112460.row19317 h aux, Direct112460.row19319 h aux⟩⟩, ⟨⟨Direct112460.row19321 h aux, Direct112460.row19325 h aux⟩, ⟨Direct112460.row19337 h aux, Direct112460.row19339 h aux⟩⟩⟩, ⟨⟨⟨c19341, c19344⟩, ⟨c19349, c19350⟩⟩, ⟨⟨c19352, c19353⟩, ⟨c19355, c19360⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨c19363, c19371⟩, ⟨c19374, c19375⟩⟩, ⟨⟨c19377, c19382⟩, c19383⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112460
