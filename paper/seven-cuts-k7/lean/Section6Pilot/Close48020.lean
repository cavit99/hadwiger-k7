import Section6Pilot.Attach48020
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble48020
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask48020 Attach48020
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 48020 i j = true) : False := by
  have agree : Realizes G t 48020 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 48020 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 539 then witness t A {0,2,3} {4,5,6} 6 else
    if k = 540 then witness t B {0,2,3} {4,5,6} 6 else
    if k = 541 then witness t A {4,5,6} {0,2,3} 0 else
    if k = 542 then witness t B {4,5,6} {0,2,3} 0 else
    if k = 543 then witness t A {0,4,5} {2,3,6} 6 else
    if k = 544 then witness t B {0,4,5} {2,3,6} 6 else
    if k = 545 then witness t A {2,3,6} {0,4,5} 0 else
    if k = 546 then witness t B {2,3,6} {0,4,5} 0 else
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
  have aux539 : v 539 ↔ witness t A {0,2,3} {4,5,6} 6 := by
    unfold v Attach48020.val Selector.valuation
    rw [Membership.selector 539 (by decide)]
    rfl
  have aux540 : v 540 ↔ witness t B {0,2,3} {4,5,6} 6 := by
    unfold v Attach48020.val Selector.valuation
    rw [Membership.selector 540 (by decide)]
    rfl
  have aux541 : v 541 ↔ witness t A {4,5,6} {0,2,3} 0 := by
    unfold v Attach48020.val Selector.valuation
    rw [Membership.selector 541 (by decide)]
    rfl
  have aux542 : v 542 ↔ witness t B {4,5,6} {0,2,3} 0 := by
    unfold v Attach48020.val Selector.valuation
    rw [Membership.selector 542 (by decide)]
    rfl
  have aux543 : v 543 ↔ witness t A {0,4,5} {2,3,6} 6 := by
    unfold v Attach48020.val Selector.valuation
    rw [Membership.selector 543 (by decide)]
    rfl
  have aux544 : v 544 ↔ witness t B {0,4,5} {2,3,6} 6 := by
    unfold v Attach48020.val Selector.valuation
    rw [Membership.selector 544 (by decide)]
    rfl
  have aux545 : v 545 ↔ witness t A {2,3,6} {0,4,5} 0 := by
    unfold v Attach48020.val Selector.valuation
    rw [Membership.selector 545 (by decide)]
    rfl
  have aux546 : v 546 ↔ witness t B {2,3,6} {0,4,5} 0 := by
    unfold v Attach48020.val Selector.valuation
    rw [Membership.selector 546 (by decide)]
    rfl
  have c15609 : v 539 → ¬ v 19 → False := by
    intro p deny
    exact deny ((l 18 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux539.mp p).1)
  have c15612 : v 539 → ¬ v 35 → False := by
    intro p deny
    exact deny ((l 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux539.mp p).2 2 (by decide)))
  have c15614 : v 539 → ¬ v 26 → False := by
    intro p deny
    exact deny ((l 25 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux539.mp p).2 3 (by decide)))
  have c15617 : v 18 → ¬ v 539 → ¬ v 22 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 17 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((l 21 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {0,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux539.mpr hand)
  have c15618 : v 18 → ¬ v 539 → ¬ v 21 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 17 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((l 20 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {0,2,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux539.mpr hand)
  have c15619 : v 18 → ¬ v 539 → ¬ v 19 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 17 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 18 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux539.mpr hand)
  have c15620 : v 540 → ¬ v 104 → False := by
    intro p deny
    exact deny ((r 18 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux540.mp p).1)
  have c15621 : v 540 → ¬ v 140 → False := by
    intro p deny
    exact deny ((r 54 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux540.mp p).2 0 (by decide)))
  have c15623 : v 540 → ¬ v 120 → False := by
    intro p deny
    exact deny ((r 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux540.mp p).2 2 (by decide)))
  have c15625 : v 540 → ¬ v 111 → False := by
    intro p deny
    exact deny ((r 25 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux540.mp p).2 3 (by decide)))
  have c15628 : v 103 → ¬ v 540 → ¬ v 107 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((r 21 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {0,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux540.mpr hand)
  have c15629 : v 103 → ¬ v 540 → ¬ v 106 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((r 20 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {0,2,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux540.mpr hand)
  have c15631 : v 541 → ¬ v 55 → False := by
    intro p deny
    exact deny ((l 54 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux541.mp p).1)
  have c15639 : v 18 → ¬ v 541 → ¬ v 55 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 17 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
      exact deny ((l 54 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux541.mpr hand)
  have c15642 : v 542 → ¬ v 140 → False := by
    intro p deny
    exact deny ((r 54 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux542.mp p).1)
  have c15643 : v 542 → ¬ v 107 → False := by
    intro p deny
    exact deny ((r 21 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr ((aux542.mp p).2 4 (by decide)))
  have c15645 : v 542 → ¬ v 106 → False := by
    intro p deny
    exact deny ((r 20 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {4,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr ((aux542.mp p).2 5 (by decide)))
  have c15650 : v 103 → ¬ v 542 → ¬ v 140 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
      exact deny ((r 54 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux542.mpr hand)
  have c15651 : v 103 → ¬ v 542 → ¬ v 120 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
      exact deny ((r 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux542.mpr hand)
  have c15652 : v 103 → ¬ v 542 → ¬ v 111 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
      exact deny ((r 25 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux542.mpr hand)
  have c15653 : v 543 → ¬ v 44 → False := by
    intro p deny
    exact deny ((l 43 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux543.mp p).1)
  have c15656 : v 543 → ¬ v 50 → False := by
    intro p deny
    exact deny ((l 49 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {0,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux543.mp p).2 4 (by decide)))
  have c15658 : v 543 → ¬ v 46 → False := by
    intro p deny
    exact deny ((l 45 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {0,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux543.mp p).2 5 (by decide)))
  have c15661 : v 43 → ¬ v 543 → ¬ v 64 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((l 63 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux543.mpr hand)
  have c15662 : v 43 → ¬ v 543 → ¬ v 63 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((l 62 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux543.mpr hand)
  have c15663 : v 43 → ¬ v 543 → ¬ v 44 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((l 43 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux543.mpr hand)
  have c15664 : v 544 → ¬ v 129 → False := by
    intro p deny
    exact deny ((r 43 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux544.mp p).1)
  have c15665 : v 544 → ¬ v 139 → False := by
    intro p deny
    exact deny ((r 53 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux544.mp p).2 0 (by decide)))
  have c15667 : v 544 → ¬ v 135 → False := by
    intro p deny
    exact deny ((r 49 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {0,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux544.mp p).2 4 (by decide)))
  have c15669 : v 544 → ¬ v 131 → False := by
    intro p deny
    exact deny ((r 45 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {0,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux544.mp p).2 5 (by decide)))
  have c15672 : v 128 → ¬ v 544 → ¬ v 149 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 63 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux544.mpr hand)
  have c15673 : v 128 → ¬ v 544 → ¬ v 148 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((r 62 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48020 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux544.mpr hand)
  have c15675 : v 545 → ¬ v 54 → False := by
    intro p deny
    exact deny ((l 53 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux545.mp p).1)
  have c15676 : v 545 → ¬ v 64 → False := by
    intro p deny
    exact deny ((l 63 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux545.mp p).2 2 (by decide)))
  have c15683 : v 43 → ¬ v 545 → ¬ v 54 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((l 53 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux545.mpr hand)
  have c15684 : v 43 → ¬ v 545 → ¬ v 50 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
      exact deny ((l 49 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {2,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux545.mpr hand)
  have c15685 : v 43 → ¬ v 545 → ¬ v 46 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((l 45 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {2,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux545.mpr hand)
  have c15686 : v 546 → ¬ v 139 → False := by
    intro p deny
    exact deny ((r 53 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux546.mp p).1)
  have c15687 : v 546 → ¬ v 149 → False := by
    intro p deny
    exact deny ((r 63 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux546.mp p).2 2 (by decide)))
  have c15689 : v 546 → ¬ v 148 → False := by
    intro p deny
    exact deny ((r 62 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux546.mp p).2 3 (by decide)))
  have c15694 : v 128 → ¬ v 546 → ¬ v 139 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((r 53 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux546.mpr hand)
  have c15695 : v 128 → ¬ v 546 → ¬ v 135 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
      exact deny ((r 49 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {2,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux546.mpr hand)
  have c15696 : v 128 → ¬ v 546 → ¬ v 131 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 42 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((r 45 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {2,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48020 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux546.mpr hand)
  exact R48020.unsat v (show R48020.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 17 (by decide), no 18 (by decide)⟩, ⟨no 20 (by decide), no 21 (by decide)⟩⟩, ⟨⟨no 25 (by decide), no 30 (by decide)⟩, ⟨no 34 (by decide), no 38 (by decide)⟩⟩⟩, ⟨⟨⟨no 42 (by decide), no 43 (by decide)⟩, ⟨no 45 (by decide), no 49 (by decide)⟩⟩, ⟨⟨no 53 (by decide), no 54 (by decide)⟩, ⟨no 62 (by decide), no 63 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 66 (by decide), no 67 (by decide)⟩, ⟨row401 h.agree rest, row402 h.agree rest⟩⟩, ⟨⟨row407 h.agree rest, row408 h.agree rest⟩, ⟨row412 h.agree rest, row413 h.agree rest⟩⟩⟩, ⟨⟨⟨row414 h.agree rest, row444 h.agree rest⟩, ⟨row485 h.agree rest, row486 h.agree rest⟩⟩, ⟨⟨row491 h.agree rest, row492 h.agree rest⟩, ⟨row496 h.agree rest, row497 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row498 h.agree rest, row530 h.agree rest⟩, ⟨row591 h.agree rest, row592 h.agree rest⟩⟩, ⟨⟨row595 h.agree rest, row599 h.agree rest⟩, ⟨row600 h.agree rest, row601 h.agree rest⟩⟩⟩, ⟨⟨⟨row602 h.agree rest, row671 h.agree rest⟩, ⟨row672 h.agree rest, row675 h.agree rest⟩⟩, ⟨⟨row681 h.agree rest, row682 h.agree rest⟩, ⟨row685 h.agree rest, row686 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row751 h.agree rest, row752 h.agree rest⟩, ⟨row757 h.agree rest, row758 h.agree rest⟩⟩, ⟨⟨row759 h.agree rest, row760 h.agree rest⟩, ⟨row762 h.agree rest, row831 h.agree rest⟩⟩⟩, ⟨⟨⟨row832 h.agree rest, row837 h.agree rest⟩, ⟨row838 h.agree rest, row841 h.agree rest⟩⟩, ⟨⟨row842 h.agree rest, row846 h.agree rest⟩, ⟨row905 h.agree rest, row906 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row908 h.agree rest, row911 h.agree rest⟩, ⟨row912 h.agree rest, row913 h.agree rest⟩⟩, ⟨⟨row914 h.agree rest, row950 h.agree rest⟩, ⟨row1015 h.agree rest, row1016 h.agree rest⟩⟩⟩, ⟨⟨⟨row1018 h.agree rest, row1021 h.agree rest⟩, ⟨row1022 h.agree rest, row1023 h.agree rest⟩⟩, ⟨⟨row1024 h.agree rest, row1058 h.agree rest⟩, ⟨row1095 h.agree rest lit h.crit h.sep h.cut ha hb, row1096 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row2453 h.agree rest, row2454 h.agree rest⟩, ⟨row2456 h.agree rest, row2457 h.agree rest⟩⟩, ⟨⟨row2458 h.agree rest, row2459 h.agree rest⟩, ⟨row2460 h.agree rest, row2461 h.agree rest⟩⟩⟩, ⟨⟨⟨row2462 h.agree rest, row2496 h.agree rest⟩, ⟨row2537 h.agree rest, row2538 h.agree rest⟩⟩, ⟨⟨row2540 h.agree rest, row2541 h.agree rest⟩, ⟨row2542 h.agree rest, row2543 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2544 h.agree rest, row2545 h.agree rest⟩, ⟨row2546 h.agree rest, row2582 h.agree rest⟩⟩, ⟨⟨row2643 h.agree rest, row2644 h.agree rest⟩, ⟨row2652 h.agree rest, row2653 h.agree rest⟩⟩⟩, ⟨⟨⟨row2654 h.agree rest, row2725 h.agree rest⟩, ⟨row2726 h.agree rest, row2738 h.agree rest⟩⟩, ⟨⟨row2739 h.agree rest, row2740 h.agree rest⟩, ⟨row2803 h.agree rest, row2804 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2807 h.agree rest, row2808 h.agree rest⟩, ⟨row2813 h.agree rest, row2814 h.agree rest⟩⟩, ⟨⟨row2815 h.agree rest, row2816 h.agree rest⟩, ⟨row2885 h.agree rest, row2886 h.agree rest⟩⟩⟩, ⟨⟨⟨row2891 h.agree rest, row2892 h.agree rest⟩, ⟨row2899 h.agree rest, row2900 h.agree rest⟩⟩, ⟨⟨row2901 h.agree rest, row2902 h.agree rest⟩, ⟨row2903 h.agree rest, row2957 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2958 h.agree rest, row2959 h.agree rest⟩, ⟨row2962 h.agree rest, row2963 h.agree rest⟩⟩, ⟨⟨row2964 h.agree rest, row3002 h.agree rest⟩, ⟨row3067 h.agree rest, row3068 h.agree rest⟩⟩⟩, ⟨⟨⟨row3069 h.agree rest, row3072 h.agree rest⟩, ⟨row3073 h.agree rest, row3074 h.agree rest⟩⟩, ⟨⟨row3110 h.agree rest, row3147 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row3148 h.agree rest lit h.crit h.sep h.cut ha hb, row7218 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row7304 h.agree rest, row7390 h.agree rest⟩, ⟨row7476 h.agree rest, row7586 h.agree rest⟩⟩, ⟨⟨row7670 h.agree rest, row7744 h.agree rest⟩, ⟨row7812 h.agree rest, row7904 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨Direct48020.row15593 h aux, Direct48020.row15597 h aux⟩, ⟨c15609, c15612⟩⟩, ⟨⟨c15614, c15617⟩, ⟨c15618, c15619⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c15620, c15621⟩, ⟨c15623, c15625⟩⟩, ⟨⟨c15628, c15629⟩, ⟨c15631, c15639⟩⟩⟩, ⟨⟨⟨c15642, c15643⟩, ⟨c15645, c15650⟩⟩, ⟨⟨c15651, c15652⟩, ⟨c15653, c15656⟩⟩⟩⟩, ⟨⟨⟨⟨c15658, c15661⟩, ⟨c15662, c15663⟩⟩, ⟨⟨c15664, c15665⟩, ⟨c15667, c15669⟩⟩⟩, ⟨⟨⟨c15672, c15673⟩, ⟨c15675, c15676⟩⟩, ⟨⟨c15683, c15684⟩, ⟨c15685, c15686⟩⟩⟩⟩⟩⟩, ⟨⟨⟨c15687, c15689⟩, ⟨c15694, c15695⟩⟩, c15696⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble48020
