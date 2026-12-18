import Section6Pilot.Attach104012
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch04
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104012
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104012 Attach104012
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104012 i j = true) : False := by
  have agree : Realizes G t 104012 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104012 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 739 then witness t A {2,4,6} {1,3,5} 1 else
    if k = 740 then witness t B {2,4,6} {1,3,5} 1 else
    if k = 741 then witness t A {1,4,5} {2,3,6} 2 else
    if k = 742 then witness t B {1,4,5} {2,3,6} 2 else
    if k = 743 then witness t A {2,3,6} {1,4,5} 1 else
    if k = 744 then witness t B {2,3,6} {1,4,5} 1 else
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
  have aux739 : v 739 ↔ witness t A {2,4,6} {1,3,5} 1 := by
    unfold v Attach104012.val Selector.valuation
    rw [Membership.selector 739 (by decide)]
    rfl
  have aux740 : v 740 ↔ witness t B {2,4,6} {1,3,5} 1 := by
    unfold v Attach104012.val Selector.valuation
    rw [Membership.selector 740 (by decide)]
    rfl
  have aux741 : v 741 ↔ witness t A {1,4,5} {2,3,6} 2 := by
    unfold v Attach104012.val Selector.valuation
    rw [Membership.selector 741 (by decide)]
    rfl
  have aux742 : v 742 ↔ witness t B {1,4,5} {2,3,6} 2 := by
    unfold v Attach104012.val Selector.valuation
    rw [Membership.selector 742 (by decide)]
    rfl
  have aux743 : v 743 ↔ witness t A {2,3,6} {1,4,5} 1 := by
    unfold v Attach104012.val Selector.valuation
    rw [Membership.selector 743 (by decide)]
    rfl
  have aux744 : v 744 ↔ witness t B {2,3,6} {1,4,5} 1 := by
    unfold v Attach104012.val Selector.valuation
    rw [Membership.selector 744 (by decide)]
    rfl
  have c31690 : v 739 → ¬ v 98 → False := by
    intro p deny
    exact deny ((l 97 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux739.mp p).1)
  have c31691 : v 739 → ¬ v 61 → False := by
    intro p deny
    exact deny ((l 60 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux739.mp p).2 2 (by decide)))
  have c31693 : v 739 → ¬ v 60 → False := by
    intro p deny
    exact deny ((l 59 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux739.mp p).2 4 (by decide)))
  have c31695 : v 739 → ¬ v 56 → False := by
    intro p deny
    exact deny ((l 55 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux739.mp p).2 6 (by decide)))
  have c31698 : v 55 → ¬ v 739 → ¬ v 98 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 54 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
      exact deny ((l 97 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104012 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux739.mpr hand)
  have c31699 : v 55 → ¬ v 739 → ¬ v 95 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 54 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
      exact deny ((l 94 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104012 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux739.mpr hand)
  have c31700 : v 55 → ¬ v 739 → ¬ v 57 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 54 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
      exact deny ((l 56 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104012 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux739.mpr hand)
  have c31701 : v 740 → ¬ v 218 → False := by
    intro p deny
    exact deny ((r 97 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux740.mp p).1)
  have c31702 : v 740 → ¬ v 181 → False := by
    intro p deny
    exact deny ((r 60 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux740.mp p).2 2 (by decide)))
  have c31704 : v 740 → ¬ v 180 → False := by
    intro p deny
    exact deny ((r 59 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux740.mp p).2 4 (by decide)))
  have c31709 : v 175 → ¬ v 740 → ¬ v 218 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 54 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
      exact deny ((r 97 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104012 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux740.mpr hand)
  have c31711 : v 175 → ¬ v 740 → ¬ v 177 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 54 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
      exact deny ((r 56 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104012 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux740.mpr hand)
  have c31712 : v 741 → ¬ v 86 → False := by
    intro p deny
    exact deny ((l 85 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr (aux741.mp p).1)
  have c31713 : v 741 → ¬ v 78 → False := by
    intro p deny
    exact deny ((l 77 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux741.mp p).2 1 (by decide)))
  have c31715 : v 741 → ¬ v 75 → False := by
    intro p deny
    exact deny ((l 74 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux741.mp p).2 4 (by decide)))
  have c31720 : v 70 → ¬ v 741 → ¬ v 86 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 69 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((l 85 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104012 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux741.mpr hand)
  have c31722 : v 70 → ¬ v 741 → ¬ v 71 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 69 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((l 70 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104012 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux741.mpr hand)
  have c31723 : v 742 → ¬ v 206 → False := by
    intro p deny
    exact deny ((r 85 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr (aux742.mp p).1)
  have c31724 : v 742 → ¬ v 198 → False := by
    intro p deny
    exact deny ((r 77 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux742.mp p).2 1 (by decide)))
  have c31726 : v 742 → ¬ v 195 → False := by
    intro p deny
    exact deny ((r 74 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux742.mp p).2 4 (by decide)))
  have c31731 : v 190 → ¬ v 742 → ¬ v 206 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 69 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 85 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104012 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux742.mpr hand)
  have c31733 : v 190 → ¬ v 742 → ¬ v 191 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 69 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((r 70 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104012 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux742.mpr hand)
  have c31734 : v 743 → ¬ v 78 → False := by
    intro p deny
    exact deny ((l 77 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux743.mp p).1)
  have c31735 : v 743 → ¬ v 86 → False := by
    intro p deny
    exact deny ((l 85 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux743.mp p).2 2 (by decide)))
  have c31737 : v 743 → ¬ v 85 → False := by
    intro p deny
    exact deny ((l 84 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux743.mp p).2 3 (by decide)))
  have c31739 : v 743 → ¬ v 71 → False := by
    intro p deny
    exact deny ((l 70 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux743.mp p).2 6 (by decide)))
  have c31742 : v 70 → ¬ v 743 → ¬ v 78 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 69 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((l 77 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104012 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux743.mpr hand)
  have c31744 : v 70 → ¬ v 743 → ¬ v 72 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 69 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
      exact deny ((l 71 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104012 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux743.mpr hand)
  have c31745 : v 744 → ¬ v 198 → False := by
    intro p deny
    exact deny ((r 77 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux744.mp p).1)
  have c31746 : v 744 → ¬ v 206 → False := by
    intro p deny
    exact deny ((r 85 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux744.mp p).2 2 (by decide)))
  have c31748 : v 744 → ¬ v 205 → False := by
    intro p deny
    exact deny ((r 84 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux744.mp p).2 3 (by decide)))
  have c31755 : v 190 → ¬ v 744 → ¬ v 192 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 69 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
      exact deny ((r 71 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104012 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux744.mpr hand)
  exact R104012.unsat v (show R104012.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 54 (by decide), no 55 (by decide)⟩, ⟨no 56 (by decide), no 59 (by decide)⟩⟩, ⟨⟨no 60 (by decide), no 69 (by decide)⟩, ⟨no 70 (by decide), no 71 (by decide)⟩⟩⟩, ⟨⟨⟨no 74 (by decide), no 77 (by decide)⟩, ⟨no 84 (by decide), no 85 (by decide)⟩⟩, ⟨⟨no 94 (by decide), no 97 (by decide)⟩, ⟨row590 h.agree rest, row591 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row686 h.agree rest, row693 h.agree rest⟩, ⟨row840 h.agree rest, row841 h.agree rest⟩⟩, ⟨⟨row952 h.agree rest, row953 h.agree rest⟩, ⟨row1046 h.agree rest, row1047 h.agree rest⟩⟩⟩, ⟨⟨⟨row1210 h.agree rest, row1211 h.agree rest⟩, ⟨row1338 h.agree rest, row1345 h.agree rest⟩⟩, ⟨⟨row1504 h.agree rest, row1505 h.agree rest⟩, ⟨row1574 h.agree rest lit h.crit h.sep h.cut ha hb, row1575 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1584 h.agree rest, row1585 h.agree rest⟩, ⟨row1592 h.agree rest, row1593 h.agree rest⟩⟩, ⟨⟨row1686 h.agree rest, row1693 h.agree rest⟩, ⟨row1712 h.agree rest, row1713 h.agree rest⟩⟩⟩, ⟨⟨⟨row1822 h.agree rest, row1825 h.agree rest⟩, ⟨row1832 h.agree rest, row1833 h.agree rest⟩⟩, ⟨⟨row1954 h.agree rest, row1955 h.agree rest⟩, ⟨row1962 h.agree rest, row1963 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2048 h.agree rest, row2049 h.agree rest⟩, ⟨row2056 h.agree rest, row2057 h.agree rest⟩⟩, ⟨⟨row2186 h.agree rest, row2189 h.agree rest⟩, ⟨row2200 h.agree rest, row2201 h.agree rest⟩⟩⟩, ⟨⟨⟨row2338 h.agree rest, row2345 h.agree rest⟩, ⟨row2366 h.agree rest, row2367 h.agree rest⟩⟩, ⟨⟨row2498 h.agree rest, row2499 h.agree rest⟩, ⟨row2506 h.agree rest, row2507 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2576 h.agree rest lit h.crit h.sep h.cut ha hb, row2577 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row4507 h.agree rest, row4509 h.agree rest⟩⟩, ⟨⟨row4510 h.agree rest, row4511 h.agree rest⟩, ⟨row4515 h.agree rest, row4612 h.agree rest⟩⟩⟩, ⟨⟨⟨row4626 h.agree rest, row4627 h.agree rest⟩, ⟨row4707 h.agree rest, row4708 h.agree rest⟩⟩, ⟨⟨row4709 h.agree rest, row4710 h.agree rest⟩, ⟨row4711 h.agree rest, row4715 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4736 h.agree rest, row4844 h.agree rest⟩, ⟨row4845 h.agree rest, row4976 h.agree rest⟩⟩, ⟨⟨row4977 h.agree rest, row5120 h.agree rest⟩, ⟨row5121 h.agree rest, row5122 h.agree rest⟩⟩⟩, ⟨⟨⟨row5127 h.agree rest, row5148 h.agree rest⟩, ⟨row5246 h.agree rest, row5272 h.agree rest⟩⟩, ⟨⟨row5273 h.agree rest, row5417 h.agree rest⟩, ⟨row5420 h.agree rest, row5550 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5551 h.agree rest lit h.crit h.sep h.cut ha hb, row13480 h.agree rest⟩, ⟨row13481 h.agree rest, row13580 h.agree rest⟩⟩, ⟨⟨row13581 h.agree rest, row13582 h.agree rest⟩, ⟨row13583 h.agree rest, row13684 h.agree rest⟩⟩⟩, ⟨⟨⟨row13685 h.agree rest, row13696 h.agree rest⟩, ⟨row13697 h.agree rest, row13819 h.agree rest⟩⟩, ⟨⟨row13820 h.agree rest, row13821 h.agree rest⟩, ⟨row13953 h.agree rest, row13954 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row13955 h.agree rest, row14108 h.agree rest⟩, ⟨row14109 h.agree rest, row14124 h.agree rest⟩⟩, ⟨⟨row14125 h.agree rest, row14224 h.agree rest⟩, ⟨row14225 h.agree rest, row14226 h.agree rest⟩⟩⟩, ⟨⟨⟨row14227 h.agree rest, row14412 h.agree rest⟩, ⟨row14413 h.agree rest, row14528 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14529 h.agree rest lit h.crit h.sep h.cut ha hb, row21430 h.agree rest⟩, ⟨row21528 h.agree rest, row21642 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row21792 h.agree rest, row21924 h.agree rest⟩, ⟨row22062 h.agree rest, row22206 h.agree rest⟩⟩, ⟨⟨row22408 h.agree rest, row22514 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row24474 h.agree rest, row24476 h.agree rest⟩⟩⟩, ⟨⟨⟨row24477 h.agree rest, row24568 h.agree rest⟩, ⟨row24572 h.agree rest, row24573 h.agree rest⟩⟩, ⟨⟨row24698 h.agree rest, row24702 h.agree rest⟩, ⟨row24703 h.agree rest, row24722 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row24808 h.agree rest, row24809 h.agree rest⟩, ⟨row24830 h.agree rest, row24948 h.agree rest⟩⟩, ⟨⟨row24949 h.agree rest, row24966 h.agree rest⟩, ⟨row25058 h.agree rest, row25062 h.agree rest⟩⟩⟩, ⟨⟨⟨row25063 h.agree rest, row25084 h.agree rest⟩, ⟨row25206 h.agree rest, row25210 h.agree rest⟩⟩, ⟨⟨row25211 h.agree rest, row25376 h.agree rest⟩, ⟨row25378 h.agree rest, row25379 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25556 h.agree rest lit h.crit h.sep h.cut ha hb, row25557 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row27527 h.agree rest, row27623 h.agree rest⟩⟩, ⟨⟨row27755 h.agree rest, row27865 h.agree rest⟩, ⟨row28005 h.agree rest, row28115 h.agree rest⟩⟩⟩, ⟨⟨⟨row28261 h.agree rest, row28429 h.agree rest⟩, ⟨row28609 h.agree rest lit h.crit h.sep h.cut ha hb, Direct104012.row31620 h aux⟩⟩, ⟨⟨Direct104012.row31622 h aux, Direct104012.row31632 h aux⟩, ⟨Direct104012.row31634 h aux, Direct104012.row31644 h aux⟩⟩⟩⟩, ⟨⟨⟨⟨Direct104012.row31646 h aux, Direct104012.row31656 h aux⟩, ⟨Direct104012.row31658 h aux, c31690⟩⟩, ⟨⟨c31691, c31693⟩, ⟨c31695, c31698⟩⟩⟩, ⟨⟨⟨c31699, c31700⟩, ⟨c31701, c31702⟩⟩, ⟨⟨c31704, c31709⟩, ⟨c31711, c31712⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31713, c31715⟩, ⟨c31720, c31722⟩⟩, ⟨⟨c31723, c31724⟩, ⟨c31726, c31731⟩⟩⟩, ⟨⟨⟨c31733, c31734⟩, ⟨c31735, c31737⟩⟩, ⟨⟨c31739, c31742⟩, ⟨c31744, c31745⟩⟩⟩⟩, ⟨⟨c31746, c31748⟩, c31755⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104012
