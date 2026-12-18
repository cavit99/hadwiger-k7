import Section6Pilot.Attach39574
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch01
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39574
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39574 Attach39574
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39574 i j = true) : False := by
  have agree : Realizes G t 39574 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39574 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 661 then witness t A {2,4,6} {0,3,5} 0 else
    if k = 662 then witness t B {2,4,6} {0,3,5} 0 else
    if k = 663 then witness t A {0,4,5} {2,3,6} 6 else
    if k = 664 then witness t B {0,4,5} {2,3,6} 6 else
    if k = 665 then witness t A {2,3,6} {0,4,5} 0 else
    if k = 666 then witness t B {2,3,6} {0,4,5} 0 else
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
  have aux661 : v 661 ↔ witness t A {2,4,6} {0,3,5} 0 := by
    unfold v Attach39574.val Selector.valuation
    rw [Membership.selector 661 (by decide)]
    rfl
  have aux662 : v 662 ↔ witness t B {2,4,6} {0,3,5} 0 := by
    unfold v Attach39574.val Selector.valuation
    rw [Membership.selector 662 (by decide)]
    rfl
  have aux663 : v 663 ↔ witness t A {0,4,5} {2,3,6} 6 := by
    unfold v Attach39574.val Selector.valuation
    rw [Membership.selector 663 (by decide)]
    rfl
  have aux664 : v 664 ↔ witness t B {0,4,5} {2,3,6} 6 := by
    unfold v Attach39574.val Selector.valuation
    rw [Membership.selector 664 (by decide)]
    rfl
  have aux665 : v 665 ↔ witness t A {2,3,6} {0,4,5} 0 := by
    unfold v Attach39574.val Selector.valuation
    rw [Membership.selector 665 (by decide)]
    rfl
  have aux666 : v 666 ↔ witness t B {2,3,6} {0,4,5} 0 := by
    unfold v Attach39574.val Selector.valuation
    rw [Membership.selector 666 (by decide)]
    rfl
  have c25695 : v 661 → ¬ v 86 → False := by
    intro p deny
    exact deny ((l 85 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux661.mp p).1)
  have c25696 : v 661 → ¬ v 37 → False := by
    intro p deny
    exact deny ((l 36 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux661.mp p).2 2 (by decide)))
  have c25698 : v 661 → ¬ v 36 → False := by
    intro p deny
    exact deny ((l 35 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux661.mp p).2 4 (by decide)))
  have c25703 : v 29 → ¬ v 661 → ¬ v 86 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 28 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
      exact deny ((l 85 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39574 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux661.mpr hand)
  have c25704 : v 29 → ¬ v 661 → ¬ v 82 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 28 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
      exact deny ((l 81 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39574 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux661.mpr hand)
  have c25705 : v 29 → ¬ v 661 → ¬ v 32 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 28 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
      exact deny ((l 31 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39574 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux661.mpr hand)
  have c25706 : v 662 → ¬ v 199 → False := by
    intro p deny
    exact deny ((r 85 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux662.mp p).1)
  have c25707 : v 662 → ¬ v 150 → False := by
    intro p deny
    exact deny ((r 36 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux662.mp p).2 2 (by decide)))
  have c25709 : v 662 → ¬ v 149 → False := by
    intro p deny
    exact deny ((r 35 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux662.mp p).2 4 (by decide)))
  have c25714 : v 142 → ¬ v 662 → ¬ v 199 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 28 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
      exact deny ((r 85 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39574 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux662.mpr hand)
  have c25717 : v 663 → ¬ v 50 → False := by
    intro p deny
    exact deny ((l 49 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux663.mp p).1)
  have c25718 : v 663 → ¬ v 60 → False := by
    intro p deny
    exact deny ((l 59 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux663.mp p).2 0 (by decide)))
  have c25720 : v 663 → ¬ v 56 → False := by
    intro p deny
    exact deny ((l 55 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {0,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux663.mp p).2 4 (by decide)))
  have c25722 : v 663 → ¬ v 52 → False := by
    intro p deny
    exact deny ((l 51 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {0,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux663.mp p).2 5 (by decide)))
  have c25725 : v 49 → ¬ v 663 → ¬ v 70 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 48 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((l 69 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 39574 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux663.mpr hand)
  have c25727 : v 49 → ¬ v 663 → ¬ v 50 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 48 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((l 49 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 39574 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux663.mpr hand)
  have c25728 : v 664 → ¬ v 163 → False := by
    intro p deny
    exact deny ((r 49 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux664.mp p).1)
  have c25729 : v 664 → ¬ v 173 → False := by
    intro p deny
    exact deny ((r 59 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux664.mp p).2 0 (by decide)))
  have c25731 : v 664 → ¬ v 169 → False := by
    intro p deny
    exact deny ((r 55 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {0,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux664.mp p).2 4 (by decide)))
  have c25733 : v 664 → ¬ v 165 → False := by
    intro p deny
    exact deny ((r 51 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {0,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux664.mp p).2 5 (by decide)))
  have c25736 : v 162 → ¬ v 664 → ¬ v 183 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 48 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 69 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 39574 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux664.mpr hand)
  have c25738 : v 162 → ¬ v 664 → ¬ v 163 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 48 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((r 49 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 39574 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux664.mpr hand)
  have c25739 : v 665 → ¬ v 60 → False := by
    intro p deny
    exact deny ((l 59 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux665.mp p).1)
  have c25740 : v 665 → ¬ v 70 → False := by
    intro p deny
    exact deny ((l 69 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux665.mp p).2 2 (by decide)))
  have c25742 : v 665 → ¬ v 69 → False := by
    intro p deny
    exact deny ((l 68 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux665.mp p).2 3 (by decide)))
  have c25744 : v 665 → ¬ v 50 → False := by
    intro p deny
    exact deny ((l 49 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {2,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux665.mp p).2 6 (by decide)))
  have c25747 : v 49 → ¬ v 665 → ¬ v 60 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 48 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((l 59 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39574 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux665.mpr hand)
  have c25750 : v 666 → ¬ v 173 → False := by
    intro p deny
    exact deny ((r 59 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux666.mp p).1)
  have c25751 : v 666 → ¬ v 183 → False := by
    intro p deny
    exact deny ((r 69 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux666.mp p).2 2 (by decide)))
  have c25753 : v 666 → ¬ v 182 → False := by
    intro p deny
    exact deny ((r 68 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux666.mp p).2 3 (by decide)))
  have c25758 : v 162 → ¬ v 666 → ¬ v 173 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 48 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((r 59 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39574 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux666.mpr hand)
  have c25760 : v 162 → ¬ v 666 → ¬ v 165 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 48 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((r 51 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {2,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39574 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux666.mpr hand)
  exact R39574.unsat v (show R39574.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 28 (by decide), no 31 (by decide)⟩, ⟨no 35 (by decide), no 36 (by decide)⟩⟩, ⟨⟨no 40 (by decide), no 48 (by decide)⟩, ⟨no 49 (by decide), no 51 (by decide)⟩⟩⟩, ⟨⟨⟨no 55 (by decide), no 59 (by decide)⟩, ⟨no 68 (by decide), no 69 (by decide)⟩⟩, ⟨⟨no 73 (by decide), no 81 (by decide)⟩, ⟨no 85 (by decide), row543 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row547 h.agree rest, row561 h.agree rest⟩, ⟨row562 h.agree rest, row641 h.agree rest⟩⟩, ⟨⟨row645 h.agree rest, row663 h.agree rest⟩, ⟨row664 h.agree rest, row757 h.agree rest⟩⟩⟩, ⟨⟨⟨row765 h.agree rest, row782 h.agree rest⟩, ⟨row783 h.agree rest, row901 h.agree rest⟩⟩, ⟨⟨row909 h.agree rest, row928 h.agree rest⟩, ⟨row929 h.agree rest, row1029 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1035 h.agree rest, row1036 h.agree rest⟩, ⟨row1051 h.agree rest, row1145 h.agree rest⟩⟩, ⟨⟨row1149 h.agree rest, row1150 h.agree rest⟩, ⟨row1165 h.agree rest, row1241 h.agree rest⟩⟩⟩, ⟨⟨⟨row1247 h.agree rest, row1248 h.agree rest⟩, ⟨row1249 h.agree rest, row1273 h.agree rest⟩⟩, ⟨⟨row1425 h.agree rest, row1431 h.agree rest⟩, ⟨row1432 h.agree rest, row1433 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1451 h.agree rest, row1539 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row1540 h.agree rest lit h.crit h.sep h.cut ha hb, row1561 h.agree rest⟩⟩, ⟨⟨row1562 h.agree rest, row1665 h.agree rest⟩, ⟨row1666 h.agree rest, row1773 h.agree rest⟩⟩⟩, ⟨⟨⟨row1774 h.agree rest, row1915 h.agree rest⟩, ⟨row1916 h.agree rest, row2033 h.agree rest⟩⟩, ⟨⟨row2034 h.agree rest, row2147 h.agree rest⟩, ⟨row2148 h.agree rest, row2243 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2244 h.agree rest, row2427 h.agree rest⟩, ⟨row2428 h.agree rest, row2537 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2538 h.agree rest lit h.crit h.sep h.cut ha hb, row3477 h.agree rest⟩, ⟨row3478 h.agree rest, row3484 h.agree rest⟩⟩⟩, ⟨⟨⟨row3486 h.agree rest, row3497 h.agree rest⟩, ⟨row3581 h.agree rest, row3582 h.agree rest⟩⟩, ⟨⟨row3588 h.agree rest, row3590 h.agree rest⟩, ⟨row3605 h.agree rest, row3704 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3705 h.agree rest, row3712 h.agree rest⟩, ⟨row3719 h.agree rest, row3729 h.agree rest⟩⟩, ⟨⟨row3840 h.agree rest, row3841 h.agree rest⟩, ⟨row3848 h.agree rest, row3851 h.agree rest⟩⟩⟩, ⟨⟨⟨row3863 h.agree rest, row3947 h.agree rest⟩, ⟨row3948 h.agree rest, row3953 h.agree rest⟩⟩, ⟨⟨row3972 h.agree rest, row4083 h.agree rest⟩, ⟨row4084 h.agree rest, row4085 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4100 h.agree rest, row4199 h.agree rest⟩, ⟨row4200 h.agree rest, row4210 h.agree rest⟩⟩, ⟨⟨row4235 h.agree rest, row4236 h.agree rest⟩, ⟨row4363 h.agree rest, row4364 h.agree rest⟩⟩⟩, ⟨⟨⟨row4366 h.agree rest, row4379 h.agree rest⟩, ⟨row4380 h.agree rest, row4453 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4454 h.agree rest lit h.crit h.sep h.cut ha hb, row5399 h.agree rest⟩, ⟨row5400 h.agree rest, row5503 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row5504 h.agree rest, row5641 h.agree rest⟩, ⟨row5642 h.agree rest, row5777 h.agree rest⟩⟩, ⟨⟨row5778 h.agree rest, row5871 h.agree rest⟩, ⟨row5872 h.agree rest, row6003 h.agree rest⟩⟩⟩, ⟨⟨⟨row6004 h.agree rest, row6151 h.agree rest⟩, ⟨row6152 h.agree rest, row6297 h.agree rest⟩⟩, ⟨⟨row6298 h.agree rest, row6371 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row6372 h.agree rest lit h.crit h.sep h.cut ha hb, row9213 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row9215 h.agree rest, row9216 h.agree rest⟩, ⟨row9309 h.agree rest, row9311 h.agree rest⟩⟩, ⟨⟨row9312 h.agree rest, row9397 h.agree rest⟩, ⟨row9398 h.agree rest, row9555 h.agree rest⟩⟩⟩, ⟨⟨⟨row9556 h.agree rest, row9655 h.agree rest⟩, ⟨row9657 h.agree rest, row9671 h.agree rest⟩⟩, ⟨⟨row9672 h.agree rest, row9779 h.agree rest⟩, ⟨row9781 h.agree rest, row9795 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row9796 h.agree rest, row9917 h.agree rest⟩, ⟨row9921 h.agree rest, row9923 h.agree rest⟩⟩, ⟨⟨row9927 h.agree rest, row9930 h.agree rest⟩, ⟨row9931 h.agree rest, row9963 h.agree rest⟩⟩⟩, ⟨⟨⟨row10081 h.agree rest, row10085 h.agree rest⟩, ⟨row10087 h.agree rest, row10091 h.agree rest⟩⟩, ⟨⟨row10094 h.agree rest, row10095 h.agree rest⟩, ⟨row10125 h.agree rest, row10207 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10208 h.agree rest lit h.crit h.sep h.cut ha hb, row10214 h.agree rest⟩, ⟨row10312 h.agree rest, row10392 h.agree rest⟩⟩, ⟨⟨row10542 h.agree rest, row10638 h.agree rest⟩, ⟨row10772 h.agree rest, row10914 h.agree rest⟩⟩⟩, ⟨⟨⟨row11062 h.agree rest, row11168 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨Direct39574.row25641 h aux, Direct39574.row25643 h aux⟩⟩, ⟨⟨Direct39574.row25653 h aux, Direct39574.row25655 h aux⟩, ⟨Direct39574.row25669 h aux, Direct39574.row25671 h aux⟩⟩⟩⟩, ⟨⟨⟨⟨c25695, c25696⟩, ⟨c25698, c25703⟩⟩, ⟨⟨c25704, c25705⟩, ⟨c25706, c25707⟩⟩⟩, ⟨⟨⟨c25709, c25714⟩, ⟨c25717, c25718⟩⟩, ⟨⟨c25720, c25722⟩, ⟨c25725, c25727⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c25728, c25729⟩, ⟨c25731, c25733⟩⟩, ⟨⟨c25736, c25738⟩, ⟨c25739, c25740⟩⟩⟩, ⟨⟨⟨c25742, c25744⟩, ⟨c25747, c25750⟩⟩, ⟨⟨c25751, c25753⟩, ⟨c25758, c25760⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39574
