import Section6Pilot.Attach111558
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch02
import Section6Pilot.DirectBatch07
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble111558
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask111558 Attach111558
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 111558 i j = true) : False := by
  have agree : Realizes G t 111558 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 111558 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 607 then witness t A {0,1,3} {4,5,6} 6 else
    if k = 608 then witness t B {0,1,3} {4,5,6} 6 else
    if k = 609 then witness t A {4,5,6} {0,1,3} 3 else
    if k = 610 then witness t B {4,5,6} {0,1,3} 3 else
    if k = 611 then witness t A {0,1,5} {2,3,6} 6 else
    if k = 612 then witness t B {0,1,5} {2,3,6} 6 else
    if k = 613 then witness t A {2,3,6} {0,1,5} 5 else
    if k = 614 then witness t B {2,3,6} {0,1,5} 5 else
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
  have aux607 : v 607 ↔ witness t A {0,1,3} {4,5,6} 6 := by
    unfold v Attach111558.val Selector.valuation
    rw [Membership.selector 607 (by decide)]
    rfl
  have aux608 : v 608 ↔ witness t B {0,1,3} {4,5,6} 6 := by
    unfold v Attach111558.val Selector.valuation
    rw [Membership.selector 608 (by decide)]
    rfl
  have aux609 : v 609 ↔ witness t A {4,5,6} {0,1,3} 3 := by
    unfold v Attach111558.val Selector.valuation
    rw [Membership.selector 609 (by decide)]
    rfl
  have aux610 : v 610 ↔ witness t B {4,5,6} {0,1,3} 3 := by
    unfold v Attach111558.val Selector.valuation
    rw [Membership.selector 610 (by decide)]
    rfl
  have aux611 : v 611 ↔ witness t A {0,1,5} {2,3,6} 6 := by
    unfold v Attach111558.val Selector.valuation
    rw [Membership.selector 611 (by decide)]
    rfl
  have aux612 : v 612 ↔ witness t B {0,1,5} {2,3,6} 6 := by
    unfold v Attach111558.val Selector.valuation
    rw [Membership.selector 612 (by decide)]
    rfl
  have aux613 : v 613 ↔ witness t A {2,3,6} {0,1,5} 5 := by
    unfold v Attach111558.val Selector.valuation
    rw [Membership.selector 613 (by decide)]
    rfl
  have aux614 : v 614 ↔ witness t B {2,3,6} {0,1,5} 5 := by
    unfold v Attach111558.val Selector.valuation
    rw [Membership.selector 614 (by decide)]
    rfl
  have c18073 : v 607 → ¬ v 3 → False := by
    intro p deny
    exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux607.mp p).1)
  have c18083 : v 2 → ¬ v 607 → ¬ v 3 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 111558 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux607.mpr hand)
  have c18084 : v 608 → ¬ v 82 → False := by
    intro p deny
    exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux608.mp p).1)
  have c18085 : v 608 → ¬ v 124 → False := by
    intro p deny
    exact deny ((r 44 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux608.mp p).2 0 (by decide)))
  have c18087 : v 608 → ¬ v 114 → False := by
    intro p deny
    exact deny ((r 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux608.mp p).2 1 (by decide)))
  have c18089 : v 608 → ¬ v 103 → False := by
    intro p deny
    exact deny ((r 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux608.mp p).2 3 (by decide)))
  have c18092 : v 81 → ¬ v 608 → ¬ v 85 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((r 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 111558 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux608.mpr hand)
  have c18093 : v 81 → ¬ v 608 → ¬ v 84 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((r 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 111558 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux608.mpr hand)
  have c18095 : v 609 → ¬ v 24 → False := by
    intro p deny
    exact deny ((l 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr (aux609.mp p).1)
  have c18096 : v 609 → ¬ v 6 → False := by
    intro p deny
    exact deny ((l 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux609.mp p).2 4 (by decide)))
  have c18098 : v 609 → ¬ v 5 → False := by
    intro p deny
    exact deny ((l 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux609.mp p).2 5 (by decide)))
  have c18103 : v 2 → ¬ v 609 → ¬ v 45 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((l 44 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 111558 2 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux609.mpr hand)
  have c18104 : v 2 → ¬ v 609 → ¬ v 35 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((l 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 111558 2 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux609.mpr hand)
  have c18105 : v 2 → ¬ v 609 → ¬ v 24 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((l 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 111558 2 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux609.mpr hand)
  have c18106 : v 610 → ¬ v 103 → False := by
    intro p deny
    exact deny ((r 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr (aux610.mp p).1)
  have c18107 : v 610 → ¬ v 85 → False := by
    intro p deny
    exact deny ((r 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux610.mp p).2 4 (by decide)))
  have c18109 : v 610 → ¬ v 84 → False := by
    intro p deny
    exact deny ((r 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux610.mp p).2 5 (by decide)))
  have c18114 : v 81 → ¬ v 610 → ¬ v 124 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((r 44 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 111558 2 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux610.mpr hand)
  have c18115 : v 81 → ¬ v 610 → ¬ v 114 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((r 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 111558 2 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux610.mpr hand)
  have c18116 : v 81 → ¬ v 610 → ¬ v 103 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((r 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 111558 2 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux610.mpr hand)
  have c18117 : v 611 → ¬ v 10 → False := by
    intro p deny
    exact deny ((l 9 (by decide) [0, 0, 1, 1, 2, 0, 3] rfl {0,1,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux611.mp p).1)
  have c18126 : v 8 → ¬ v 611 → ¬ v 18 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,5} {2,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 7 (by decide) [0, 0, 1, 1, 2, 0, 1] rfl {0,1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((l 17 (by decide) [0, 0, 1, 2, 3, 0, 1] rfl {0,1,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 111558 4 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux611.mpr hand)
  have c18127 : v 8 → ¬ v 611 → ¬ v 10 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,5} {2,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 7 (by decide) [0, 0, 1, 1, 2, 0, 1] rfl {0,1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((l 9 (by decide) [0, 0, 1, 1, 2, 0, 3] rfl {0,1,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 111558 4 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux611.mpr hand)
  have c18128 : v 612 → ¬ v 89 → False := by
    intro p deny
    exact deny ((r 9 (by decide) [0, 0, 1, 1, 2, 0, 3] rfl {0,1,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux612.mp p).1)
  have c18129 : v 612 → ¬ v 133 → False := by
    intro p deny
    exact deny ((r 53 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux612.mp p).2 0 (by decide)))
  have c18131 : v 612 → ¬ v 130 → False := by
    intro p deny
    exact deny ((r 50 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {0,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux612.mp p).2 1 (by decide)))
  have c18133 : v 612 → ¬ v 93 → False := by
    intro p deny
    exact deny ((r 13 (by decide) [0, 0, 1, 1, 2, 3, 1] rfl {0,1} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux612.mp p).2 5 (by decide)))
  have c18136 : v 87 → ¬ v 612 → ¬ v 98 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,5} {2,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 7 (by decide) [0, 0, 1, 1, 2, 0, 1] rfl {0,1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 18 (by decide) [0, 0, 1, 2, 3, 0, 2] rfl {0,1,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 111558 4 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux612.mpr hand)
  have c18137 : v 87 → ¬ v 612 → ¬ v 97 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,5} {2,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 7 (by decide) [0, 0, 1, 1, 2, 0, 1] rfl {0,1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((r 17 (by decide) [0, 0, 1, 2, 3, 0, 1] rfl {0,1,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 111558 4 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux612.mpr hand)
  have c18139 : v 613 → ¬ v 14 → False := by
    intro p deny
    exact deny ((l 13 (by decide) [0, 0, 1, 1, 2, 3, 1] rfl {2,3,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr (aux613.mp p).1)
  have c18140 : v 613 → ¬ v 19 → False := by
    intro p deny
    exact deny ((l 18 (by decide) [0, 0, 1, 2, 3, 0, 2] rfl {3,6} {0,1,5} (by unfold matchesPair; decide +kernel)).mpr ((aux613.mp p).2 2 (by decide)))
  have c18142 : v 613 → ¬ v 18 → False := by
    intro p deny
    exact deny ((l 17 (by decide) [0, 0, 1, 2, 3, 0, 1] rfl {2,6} {0,1,5} (by unfold matchesPair; decide +kernel)).mpr ((aux613.mp p).2 3 (by decide)))
  have c18147 : v 8 → ¬ v 613 → ¬ v 54 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,1,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 7 (by decide) [0, 0, 1, 1, 2, 0, 1] rfl {2,3,6} {0,1,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,5} : Finset V).erase 0 = {1,5} by decide] at mem
      exact deny ((l 53 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,5} : Finset V), Census.bit 111558 4 j ≠ true → j = 5 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux613.mpr hand)
  have c18148 : v 8 → ¬ v 613 → ¬ v 51 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,1,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 7 (by decide) [0, 0, 1, 1, 2, 0, 1] rfl {2,3,6} {0,1,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,5} : Finset V).erase 1 = {0,5} by decide] at mem
      exact deny ((l 50 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {2,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,5} : Finset V), Census.bit 111558 4 j ≠ true → j = 5 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux613.mpr hand)
  have c18149 : v 8 → ¬ v 613 → ¬ v 14 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,1,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 7 (by decide) [0, 0, 1, 1, 2, 0, 1] rfl {2,3,6} {0,1,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,1,5} : Finset V).erase 5 = {0,1} by decide] at mem
      exact deny ((l 13 (by decide) [0, 0, 1, 1, 2, 3, 1] rfl {2,3,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,5} : Finset V), Census.bit 111558 4 j ≠ true → j = 5 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux613.mpr hand)
  have c18150 : v 614 → ¬ v 93 → False := by
    intro p deny
    exact deny ((r 13 (by decide) [0, 0, 1, 1, 2, 3, 1] rfl {2,3,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr (aux614.mp p).1)
  have c18151 : v 614 → ¬ v 98 → False := by
    intro p deny
    exact deny ((r 18 (by decide) [0, 0, 1, 2, 3, 0, 2] rfl {3,6} {0,1,5} (by unfold matchesPair; decide +kernel)).mpr ((aux614.mp p).2 2 (by decide)))
  have c18153 : v 614 → ¬ v 97 → False := by
    intro p deny
    exact deny ((r 17 (by decide) [0, 0, 1, 2, 3, 0, 1] rfl {2,6} {0,1,5} (by unfold matchesPair; decide +kernel)).mpr ((aux614.mp p).2 3 (by decide)))
  have c18158 : v 87 → ¬ v 614 → ¬ v 133 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,1,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 7 (by decide) [0, 0, 1, 1, 2, 0, 1] rfl {2,3,6} {0,1,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,5} : Finset V).erase 0 = {1,5} by decide] at mem
      exact deny ((r 53 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,5} : Finset V), Census.bit 111558 4 j ≠ true → j = 5 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux614.mpr hand)
  have c18159 : v 87 → ¬ v 614 → ¬ v 130 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,1,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 7 (by decide) [0, 0, 1, 1, 2, 0, 1] rfl {2,3,6} {0,1,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,5} : Finset V).erase 1 = {0,5} by decide] at mem
      exact deny ((r 50 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {2,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,5} : Finset V), Census.bit 111558 4 j ≠ true → j = 5 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux614.mpr hand)
  exact R111558.unsat v (show R111558.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 2 (by decide)⟩, ⟨no 4 (by decide), no 5 (by decide)⟩⟩, ⟨⟨no 7 (by decide), no 9 (by decide)⟩, ⟨no 13 (by decide), no 17 (by decide)⟩⟩⟩, ⟨⟨⟨no 18 (by decide), no 23 (by decide)⟩, ⟨no 34 (by decide), no 38 (by decide)⟩⟩, ⟨⟨no 44 (by decide), no 48 (by decide)⟩, ⟨no 50 (by decide), no 53 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 64 (by decide), no 68 (by decide)⟩, ⟨row371 h.agree rest, row375 h.agree rest⟩⟩, ⟨⟨row377 h.agree rest, row381 h.agree rest⟩, ⟨row382 h.agree rest, row451 h.agree rest⟩⟩⟩, ⟨⟨⟨row452 h.agree rest, row453 h.agree rest⟩, ⟨row533 h.agree rest, row537 h.agree rest⟩⟩, ⟨⟨row539 h.agree rest, row543 h.agree rest⟩, ⟨row544 h.agree rest, row635 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row636 h.agree rest, row637 h.agree rest⟩, ⟨row715 h.agree rest, row716 h.agree rest⟩⟩, ⟨⟨row719 h.agree rest, row721 h.agree rest⟩, ⟨row725 h.agree rest, row726 h.agree rest⟩⟩⟩, ⟨⟨⟨row781 h.agree rest, row782 h.agree rest⟩, ⟨row783 h.agree rest, row861 h.agree rest⟩⟩, ⟨⟨row862 h.agree rest, row864 h.agree rest⟩, ⟨row865 h.agree rest, row866 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row867 h.agree rest, row908 h.agree rest⟩, ⟨row957 h.agree rest, row958 h.agree rest⟩⟩, ⟨⟨row959 h.agree rest, row961 h.agree rest⟩, ⟨row1039 h.agree rest lit h.crit h.sep h.cut ha hb, row1040 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1043 h.agree rest, row1044 h.agree rest⟩, ⟨row1045 h.agree rest, row1046 h.agree rest⟩⟩, ⟨⟨row1117 h.agree rest, row1118 h.agree rest⟩, ⟨row1119 h.agree rest, row1120 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1199 h.agree rest, row1200 h.agree rest⟩, ⟨row1201 h.agree rest, row1202 h.agree rest⟩⟩, ⟨⟨row1203 h.agree rest, row1205 h.agree rest⟩, ⟨row1207 h.agree rest, row1208 h.agree rest⟩⟩⟩, ⟨⟨⟨row1212 h.agree rest, row1276 h.agree rest⟩, ⟨row1279 h.agree rest, row1280 h.agree rest⟩⟩, ⟨⟨row1289 h.agree rest, row1290 h.agree rest⟩, ⟨row1361 h.agree rest, row1362 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1363 h.agree rest, row1367 h.agree rest⟩, ⟨row1382 h.agree rest, row1386 h.agree rest⟩⟩, ⟨⟨row1479 h.agree rest, row1480 h.agree rest⟩, ⟨row1489 h.agree rest, row1490 h.agree rest⟩⟩⟩, ⟨⟨⟨row1561 h.agree rest, row1562 h.agree rest⟩, ⟨row1563 h.agree rest, row1564 h.agree rest⟩⟩, ⟨⟨row1565 h.agree rest, row1567 h.agree rest⟩, ⟨row1569 h.agree rest, row1570 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1574 h.agree rest, row1641 h.agree rest⟩, ⟨row1642 h.agree rest, row1643 h.agree rest⟩⟩, ⟨⟨row1644 h.agree rest, row1723 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row1724 h.agree rest lit h.crit h.sep h.cut ha hb, row1726 h.agree rest⟩⟩⟩, ⟨⟨⟨row1728 h.agree rest, row1732 h.agree rest⟩, ⟨row1734 h.agree rest, row1802 h.agree rest⟩⟩, ⟨⟨row1804 h.agree rest, row1884 h.agree rest⟩, ⟨row1886 h.agree rest, row1900 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1998 h.agree rest, row2000 h.agree rest⟩, ⟨row2084 h.agree rest, row2160 h.agree rest⟩⟩, ⟨⟨row2162 h.agree rest, row2164 h.agree rest⟩, ⟨row2246 h.agree rest, row2326 h.agree rest⟩⟩⟩, ⟨⟨⟨row2328 h.agree rest, row2408 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row3011 h.agree rest, row3075 h.agree rest⟩⟩, ⟨⟨row3151 h.agree rest, row3159 h.agree rest⟩, ⟨row3161 h.agree rest, row3223 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3225 h.agree rest, row3227 h.agree rest⟩, ⟨row3229 h.agree rest, row3231 h.agree rest⟩⟩, ⟨⟨row3329 h.agree rest, row3419 h.agree rest⟩, ⟨row3501 h.agree rest, row3579 h.agree rest⟩⟩⟩, ⟨⟨⟨row3651 h.agree rest lit h.crit h.sep h.cut ha hb, row4295 h.agree rest⟩, ⟨row4300 h.agree rest, row4301 h.agree rest⟩⟩, ⟨⟨row4302 h.agree rest, row4303 h.agree rest⟩, ⟨row4304 h.agree rest, row4305 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4379 h.agree rest, row4380 h.agree rest⟩, ⟨row4389 h.agree rest, row4390 h.agree rest⟩⟩, ⟨⟨row4457 h.agree rest, row4462 h.agree rest⟩, ⟨row4463 h.agree rest, row4464 h.agree rest⟩⟩⟩, ⟨⟨⟨row4465 h.agree rest, row4466 h.agree rest⟩, ⟨row4467 h.agree rest, row4559 h.agree rest⟩⟩, ⟨⟨row4560 h.agree rest, row4561 h.agree rest⟩, ⟨row4562 h.agree rest, row4642 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4649 h.agree rest, row4650 h.agree rest⟩, ⟨row4705 h.agree rest, row4706 h.agree rest⟩⟩, ⟨⟨row4707 h.agree rest, row4708 h.agree rest⟩, ⟨row4785 h.agree rest, row4786 h.agree rest⟩⟩⟩, ⟨⟨⟨row4787 h.agree rest, row4791 h.agree rest⟩, ⟨row4832 h.agree rest, row4885 h.agree rest⟩⟩, ⟨⟨row4886 h.agree rest, row4895 h.agree rest⟩, ⟨row4896 h.agree rest, row4963 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row4964 h.agree rest lit h.crit h.sep h.cut ha hb, row4967 h.agree rest⟩, ⟨row4968 h.agree rest, row5029 h.agree rest⟩⟩, ⟨⟨row5030 h.agree rest, row5121 h.agree rest⟩, ⟨row5122 h.agree rest, row5197 h.agree rest⟩⟩⟩, ⟨⟨⟨row5198 h.agree rest, row5281 h.agree rest⟩, ⟨row5282 h.agree rest, row5287 h.agree rest⟩⟩, ⟨⟨row5288 h.agree rest, row5351 h.agree rest⟩, ⟨row5352 h.agree rest, row5427 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5428 h.agree rest, row5431 h.agree rest⟩, ⟨row5433 h.agree rest, row5448 h.agree rest⟩⟩, ⟨⟨row5460 h.agree rest, row5531 h.agree rest⟩, ⟨row5532 h.agree rest, row5605 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row5606 h.agree rest lit h.crit h.sep h.cut ha hb, row5609 h.agree rest⟩, ⟨row5610 h.agree rest, row5671 h.agree rest⟩⟩, ⟨⟨row5672 h.agree rest, row5763 h.agree rest⟩, ⟨row5764 h.agree rest, row5839 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row5840 h.agree rest, row5929 h.agree rest⟩, ⟨row5930 h.agree rest, row5993 h.agree rest⟩⟩, ⟨⟨row5994 h.agree rest, row6070 h.agree rest⟩, ⟨row6090 h.agree rest, row6101 h.agree rest⟩⟩⟩, ⟨⟨⟨row6173 h.agree rest, row6174 h.agree rest⟩, ⟨row6247 h.agree rest lit h.crit h.sep h.cut ha hb, row6248 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6249 h.agree rest, row6250 h.agree rest⟩, ⟨row6251 h.agree rest, row6252 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6311 h.agree rest, row6313 h.agree rest⟩, ⟨row6316 h.agree rest, row6332 h.agree rest⟩⟩, ⟨⟨row6399 h.agree rest, row6400 h.agree rest⟩, ⟨row6403 h.agree rest, row6404 h.agree rest⟩⟩⟩, ⟨⟨⟨row6481 h.agree rest, row6482 h.agree rest⟩, ⟨row6483 h.agree rest, row6484 h.agree rest⟩⟩, ⟨⟨row6549 h.agree rest, row6554 h.agree rest⟩, ⟨row6564 h.agree rest, row6639 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row6640 h.agree rest, row6641 h.agree rest⟩, ⟨row6642 h.agree rest, row6719 h.agree rest⟩⟩, ⟨⟨row6724 h.agree rest, row6725 h.agree rest⟩, ⟨row6730 h.agree rest, row6833 h.agree rest⟩⟩⟩, ⟨⟨⟨row6834 h.agree rest, row6836 h.agree rest⟩, ⟨row6911 h.agree rest lit h.crit h.sep h.cut ha hb, row6912 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6917 h.agree rest, row6971 h.agree rest⟩, ⟨row7059 h.agree rest, row7123 h.agree rest⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row7203 h.agree rest, row7207 h.agree rest⟩, ⟨row7293 h.agree rest, row7377 h.agree rest⟩⟩, ⟨⟨row7495 h.agree rest, row7577 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row8185 h.agree rest, row8249 h.agree rest⟩⟩⟩, ⟨⟨⟨row8309 h.agree rest, row8381 h.agree rest⟩, ⟨row8457 h.agree rest, row8545 h.agree rest⟩⟩, ⟨⟨row8645 h.agree rest, row8717 h.agree rest⟩, ⟨row8819 h.agree rest lit h.crit h.sep h.cut ha hb, row8830 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row8894 h.agree rest, row8954 h.agree rest⟩, ⟨row9026 h.agree rest, row9108 h.agree rest⟩⟩, ⟨⟨row9196 h.agree rest, row9290 h.agree rest⟩, ⟨row9300 h.agree rest, row9362 h.agree rest⟩⟩⟩, ⟨⟨⟨row9364 h.agree rest, row9464 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row11391 h.agree rest, row11392 h.agree rest⟩⟩, ⟨⟨row11393 h.agree rest, row11394 h.agree rest⟩, ⟨row11398 h.agree rest, row11469 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11470 h.agree rest, row11471 h.agree rest⟩, ⟨row11565 h.agree rest, row11566 h.agree rest⟩⟩, ⟨⟨row11567 h.agree rest, row11568 h.agree rest⟩, ⟨row11572 h.agree rest, row11661 h.agree rest⟩⟩⟩, ⟨⟨⟨row11662 h.agree rest, row11663 h.agree rest⟩, ⟨row11664 h.agree rest, row11667 h.agree rest⟩⟩, ⟨⟨row11741 h.agree rest, row11742 h.agree rest⟩, ⟨row11743 h.agree rest, row11744 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row11745 h.agree rest, row11746 h.agree rest⟩, ⟨row11807 h.agree rest, row11808 h.agree rest⟩⟩, ⟨⟨row11810 h.agree rest, row11873 h.agree rest⟩, ⟨row11874 h.agree rest, row11875 h.agree rest⟩⟩⟩, ⟨⟨⟨row11971 h.agree rest, row11972 h.agree rest⟩, ⟨row11976 h.agree rest, row12031 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12032 h.agree rest lit h.crit h.sep h.cut ha hb, row16824 h.agree rest⟩, ⟨row16825 h.agree rest, row16827 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16829 h.agree rest, row16855 h.agree rest⟩, ⟨row16904 h.agree rest, row16911 h.agree rest⟩⟩, ⟨⟨row16912 h.agree rest, row16961 h.agree rest⟩, ⟨row16962 h.agree rest, row16965 h.agree rest⟩⟩⟩, ⟨⟨⟨row16966 h.agree rest, row17057 h.agree rest⟩, ⟨row17058 h.agree rest, row17061 h.agree rest⟩⟩, ⟨⟨row17062 h.agree rest, row17155 h.agree rest⟩, ⟨row17156 h.agree rest, row17158 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row17159 h.agree rest, row17160 h.agree rest⟩, ⟨row17221 h.agree rest, row17222 h.agree rest⟩⟩, ⟨⟨row17223 h.agree rest, row17224 h.agree rest⟩, ⟨row17229 h.agree rest, row17303 h.agree rest⟩⟩⟩, ⟨⟨⟨row17304 h.agree rest, row17305 h.agree rest⟩, ⟨row17306 h.agree rest, row17308 h.agree rest⟩⟩, ⟨⟨row17309 h.agree rest, row17370 h.agree rest⟩, ⟨row17371 h.agree rest, row17373 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17375 h.agree rest, row17463 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row17464 h.agree rest lit h.crit h.sep h.cut ha hb, Direct111558.row18057 h aux⟩⟩, ⟨⟨Direct111558.row18059 h aux, Direct111558.row18063 h aux⟩, ⟨Direct111558.row18065 h aux, Direct111558.row18067 h aux⟩⟩⟩, ⟨⟨⟨Direct111558.row18069 h aux, Direct111558.row18071 h aux⟩, ⟨c18073, c18083⟩⟩, ⟨⟨c18084, c18085⟩, ⟨c18087, c18089⟩⟩⟩⟩, ⟨⟨⟨⟨c18092, c18093⟩, ⟨c18095, c18096⟩⟩, ⟨⟨c18098, c18103⟩, ⟨c18104, c18105⟩⟩⟩, ⟨⟨⟨c18106, c18107⟩, ⟨c18109, c18114⟩⟩, ⟨⟨c18115, c18116⟩, ⟨c18117, c18126⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c18127, c18128⟩, ⟨c18129, c18131⟩⟩, ⟨⟨c18133, c18136⟩, ⟨c18137, c18139⟩⟩⟩, ⟨⟨⟨c18140, c18142⟩, ⟨c18147, c18148⟩⟩, ⟨⟨c18149, c18150⟩, ⟨c18151, c18153⟩⟩⟩⟩, ⟨c18158, c18159⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble111558
