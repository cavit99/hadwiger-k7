import Section6Pilot.Attach106274
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch01
import Section6Pilot.DirectBatch06
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106274
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106274 Attach106274
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106274 i j = true) : False := by
  have agree : Realizes G t 106274 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106274 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 619 then witness t A {0,1,3} {4,5,6} 6 else
    if k = 620 then witness t B {0,1,3} {4,5,6} 6 else
    if k = 621 then witness t A {4,5,6} {0,1,3} 1 else
    if k = 622 then witness t B {4,5,6} {0,1,3} 1 else
    if k = 623 then witness t A {0,1,4} {3,5,6} 6 else
    if k = 624 then witness t B {0,1,4} {3,5,6} 6 else
    if k = 625 then witness t A {3,5,6} {0,1,4} 1 else
    if k = 626 then witness t B {3,5,6} {0,1,4} 1 else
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
  have aux619 : v 619 ↔ witness t A {0,1,3} {4,5,6} 6 := by
    unfold v Attach106274.val Selector.valuation
    rw [Membership.selector 619 (by decide)]
    rfl
  have aux620 : v 620 ↔ witness t B {0,1,3} {4,5,6} 6 := by
    unfold v Attach106274.val Selector.valuation
    rw [Membership.selector 620 (by decide)]
    rfl
  have aux621 : v 621 ↔ witness t A {4,5,6} {0,1,3} 1 := by
    unfold v Attach106274.val Selector.valuation
    rw [Membership.selector 621 (by decide)]
    rfl
  have aux622 : v 622 ↔ witness t B {4,5,6} {0,1,3} 1 := by
    unfold v Attach106274.val Selector.valuation
    rw [Membership.selector 622 (by decide)]
    rfl
  have aux623 : v 623 ↔ witness t A {0,1,4} {3,5,6} 6 := by
    unfold v Attach106274.val Selector.valuation
    rw [Membership.selector 623 (by decide)]
    rfl
  have aux624 : v 624 ↔ witness t B {0,1,4} {3,5,6} 6 := by
    unfold v Attach106274.val Selector.valuation
    rw [Membership.selector 624 (by decide)]
    rfl
  have aux625 : v 625 ↔ witness t A {3,5,6} {0,1,4} 1 := by
    unfold v Attach106274.val Selector.valuation
    rw [Membership.selector 625 (by decide)]
    rfl
  have aux626 : v 626 ↔ witness t B {3,5,6} {0,1,4} 1 := by
    unfold v Attach106274.val Selector.valuation
    rw [Membership.selector 626 (by decide)]
    rfl
  have c21815 : v 619 → ¬ v 3 → False := by
    intro p deny
    exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux619.mp p).1)
  have c21825 : v 2 → ¬ v 619 → ¬ v 3 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106274 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux619.mpr hand)
  have c21826 : v 620 → ¬ v 96 → False := by
    intro p deny
    exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux620.mp p).1)
  have c21827 : v 620 → ¬ v 155 → False := by
    intro p deny
    exact deny ((r 61 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux620.mp p).2 0 (by decide)))
  have c21829 : v 620 → ¬ v 145 → False := by
    intro p deny
    exact deny ((r 51 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux620.mp p).2 1 (by decide)))
  have c21831 : v 620 → ¬ v 114 → False := by
    intro p deny
    exact deny ((r 20 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux620.mp p).2 3 (by decide)))
  have c21835 : v 95 → ¬ v 620 → ¬ v 98 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((r 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106274 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux620.mpr hand)
  have c21836 : v 95 → ¬ v 620 → ¬ v 96 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106274 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux620.mpr hand)
  have c21837 : v 621 → ¬ v 52 → False := by
    intro p deny
    exact deny ((l 51 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr (aux621.mp p).1)
  have c21840 : v 621 → ¬ v 5 → False := by
    intro p deny
    exact deny ((l 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux621.mp p).2 5 (by decide)))
  have c21845 : v 2 → ¬ v 621 → ¬ v 62 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((l 61 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux621.mpr hand)
  have c21846 : v 2 → ¬ v 621 → ¬ v 52 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((l 51 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux621.mpr hand)
  have c21847 : v 2 → ¬ v 621 → ¬ v 21 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((l 20 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux621.mpr hand)
  have c21848 : v 622 → ¬ v 145 → False := by
    intro p deny
    exact deny ((r 51 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr (aux622.mp p).1)
  have c21849 : v 622 → ¬ v 99 → False := by
    intro p deny
    exact deny ((r 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux622.mp p).2 4 (by decide)))
  have c21851 : v 622 → ¬ v 98 → False := by
    intro p deny
    exact deny ((r 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux622.mp p).2 5 (by decide)))
  have c21856 : v 95 → ¬ v 622 → ¬ v 155 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((r 61 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux622.mpr hand)
  have c21857 : v 95 → ¬ v 622 → ¬ v 145 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((r 51 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux622.mpr hand)
  have c21858 : v 95 → ¬ v 622 → ¬ v 114 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((r 20 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux622.mpr hand)
  have c21859 : v 623 → ¬ v 10 → False := by
    intro p deny
    exact deny ((l 9 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux623.mp p).1)
  have c21860 : v 623 → ¬ v 76 → False := by
    intro p deny
    exact deny ((l 75 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux623.mp p).2 0 (by decide)))
  have c21869 : v 9 → ¬ v 623 → ¬ v 10 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
      exact deny ((l 9 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106274 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux623.mpr hand)
  have c21870 : v 624 → ¬ v 103 → False := by
    intro p deny
    exact deny ((r 9 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux624.mp p).1)
  have c21871 : v 624 → ¬ v 169 → False := by
    intro p deny
    exact deny ((r 75 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux624.mp p).2 0 (by decide)))
  have c21873 : v 624 → ¬ v 162 → False := by
    intro p deny
    exact deny ((r 68 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux624.mp p).2 1 (by decide)))
  have c21875 : v 624 → ¬ v 109 → False := by
    intro p deny
    exact deny ((r 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux624.mp p).2 4 (by decide)))
  have c21878 : v 102 → ¬ v 624 → ¬ v 106 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
      exact deny ((r 12 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106274 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux624.mpr hand)
  have c21879 : v 102 → ¬ v 624 → ¬ v 105 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
      exact deny ((r 11 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {0,1,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106274 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux624.mpr hand)
  have c21880 : v 102 → ¬ v 624 → ¬ v 103 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
      exact deny ((r 9 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106274 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux624.mpr hand)
  have c21881 : v 625 → ¬ v 69 → False := by
    intro p deny
    exact deny ((l 68 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr (aux625.mp p).1)
  have c21884 : v 625 → ¬ v 12 → False := by
    intro p deny
    exact deny ((l 11 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr ((aux625.mp p).2 5 (by decide)))
  have c21889 : v 9 → ¬ v 625 → ¬ v 76 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
      exact deny ((l 75 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux625.mpr hand)
  have c21890 : v 9 → ¬ v 625 → ¬ v 69 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
      exact deny ((l 68 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux625.mpr hand)
  have c21891 : v 9 → ¬ v 625 → ¬ v 16 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
      exact deny ((l 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux625.mpr hand)
  have c21892 : v 626 → ¬ v 162 → False := by
    intro p deny
    exact deny ((r 68 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr (aux626.mp p).1)
  have c21893 : v 626 → ¬ v 106 → False := by
    intro p deny
    exact deny ((r 12 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr ((aux626.mp p).2 3 (by decide)))
  have c21895 : v 626 → ¬ v 105 → False := by
    intro p deny
    exact deny ((r 11 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr ((aux626.mp p).2 5 (by decide)))
  have c21900 : v 102 → ¬ v 626 → ¬ v 169 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
      exact deny ((r 75 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux626.mpr hand)
  have c21901 : v 102 → ¬ v 626 → ¬ v 162 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
      exact deny ((r 68 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106274 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux626.mpr hand)
  exact R106274.unsat v (show R106274.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 2 (by decide)⟩, ⟨no 4 (by decide), no 5 (by decide)⟩⟩, ⟨⟨no 8 (by decide), no 9 (by decide)⟩, ⟨no 11 (by decide), no 12 (by decide)⟩⟩⟩, ⟨⟨⟨no 15 (by decide), no 20 (by decide)⟩, ⟨no 51 (by decide), no 61 (by decide)⟩⟩, ⟨⟨no 68 (by decide), no 75 (by decide)⟩, ⟨row453 h.agree rest, row454 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row462 h.agree rest, row468 h.agree rest⟩, ⟨row476 h.agree rest, row544 h.agree rest⟩⟩, ⟨⟨row549 h.agree rest, row550 h.agree rest⟩, ⟨row621 h.agree rest, row622 h.agree rest⟩⟩⟩, ⟨⟨⟨row630 h.agree rest, row642 h.agree rest⟩, ⟨row648 h.agree rest, row736 h.agree rest⟩⟩, ⟨⟨row751 h.agree rest, row752 h.agree rest⟩, ⟨row873 h.agree rest, row874 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row887 h.agree rest, row888 h.agree rest⟩, ⟨row898 h.agree rest, row983 h.agree rest⟩⟩, ⟨⟨row984 h.agree rest, row992 h.agree rest⟩, ⟨row1071 h.agree rest, row1072 h.agree rest⟩⟩⟩, ⟨⟨⟨row1089 h.agree rest, row1090 h.agree rest⟩, ⟨row1096 h.agree rest, row1161 h.agree rest⟩⟩, ⟨⟨row1162 h.agree rest, row1174 h.agree rest⟩, ⟨row1257 h.agree rest lit h.crit h.sep h.cut ha hb, row1258 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row1259 h.agree rest, row1268 h.agree rest⟩, ⟨row1357 h.agree rest, row1358 h.agree rest⟩⟩, ⟨⟨row1427 h.agree rest, row1436 h.agree rest⟩, ⟨row1559 h.agree rest, row1560 h.agree rest⟩⟩⟩, ⟨⟨⟨row1693 h.agree rest, row1694 h.agree rest⟩, ⟨row1789 h.agree rest, row1790 h.agree rest⟩⟩, ⟨⟨row1895 h.agree rest, row1896 h.agree rest⟩, ⟨row1967 h.agree rest, row1968 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2063 h.agree rest lit h.crit h.sep h.cut ha hb, row2064 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row3646 h.agree rest, row3654 h.agree rest⟩⟩, ⟨⟨row3728 h.agree rest, row3746 h.agree rest⟩, ⟨row3828 h.agree rest, row3836 h.agree rest⟩⟩⟩, ⟨⟨⟨row3936 h.agree rest, row3946 h.agree rest⟩, ⟨row4022 h.agree rest, row4034 h.agree rest⟩⟩, ⟨⟨row4130 h.agree rest, row4148 h.agree rest⟩, ⟨row4236 h.agree rest, row4240 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4384 h.agree rest, row4388 h.agree rest⟩, ⟨row4478 h.agree rest lit h.crit h.sep h.cut ha hb, row5308 h.agree rest⟩⟩, ⟨⟨row5396 h.agree rest, row5482 h.agree rest⟩, ⟨row5590 h.agree rest, row5686 h.agree rest⟩⟩⟩, ⟨⟨⟨row5796 h.agree rest, row5894 h.agree rest⟩, ⟨row6042 h.agree rest, row6132 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row7757 h.agree rest, row7845 h.agree rest⟩, ⟨row7941 h.agree rest, row8015 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8159 h.agree rest, row8243 h.agree rest⟩, ⟨row8361 h.agree rest, row8455 h.agree rest⟩⟩, ⟨⟨row8591 h.agree rest lit h.crit h.sep h.cut ha hb, row9328 h.agree rest⟩, ⟨row9412 h.agree rest, row9514 h.agree rest⟩⟩⟩, ⟨⟨⟨row9622 h.agree rest, row9704 h.agree rest⟩, ⟨row9716 h.agree rest, row9798 h.agree rest⟩⟩, ⟨⟨row9816 h.agree rest, row9944 h.agree rest⟩, ⟨row9952 h.agree rest, row10052 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row10060 h.agree rest, row10160 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row10162 h.agree rest, row10244 h.agree rest⟩⟩, ⟨⟨row10312 h.agree rest, row10442 h.agree rest⟩, ⟨row10534 h.agree rest, row10636 h.agree rest⟩⟩⟩, ⟨⟨⟨row10732 h.agree rest, row10854 h.agree rest⟩, ⟨row10952 h.agree rest lit h.crit h.sep h.cut ha hb, row15485 h.agree rest⟩⟩, ⟨⟨row15491 h.agree rest, row15569 h.agree rest⟩, ⟨row15575 h.agree rest, row15633 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row15635 h.agree rest, row15771 h.agree rest⟩, ⟨row15773 h.agree rest, row15849 h.agree rest⟩⟩, ⟨⟨row15851 h.agree rest, row15951 h.agree rest⟩, ⟨row15955 h.agree rest, row16063 h.agree rest⟩⟩⟩, ⟨⟨⟨row16071 h.agree rest, row16197 h.agree rest⟩, ⟨row16205 h.agree rest, row16317 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17873 h.agree rest, row17874 h.agree rest⟩, ⟨row17876 h.agree rest, row17886 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row17965 h.agree rest, row17966 h.agree rest⟩, ⟨row17976 h.agree rest, row17984 h.agree rest⟩⟩, ⟨⟨row18076 h.agree rest, row18079 h.agree rest⟩, ⟨row18080 h.agree rest, row18173 h.agree rest⟩⟩⟩, ⟨⟨⟨row18174 h.agree rest, row18182 h.agree rest⟩, ⟨row18313 h.agree rest, row18314 h.agree rest⟩⟩, ⟨⟨row18318 h.agree rest, row18392 h.agree rest⟩, ⟨row18395 h.agree rest, row18396 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18481 h.agree rest, row18482 h.agree rest⟩, ⟨row18492 h.agree rest, row18494 h.agree rest⟩⟩, ⟨⟨row18567 h.agree rest, row18568 h.agree rest⟩, ⟨row18570 h.agree rest, row18580 h.agree rest⟩⟩⟩, ⟨⟨⟨row18677 h.agree rest lit h.crit h.sep h.cut ha hb, row18678 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row20235 h.agree rest, row20339 h.agree rest⟩⟩, ⟨⟨row20435 h.agree rest, row20539 h.agree rest⟩, ⟨row20677 h.agree rest, row20751 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row20839 h.agree rest, row20843 h.agree rest⟩, ⟨row20847 h.agree rest, row20927 h.agree rest⟩⟩, ⟨⟨row20933 h.agree rest, row20935 h.agree rest⟩, ⟨row21037 h.agree rest lit h.crit h.sep h.cut ha hb, Direct106274.row21799 h aux⟩⟩⟩, ⟨⟨⟨Direct106274.row21801 h aux, Direct106274.row21803 h aux⟩, ⟨Direct106274.row21805 h aux, Direct106274.row21807 h aux⟩⟩, ⟨⟨Direct106274.row21809 h aux, Direct106274.row21811 h aux⟩, ⟨Direct106274.row21813 h aux, c21815⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c21825, c21826⟩, ⟨c21827, c21829⟩⟩, ⟨⟨c21831, c21835⟩, ⟨c21836, c21837⟩⟩⟩, ⟨⟨⟨c21840, c21845⟩, ⟨c21846, c21847⟩⟩, ⟨⟨c21848, c21849⟩, ⟨c21851, c21856⟩⟩⟩⟩, ⟨⟨⟨⟨c21857, c21858⟩, ⟨c21859, c21860⟩⟩, ⟨⟨c21869, c21870⟩, ⟨c21871, c21873⟩⟩⟩, ⟨⟨⟨c21875, c21878⟩, ⟨c21879, c21880⟩⟩, ⟨⟨c21881, c21884⟩, ⟨c21889, c21890⟩⟩⟩⟩⟩, ⟨⟨⟨c21891, c21892⟩, ⟨c21893, c21895⟩⟩, ⟨c21900, c21901⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106274
