import Section6Pilot.Attach39572
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch01
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39572
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39572 Attach39572
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39572 i j = true) : False := by
  have agree : Realizes G t 39572 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39572 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 713 then witness t A {0,2,3} {4,5,6} 6 else
    if k = 714 then witness t B {0,2,3} {4,5,6} 6 else
    if k = 715 then witness t A {4,5,6} {0,2,3} 0 else
    if k = 716 then witness t B {4,5,6} {0,2,3} 0 else
    if k = 717 then witness t A {0,2,4} {3,5,6} 6 else
    if k = 718 then witness t B {0,2,4} {3,5,6} 6 else
    if k = 719 then witness t A {3,5,6} {0,2,4} 0 else
    if k = 720 then witness t B {3,5,6} {0,2,4} 0 else
    if k = 723 then witness t A {2,4,6} {0,3,5} 0 else
    if k = 724 then witness t B {2,4,6} {0,3,5} 0 else
    if k = 727 then witness t A {2,3,6} {0,4,5} 0 else
    if k = 728 then witness t B {2,3,6} {0,4,5} 0 else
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
  have aux713 : v 713 ↔ witness t A {0,2,3} {4,5,6} 6 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 713 (by decide)]
    rfl
  have aux714 : v 714 ↔ witness t B {0,2,3} {4,5,6} 6 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 714 (by decide)]
    rfl
  have aux715 : v 715 ↔ witness t A {4,5,6} {0,2,3} 0 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 715 (by decide)]
    rfl
  have aux716 : v 716 ↔ witness t B {4,5,6} {0,2,3} 0 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 716 (by decide)]
    rfl
  have aux717 : v 717 ↔ witness t A {0,2,4} {3,5,6} 6 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 717 (by decide)]
    rfl
  have aux718 : v 718 ↔ witness t B {0,2,4} {3,5,6} 6 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 718 (by decide)]
    rfl
  have aux719 : v 719 ↔ witness t A {3,5,6} {0,2,4} 0 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 719 (by decide)]
    rfl
  have aux720 : v 720 ↔ witness t B {3,5,6} {0,2,4} 0 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 720 (by decide)]
    rfl
  have aux723 : v 723 ↔ witness t A {2,4,6} {0,3,5} 0 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 723 (by decide)]
    rfl
  have aux724 : v 724 ↔ witness t B {2,4,6} {0,3,5} 0 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 724 (by decide)]
    rfl
  have aux727 : v 727 ↔ witness t A {2,3,6} {0,4,5} 0 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 727 (by decide)]
    rfl
  have aux728 : v 728 ↔ witness t B {2,3,6} {0,4,5} 0 := by
    unfold v Attach39572.val Selector.valuation
    rw [Membership.selector 728 (by decide)]
    rfl
  have c29850 : v 713 → ¬ v 30 → False := by
    intro p deny
    exact deny ((l 29 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux713.mp p).1)
  have c29860 : v 29 → ¬ v 713 → ¬ v 30 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 28 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 29 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39572 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux713.mpr hand)
  have c29861 : v 714 → ¬ v 170 → False := by
    intro p deny
    exact deny ((r 29 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux714.mp p).1)
  have c29862 : v 714 → ¬ v 228 → False := by
    intro p deny
    exact deny ((r 87 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux714.mp p).2 0 (by decide)))
  have c29864 : v 714 → ¬ v 208 → False := by
    intro p deny
    exact deny ((r 67 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux714.mp p).2 2 (by decide)))
  have c29866 : v 714 → ¬ v 188 → False := by
    intro p deny
    exact deny ((r 47 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux714.mp p).2 3 (by decide)))
  have c29871 : v 169 → ¬ v 714 → ¬ v 170 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 28 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((r 29 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39572 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux714.mpr hand)
  have c29872 : v 715 → ¬ v 88 → False := by
    intro p deny
    exact deny ((l 87 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux715.mp p).1)
  have c29880 : v 29 → ¬ v 715 → ¬ v 88 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 28 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
      exact deny ((l 87 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux715.mpr hand)
  have c29883 : v 716 → ¬ v 228 → False := by
    intro p deny
    exact deny ((r 87 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux716.mp p).1)
  have c29884 : v 716 → ¬ v 173 → False := by
    intro p deny
    exact deny ((r 32 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr ((aux716.mp p).2 4 (by decide)))
  have c29886 : v 716 → ¬ v 172 → False := by
    intro p deny
    exact deny ((r 31 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {4,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr ((aux716.mp p).2 5 (by decide)))
  have c29891 : v 169 → ¬ v 716 → ¬ v 228 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 28 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
      exact deny ((r 87 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux716.mpr hand)
  have c29894 : v 717 → ¬ v 37 → False := by
    intro p deny
    exact deny ((l 36 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux717.mp p).1)
  have c29895 : v 717 → ¬ v 114 → False := by
    intro p deny
    exact deny ((l 113 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux717.mp p).2 0 (by decide)))
  have c29897 : v 717 → ¬ v 101 → False := by
    intro p deny
    exact deny ((l 100 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux717.mp p).2 2 (by decide)))
  have c29899 : v 717 → ¬ v 43 → False := by
    intro p deny
    exact deny ((l 42 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux717.mp p).2 4 (by decide)))
  have c29902 : v 36 → ¬ v 717 → ¬ v 40 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 35 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
      exact deny ((l 39 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {0,2,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39572 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux717.mpr hand)
  have c29903 : v 36 → ¬ v 717 → ¬ v 39 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 35 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
      exact deny ((l 38 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39572 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux717.mpr hand)
  have c29904 : v 36 → ¬ v 717 → ¬ v 37 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 35 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
      exact deny ((l 36 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39572 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux717.mpr hand)
  have c29905 : v 718 → ¬ v 177 → False := by
    intro p deny
    exact deny ((r 36 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux718.mp p).1)
  have c29906 : v 718 → ¬ v 254 → False := by
    intro p deny
    exact deny ((r 113 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux718.mp p).2 0 (by decide)))
  have c29908 : v 718 → ¬ v 241 → False := by
    intro p deny
    exact deny ((r 100 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux718.mp p).2 2 (by decide)))
  have c29910 : v 718 → ¬ v 183 → False := by
    intro p deny
    exact deny ((r 42 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux718.mp p).2 4 (by decide)))
  have c29914 : v 176 → ¬ v 718 → ¬ v 179 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 35 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
      exact deny ((r 38 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39572 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux718.mpr hand)
  have c29916 : v 719 → ¬ v 114 → False := by
    intro p deny
    exact deny ((l 113 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr (aux719.mp p).1)
  have c29924 : v 36 → ¬ v 719 → ¬ v 114 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 35 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
      exact deny ((l 113 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux719.mpr hand)
  have c29926 : v 36 → ¬ v 719 → ¬ v 43 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 35 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
      exact deny ((l 42 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux719.mpr hand)
  have c29927 : v 720 → ¬ v 254 → False := by
    intro p deny
    exact deny ((r 113 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr (aux720.mp p).1)
  have c29928 : v 720 → ¬ v 180 → False := by
    intro p deny
    exact deny ((r 39 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr ((aux720.mp p).2 3 (by decide)))
  have c29930 : v 720 → ¬ v 179 → False := by
    intro p deny
    exact deny ((r 38 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr ((aux720.mp p).2 5 (by decide)))
  have c29937 : v 176 → ¬ v 720 → ¬ v 183 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 35 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
      exact deny ((r 42 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux720.mpr hand)
  have c29960 : v 723 → ¬ v 113 → False := by
    intro p deny
    exact deny ((l 112 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux723.mp p).1)
  have c29961 : v 723 → ¬ v 64 → False := by
    intro p deny
    exact deny ((l 63 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux723.mp p).2 2 (by decide)))
  have c29963 : v 723 → ¬ v 63 → False := by
    intro p deny
    exact deny ((l 62 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux723.mp p).2 4 (by decide)))
  have c29968 : v 56 → ¬ v 723 → ¬ v 113 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 55 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
      exact deny ((l 112 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux723.mpr hand)
  have c29969 : v 56 → ¬ v 723 → ¬ v 109 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 55 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
      exact deny ((l 108 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux723.mpr hand)
  have c29970 : v 56 → ¬ v 723 → ¬ v 59 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 55 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
      exact deny ((l 58 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux723.mpr hand)
  have c29971 : v 724 → ¬ v 253 → False := by
    intro p deny
    exact deny ((r 112 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux724.mp p).1)
  have c29972 : v 724 → ¬ v 204 → False := by
    intro p deny
    exact deny ((r 63 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux724.mp p).2 2 (by decide)))
  have c29974 : v 724 → ¬ v 203 → False := by
    intro p deny
    exact deny ((r 62 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux724.mp p).2 4 (by decide)))
  have c29979 : v 196 → ¬ v 724 → ¬ v 253 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 55 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
      exact deny ((r 112 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux724.mpr hand)
  have c29981 : v 196 → ¬ v 724 → ¬ v 199 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 55 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
      exact deny ((r 58 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux724.mpr hand)
  have c30004 : v 727 → ¬ v 87 → False := by
    intro p deny
    exact deny ((l 86 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux727.mp p).1)
  have c30012 : v 76 → ¬ v 727 → ¬ v 87 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 75 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((l 86 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux727.mpr hand)
  have c30015 : v 728 → ¬ v 227 → False := by
    intro p deny
    exact deny ((r 86 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux728.mp p).1)
  have c30016 : v 728 → ¬ v 237 → False := by
    intro p deny
    exact deny ((r 96 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux728.mp p).2 2 (by decide)))
  have c30018 : v 728 → ¬ v 236 → False := by
    intro p deny
    exact deny ((r 95 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux728.mp p).2 3 (by decide)))
  have c30023 : v 216 → ¬ v 728 → ¬ v 227 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 75 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((r 86 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39572 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux728.mpr hand)
  exact R39572.unsat v (show R39572.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 28 (by decide), no 29 (by decide)⟩, ⟨no 31 (by decide), no 32 (by decide)⟩⟩, ⟨⟨no 35 (by decide), no 36 (by decide)⟩, ⟨no 38 (by decide), no 39 (by decide)⟩⟩⟩, ⟨⟨⟨no 42 (by decide), no 47 (by decide)⟩, ⟨no 55 (by decide), no 58 (by decide)⟩⟩, ⟨⟨no 62 (by decide), no 63 (by decide)⟩, ⟨no 67 (by decide), no 75 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 86 (by decide), no 87 (by decide)⟩, ⟨no 95 (by decide), no 96 (by decide)⟩⟩, ⟨⟨no 100 (by decide), no 108 (by decide)⟩, ⟨no 112 (by decide), no 113 (by decide)⟩⟩⟩, ⟨⟨⟨row665 h.agree rest, row677 h.agree rest⟩, ⟨row691 h.agree rest, row781 h.agree rest⟩⟩, ⟨⟨row799 h.agree rest, row821 h.agree rest⟩, ⟨row921 h.agree rest, row937 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row943 h.agree rest, row1071 h.agree rest⟩, ⟨row1087 h.agree rest, row1095 h.agree rest⟩⟩, ⟨⟨row1209 h.agree rest, row1215 h.agree rest⟩, ⟨row1225 h.agree rest, row1231 h.agree rest⟩⟩⟩, ⟨⟨⟨row1359 h.agree rest, row1365 h.agree rest⟩, ⟨row1375 h.agree rest, row1383 h.agree rest⟩⟩, ⟨⟨row1497 h.agree rest, row1505 h.agree rest⟩, ⟨row1527 h.agree rest, row1545 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1687 h.agree rest, row1695 h.agree rest⟩, ⟨row1711 h.agree rest, row1721 h.agree rest⟩⟩, ⟨⟨row1815 h.agree rest lit h.crit h.sep h.cut ha hb, row1822 h.agree rest⟩, ⟨row1823 h.agree rest, row1825 h.agree rest⟩⟩⟩, ⟨⟨⟨row1852 h.agree rest, row1853 h.agree rest⟩, ⟨row1938 h.agree rest, row1939 h.agree rest⟩⟩, ⟨⟨row1941 h.agree rest, row1984 h.agree rest⟩, ⟨row1985 h.agree rest, row2080 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2086 h.agree rest, row2095 h.agree rest⟩, ⟨row2103 h.agree rest, row2230 h.agree rest⟩⟩, ⟨⟨row2236 h.agree rest, row2243 h.agree rest⟩, ⟨row2253 h.agree rest, row2384 h.agree rest⟩⟩⟩, ⟨⟨⟨row2385 h.agree rest, row2390 h.agree rest⟩, ⟨row2391 h.agree rest, row2534 h.agree rest⟩⟩, ⟨⟨row2535 h.agree rest, row2542 h.agree rest⟩, ⟨row2543 h.agree rest, row2656 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2657 h.agree rest, row2662 h.agree rest⟩, ⟨row2663 h.agree rest, row2664 h.agree rest⟩⟩, ⟨⟨row2709 h.agree rest, row2846 h.agree rest⟩, ⟨row2847 h.agree rest, row2852 h.agree rest⟩⟩⟩, ⟨⟨⟨row2853 h.agree rest, row2854 h.agree rest⟩, ⟨row2883 h.agree rest, row2974 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2975 h.agree rest lit h.crit h.sep h.cut ha hb, row4036 h.agree rest⟩, ⟨row4038 h.agree rest, row4040 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4074 h.agree rest, row4075 h.agree rest⟩, ⟨row4152 h.agree rest, row4154 h.agree rest⟩⟩, ⟨⟨row4156 h.agree rest, row4206 h.agree rest⟩, ⟨row4207 h.agree rest, row4314 h.agree rest⟩⟩⟩, ⟨⟨⟨row4315 h.agree rest, row4326 h.agree rest⟩, ⟨row4462 h.agree rest, row4463 h.agree rest⟩⟩, ⟨⟨row4476 h.agree rest, row4588 h.agree rest⟩, ⟨row4604 h.agree rest, row4605 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4610 h.agree rest, row4738 h.agree rest⟩, ⟨row4756 h.agree rest, row4757 h.agree rest⟩⟩, ⟨⟨row4762 h.agree rest, row4876 h.agree rest⟩, ⟨row4878 h.agree rest, row4881 h.agree rest⟩⟩⟩, ⟨⟨⟨row4930 h.agree rest, row5066 h.agree rest⟩, ⟨row5068 h.agree rest, row5071 h.agree rest⟩⟩, ⟨⟨row5104 h.agree rest, row5194 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row5195 h.agree rest lit h.crit h.sep h.cut ha hb, row6269 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6295 h.agree rest, row6387 h.agree rest⟩, ⟨row6425 h.agree rest, row6521 h.agree rest⟩⟩, ⟨⟨row6535 h.agree rest, row6671 h.agree rest⟩, ⟨row6683 h.agree rest, row6815 h.agree rest⟩⟩⟩, ⟨⟨⟨row6823 h.agree rest, row6965 h.agree rest⟩, ⟨row6971 h.agree rest, row7101 h.agree rest⟩⟩, ⟨⟨row7117 h.agree rest, row7291 h.agree rest⟩, ⟨row7303 h.agree rest, row7415 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row10715 h.agree rest, row10716 h.agree rest⟩, ⟨row10829 h.agree rest, row10830 h.agree rest⟩⟩, ⟨⟨row10933 h.agree rest, row10934 h.agree rest⟩, ⟨row11103 h.agree rest, row11104 h.agree rest⟩⟩⟩, ⟨⟨⟨row11236 h.agree rest, row11237 h.agree rest⟩, ⟨row11382 h.agree rest, row11383 h.agree rest⟩⟩, ⟨⟨row11541 h.agree rest, row11584 h.agree rest⟩, ⟨row11711 h.agree rest, row11752 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11856 h.agree rest lit h.crit h.sep h.cut ha hb, row11857 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row23372 h.agree rest, row23500 h.agree rest⟩⟩, ⟨⟨row23644 h.agree rest, row23820 h.agree rest⟩, ⟨row24002 h.agree rest, row24114 h.agree rest⟩⟩⟩, ⟨⟨⟨row24254 h.agree rest, row24382 h.agree rest⟩, ⟨row24524 h.agree rest lit h.crit h.sep h.cut ha hb, Direct39572.row29818 h aux⟩⟩, ⟨⟨Direct39572.row29822 h aux, Direct39572.row29826 h aux⟩, ⟨Direct39572.row29828 h aux, Direct39572.row29830 h aux⟩⟩⟩⟩, ⟨⟨⟨⟨Direct39572.row29832 h aux, Direct39572.row29834 h aux⟩, ⟨Direct39572.row29840 h aux, c29850⟩⟩, ⟨⟨c29860, c29861⟩, ⟨c29862, c29864⟩⟩⟩, ⟨⟨⟨c29866, c29871⟩, ⟨c29872, c29880⟩⟩, ⟨⟨c29883, c29884⟩, ⟨c29886, c29891⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c29894, c29895⟩, ⟨c29897, c29899⟩⟩, ⟨⟨c29902, c29903⟩, ⟨c29904, c29905⟩⟩⟩, ⟨⟨⟨c29906, c29908⟩, ⟨c29910, c29914⟩⟩, ⟨⟨c29916, c29924⟩, ⟨c29926, c29927⟩⟩⟩⟩, ⟨⟨⟨⟨c29928, c29930⟩, ⟨c29937, c29960⟩⟩, ⟨⟨c29961, c29963⟩, ⟨c29968, c29969⟩⟩⟩, ⟨⟨⟨c29970, c29971⟩, ⟨c29972, c29974⟩⟩, ⟨⟨c29979, c29981⟩, ⟨c30004, c30012⟩⟩⟩⟩⟩, ⟨⟨c30015, c30016⟩, ⟨c30018, c30023⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39572
