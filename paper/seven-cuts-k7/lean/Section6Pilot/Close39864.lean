import Section6Pilot.Attach39864
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndexWithEnd
import Section6Pilot.Batch01
import Section6Pilot.DirectBatch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39864
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39864 Attach39864
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39864 i j = true) : False := by
  have agree : Realizes G t 39864 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39864 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 674 then both t B {0,1,2} (({3,5,6} : Finset V).erase 3) else
    if k = 681 then witness t B {0,1,2} {3,5,6} 5 else
    if k = 682 then witness t B {0,1,2} {3,5,6} 6 else
    if k = 683 then witness t A {3,5,6} {0,1,2} 0 else
    if k = 684 then witness t B {3,5,6} {0,1,2} 0 else
    if k = 694 then both t B {0,1,2} (({4,5,6} : Finset V).erase 4) else
    if k = 701 then witness t B {0,1,2} {4,5,6} 5 else
    if k = 702 then witness t B {0,1,2} {4,5,6} 6 else
    if k = 703 then witness t A {0,4,5} {1,2,6} 6 else
    if k = 704 then witness t B {0,4,5} {1,2,6} 6 else
    if k = 705 then witness t A {1,2,6} {0,4,5} 5 else
    if k = 706 then witness t B {1,2,6} {0,4,5} 5 else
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
  have aux674 : v 674 ↔ both t B {0,1,2} (({3,5,6} : Finset V).erase 3) := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 674 (by decide)]
    rfl
  have aux681 : v 681 ↔ witness t B {0,1,2} {3,5,6} 5 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 681 (by decide)]
    rfl
  have aux682 : v 682 ↔ witness t B {0,1,2} {3,5,6} 6 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 682 (by decide)]
    rfl
  have aux683 : v 683 ↔ witness t A {3,5,6} {0,1,2} 0 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 683 (by decide)]
    rfl
  have aux684 : v 684 ↔ witness t B {3,5,6} {0,1,2} 0 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 684 (by decide)]
    rfl
  have aux694 : v 694 ↔ both t B {0,1,2} (({4,5,6} : Finset V).erase 4) := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 694 (by decide)]
    rfl
  have aux701 : v 701 ↔ witness t B {0,1,2} {4,5,6} 5 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 701 (by decide)]
    rfl
  have aux702 : v 702 ↔ witness t B {0,1,2} {4,5,6} 6 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 702 (by decide)]
    rfl
  have aux703 : v 703 ↔ witness t A {0,4,5} {1,2,6} 6 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 703 (by decide)]
    rfl
  have aux704 : v 704 ↔ witness t B {0,4,5} {1,2,6} 6 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 704 (by decide)]
    rfl
  have aux705 : v 705 ↔ witness t A {1,2,6} {0,4,5} 5 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 705 (by decide)]
    rfl
  have aux706 : v 706 ↔ witness t B {1,2,6} {0,4,5} 5 := by
    unfold v Attach39864.val Selector.valuation
    rw [Membership.selector 706 (by decide)]
    rfl
  have c21475 : v 674 → ¬ v 105 → False := by
    intro p deny
    have mem := aux674.mp p
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((r 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21506 : v 681 → ¬ v 121 → False := by
    intro p deny
    have mem := (aux681.mp p).2 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((r 24 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21514 : v 682 → ¬ v 121 → False := by
    intro p deny
    have mem := (aux682.mp p).2 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((r 24 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21519 : v 97 → ¬ v 674 → ¬ v 681 → ¬ v 682 → ¬ v 105 → False := by
    intro p na674 na681 na682 deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 3 (by decide)
      rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
      exact deny ((r 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39864 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 39864 4 u ≠ true) → j = 3 := by decide +kernel
      rw [only_end j hj edge none] at bnd
      exact na674 (aux674.mpr bnd)
    · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39864 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
      rcases only_ord j hj nonadj with rfl|rfl
      · exact na681 (aux681.mpr hand)
      · exact na682 (aux682.mpr hand)
  have c21522 : v 683 → ¬ v 52 → False := by
    intro p deny
    have mem := (aux683.mp p).1
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((l 51 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21523 : v 683 → ¬ v 9 → False := by
    intro p deny
    have mem := (aux683.mp p).2 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((l 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21530 : v 1 → ¬ v 683 → ¬ v 52 → False := by
    intro p na683 deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
      exact deny ((l 51 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 4 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j ≠ true → j = 0 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na683 (aux683.mpr hand)
  have c21531 : v 1 → ¬ v 683 → ¬ v 25 → False := by
    intro p na683 deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
      exact deny ((l 24 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 4 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j ≠ true → j = 0 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na683 (aux683.mpr hand)
  have c21532 : v 1 → ¬ v 683 → ¬ v 12 → False := by
    intro p na683 deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 2 (by decide)
      rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
      exact deny ((l 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 4 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j ≠ true → j = 0 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na683 (aux683.mpr hand)
  have c21533 : v 684 → ¬ v 148 → False := by
    intro p deny
    have mem := (aux684.mp p).1
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((r 51 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21534 : v 684 → ¬ v 105 → False := by
    intro p deny
    have mem := (aux684.mp p).2 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((r 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21541 : v 97 → ¬ v 684 → ¬ v 148 → False := by
    intro p na684 deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
      exact deny ((r 51 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 4 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j ≠ true → j = 0 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na684 (aux684.mpr hand)
  have c21542 : v 97 → ¬ v 684 → ¬ v 121 → False := by
    intro p na684 deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
      exact deny ((r 24 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 4 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j ≠ true → j = 0 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na684 (aux684.mpr hand)
  have c21543 : v 97 → ¬ v 684 → ¬ v 108 → False := by
    intro p na684 deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 2 (by decide)
      rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
      exact deny ((r 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 4 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 4 j ≠ true → j = 0 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na684 (aux684.mpr hand)
  have c21591 : v 694 → ¬ v 105 → False := by
    intro p deny
    have mem := aux694.mp p
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((r 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21620 : v 701 → ¬ v 153 → False := by
    intro p deny
    have mem := (aux701.mp p).2 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((r 56 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21622 : v 701 → ¬ v 126 → False := by
    intro p deny
    have mem := (aux701.mp p).2 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((r 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21624 : v 701 → ¬ v 113 → False := by
    intro p deny
    have mem := (aux701.mp p).2 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((r 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21628 : v 702 → ¬ v 153 → False := by
    intro p deny
    have mem := (aux702.mp p).2 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((r 56 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21630 : v 702 → ¬ v 126 → False := by
    intro p deny
    have mem := (aux702.mp p).2 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((r 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21632 : v 702 → ¬ v 113 → False := by
    intro p deny
    have mem := (aux702.mp p).2 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((r 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21635 : v 101 → ¬ v 694 → ¬ v 701 → ¬ v 702 → ¬ v 105 → False := by
    intro p na694 na701 na702 deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((r 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39864 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 39864 3 u ≠ true) → j = 4 := by decide +kernel
      rw [only_end j hj edge none] at bnd
      exact na694 (aux694.mpr bnd)
    · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39864 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
      rcases only_ord j hj nonadj with rfl|rfl
      · exact na701 (aux701.mpr hand)
      · exact na702 (aux702.mpr hand)
  have c21638 : v 5 → ¬ v 57 → False := by
    intro p deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
      exact deny ((l 56 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true) j hj)
  have c21639 : v 5 → ¬ v 30 → False := by
    intro p deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
      exact deny ((l 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true) j hj)
  have c21640 : v 5 → ¬ v 17 → False := by
    intro p deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 2 (by decide)
      rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
      exact deny ((l 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true) j hj)
  have c21641 : v 101 → ¬ v 153 → False := by
    intro p deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
      exact deny ((r 56 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true) j hj)
  have c21642 : v 101 → ¬ v 126 → False := by
    intro p deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
      exact deny ((r 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true) j hj)
  have c21643 : v 101 → ¬ v 113 → False := by
    intro p deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 2 (by decide)
      rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
      exact deny ((r 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39864 3 j = true) j hj)
  have c21644 : v 703 → ¬ v 39 → False := by
    intro p deny
    have mem := (aux703.mp p).1
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((l 38 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21647 : v 703 → ¬ v 47 → False := by
    intro p deny
    have mem := (aux703.mp p).2 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((l 46 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21652 : v 37 → ¬ v 703 → ¬ v 65 → False := by
    intro p na703 deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 36 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 1 (by decide)
      rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
      exact deny ((l 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j ≠ true → j = 6 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na703 (aux703.mpr hand)
  have c21653 : v 37 → ¬ v 703 → ¬ v 64 → False := by
    intro p na703 deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 36 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 2 (by decide)
      rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
      exact deny ((l 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j ≠ true → j = 6 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na703 (aux703.mpr hand)
  have c21654 : v 37 → ¬ v 703 → ¬ v 39 → False := by
    intro p na703 deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 36 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 6 (by decide)
      rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
      exact deny ((l 38 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j ≠ true → j = 6 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na703 (aux703.mpr hand)
  have c21655 : v 704 → ¬ v 135 → False := by
    intro p deny
    have mem := (aux704.mp p).1
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((r 38 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21656 : v 704 → ¬ v 151 → False := by
    intro p deny
    have mem := (aux704.mp p).2 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((r 54 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21658 : v 704 → ¬ v 143 → False := by
    intro p deny
    have mem := (aux704.mp p).2 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((r 46 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21660 : v 704 → ¬ v 139 → False := by
    intro p deny
    have mem := (aux704.mp p).2 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((r 42 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21663 : v 133 → ¬ v 704 → ¬ v 161 → False := by
    intro p na704 deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 36 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 1 (by decide)
      rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
      exact deny ((r 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j ≠ true → j = 6 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na704 (aux704.mpr hand)
  have c21664 : v 133 → ¬ v 704 → ¬ v 160 → False := by
    intro p na704 deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 36 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 2 (by decide)
      rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
      exact deny ((r 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39864 3 j ≠ true → j = 6 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na704 (aux704.mpr hand)
  have c21666 : v 705 → ¬ v 43 → False := by
    intro p deny
    have mem := (aux705.mp p).1
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((l 42 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21667 : v 705 → ¬ v 65 → False := by
    intro p deny
    have mem := (aux705.mp p).2 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((l 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21669 : v 705 → ¬ v 64 → False := by
    intro p deny
    have mem := (aux705.mp p).2 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((l 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21674 : v 37 → ¬ v 705 → ¬ v 55 → False := by
    intro p na705 deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 36 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((l 54 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {1,2,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39864 3 j ≠ true → j = 5 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na705 (aux705.mpr hand)
  have c21675 : v 37 → ¬ v 705 → ¬ v 47 → False := by
    intro p na705 deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 36 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 4 (by decide)
      rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
      exact deny ((l 46 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39864 3 j ≠ true → j = 5 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na705 (aux705.mpr hand)
  have c21676 : v 37 → ¬ v 705 → ¬ v 43 → False := by
    intro p na705 deny
    rcases RevIndex.splitWithEnd agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((l 36 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((l 42 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39864 3 j ≠ true → j = 5 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na705 (aux705.mpr hand)
  have c21677 : v 706 → ¬ v 139 → False := by
    intro p deny
    have mem := (aux706.mp p).1
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((r 42 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21678 : v 706 → ¬ v 161 → False := by
    intro p deny
    have mem := (aux706.mp p).2 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((r 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21680 : v 706 → ¬ v 160 → False := by
    intro p deny
    have mem := (aux706.mp p).2 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((r 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  have c21686 : v 133 → ¬ v 706 → ¬ v 143 → False := by
    intro p na706 deny
    rcases RevIndex.splitWithEnd agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((r 36 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
    · have mem := all 4 (by decide)
      rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
      exact deny ((r 46 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39864 3 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39864 3 u = true := by decide +kernel
      obtain ⟨w,hw,he⟩ := no_end j hj edge
      exact none w hw he
    · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39864 3 j ≠ true → j = 5 := by decide +kernel
      rw [only_ord j hj nonadj] at hand
      exact na706 (aux706.mpr hand)
  exact R39864.unsat v (show R39864.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 4 (by decide)⟩, ⟨no 8 (by decide), no 11 (by decide)⟩⟩, ⟨⟨no 16 (by decide), no 21 (by decide)⟩, ⟨no 24 (by decide), no 29 (by decide)⟩⟩⟩, ⟨⟨⟨no 34 (by decide), no 36 (by decide)⟩, ⟨no 38 (by decide), no 42 (by decide)⟩⟩, ⟨⟨no 46 (by decide), no 51 (by decide)⟩, ⟨no 54 (by decide), no 56 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 63 (by decide), no 64 (by decide)⟩, ⟨no 76 (by decide), no 77 (by decide)⟩⟩, ⟨⟨row450 h.agree rest, row451 h.agree rest⟩, ⟨row452 h.agree rest, row453 h.agree rest⟩⟩⟩, ⟨⟨⟨row454 h.agree rest, row455 h.agree rest⟩, ⟨row457 h.agree rest, row462 h.agree rest⟩⟩, ⟨⟨row534 h.agree rest, row535 h.agree rest⟩, ⟨row536 h.agree rest, row537 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row538 h.agree rest, row539 h.agree rest⟩, ⟨row550 h.agree rest, row551 h.agree rest⟩⟩, ⟨⟨row624 h.agree rest, row625 h.agree rest⟩, ⟨row626 h.agree rest, row627 h.agree rest⟩⟩⟩, ⟨⟨⟨row628 h.agree rest, row629 h.agree rest⟩, ⟨row640 h.agree rest, row714 h.agree rest⟩⟩, ⟨⟨row717 h.agree rest, row720 h.agree rest⟩, ⟨row721 h.agree rest, row722 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row723 h.agree rest, row734 h.agree rest⟩, ⟨row735 h.agree rest, row816 h.agree rest⟩⟩, ⟨⟨row817 h.agree rest, row818 h.agree rest⟩, ⟨row819 h.agree rest, row820 h.agree rest⟩⟩⟩, ⟨⟨⟨row821 h.agree rest, row823 h.agree rest⟩, ⟨row824 h.agree rest, row825 h.agree rest⟩⟩, ⟨⟨row827 h.agree rest, row829 h.agree rest⟩, ⟨row830 h.agree rest, row831 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row833 h.agree rest, row835 h.agree rest⟩, ⟨row970 h.agree rest, row971 h.agree rest⟩⟩, ⟨⟨row972 h.agree rest, row973 h.agree rest⟩, ⟨row974 h.agree rest, row975 h.agree rest⟩⟩⟩, ⟨⟨⟨row976 h.agree rest, row977 h.agree rest⟩, ⟨row986 h.agree rest, row987 h.agree rest⟩⟩, ⟨⟨row1072 h.agree rest, row1073 h.agree rest⟩, ⟨row1074 h.agree rest, row1075 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1077 h.agree rest, row1078 h.agree rest⟩, ⟨row1079 h.agree rest, row1088 h.agree rest⟩⟩, ⟨⟨row1089 h.agree rest, row1174 h.agree rest⟩, ⟨row1177 h.agree rest, row1180 h.agree rest⟩⟩⟩, ⟨⟨⟨row1181 h.agree rest, row1182 h.agree rest⟩, ⟨row1183 h.agree rest, row1192 h.agree rest⟩⟩, ⟨⟨row1193 h.agree rest, row1264 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row1265 h.agree rest lit h.crit h.sep h.cut ha hb, row1266 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1270 h.agree rest, row1271 h.agree rest⟩, ⟨row1280 h.agree rest, row1358 h.agree rest⟩⟩, ⟨⟨row1359 h.agree rest, row1360 h.agree rest⟩, ⟨row1454 h.agree rest, row1455 h.agree rest⟩⟩⟩, ⟨⟨⟨row1456 h.agree rest, row1457 h.agree rest⟩, ⟨row1556 h.agree rest, row1557 h.agree rest⟩⟩, ⟨⟨row1558 h.agree rest, row1559 h.agree rest⟩, ⟨row1666 h.agree rest, row1672 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1673 h.agree rest, row1676 h.agree rest⟩, ⟨row1677 h.agree rest, row1678 h.agree rest⟩⟩, ⟨⟨row1679 h.agree rest, row1804 h.agree rest⟩, ⟨row1805 h.agree rest, row1898 h.agree rest⟩⟩⟩, ⟨⟨⟨row1899 h.agree rest, row1900 h.agree rest⟩, ⟨row1901 h.agree rest, row1992 h.agree rest⟩⟩, ⟨⟨row1993 h.agree rest, row1998 h.agree rest⟩, ⟨row1999 h.agree rest, row2002 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2003 h.agree rest, row2068 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row2069 h.agree rest lit h.crit h.sep h.cut ha hb, row4421 h.agree rest⟩⟩, ⟨⟨row4491 h.agree rest, row4613 h.agree rest⟩, ⟨row4683 h.agree rest, row4789 h.agree rest⟩⟩⟩, ⟨⟨⟨row4879 h.agree rest, row4997 h.agree rest⟩, ⟨row5139 h.agree rest, row5243 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row7522 h.agree rest, row7523 h.agree rest⟩, ⟨row7527 h.agree rest, row7528 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row7529 h.agree rest, row7530 h.agree rest⟩, ⟨row7531 h.agree rest, row7532 h.agree rest⟩⟩, ⟨⟨row7535 h.agree rest, row7612 h.agree rest⟩, ⟨row7613 h.agree rest, row7614 h.agree rest⟩⟩⟩, ⟨⟨⟨row7617 h.agree rest, row7618 h.agree rest⟩, ⟨row7619 h.agree rest, row7621 h.agree rest⟩⟩, ⟨⟨row7622 h.agree rest, row7625 h.agree rest⟩, ⟨row7718 h.agree rest, row7719 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7722 h.agree rest, row7723 h.agree rest⟩, ⟨row7724 h.agree rest, row7725 h.agree rest⟩⟩, ⟨⟨row7806 h.agree rest, row7807 h.agree rest⟩, ⟨row7808 h.agree rest, row7809 h.agree rest⟩⟩⟩, ⟨⟨⟨row7810 h.agree rest, row7811 h.agree rest⟩, ⟨row7888 h.agree rest, row7889 h.agree rest⟩⟩, ⟨⟨row7896 h.agree rest, row7897 h.agree rest⟩, ⟨row7898 h.agree rest, row7899 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row7966 h.agree rest, row7967 h.agree rest⟩, ⟨row7970 h.agree rest, row7971 h.agree rest⟩⟩, ⟨⟨row7976 h.agree rest, row7977 h.agree rest⟩, ⟨row7984 h.agree rest, row8004 h.agree rest⟩⟩⟩, ⟨⟨⟨row8005 h.agree rest, row8080 h.agree rest⟩, ⟨row8081 h.agree rest, row8083 h.agree rest⟩⟩, ⟨⟨row8084 h.agree rest, row8085 h.agree rest⟩, ⟨row8102 h.agree rest, row8103 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8160 h.agree rest, row8164 h.agree rest⟩, ⟨row8165 h.agree rest, row8169 h.agree rest⟩⟩, ⟨⟨row8172 h.agree rest, row8174 h.agree rest⟩, ⟨row8175 h.agree rest, row8176 h.agree rest⟩⟩⟩, ⟨⟨⟨row8200 h.agree rest, row8201 h.agree rest⟩, ⟨row8276 h.agree rest lit h.crit h.sep h.cut ha hb, row8277 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨Direct39864.row21416 h aux, Direct39864.row21418 h aux⟩, ⟨Direct39864.row21420 h aux, Direct39864.row21422 h aux⟩⟩⟩⟩, ⟨⟨⟨⟨c21475, c21506⟩, ⟨c21514, c21519⟩⟩, ⟨⟨c21522, c21523⟩, ⟨c21530, c21531⟩⟩⟩, ⟨⟨⟨c21532, c21533⟩, ⟨c21534, c21541⟩⟩, ⟨⟨c21542, c21543⟩, ⟨c21591, c21620⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c21622, c21624⟩, ⟨c21628, c21630⟩⟩, ⟨⟨c21632, c21635⟩, ⟨c21638, c21639⟩⟩⟩, ⟨⟨⟨c21640, c21641⟩, ⟨c21642, c21643⟩⟩, ⟨⟨c21644, c21647⟩, ⟨c21652, c21653⟩⟩⟩⟩, ⟨⟨⟨⟨c21654, c21655⟩, ⟨c21656, c21658⟩⟩, ⟨⟨c21660, c21663⟩, ⟨c21664, c21666⟩⟩⟩, ⟨⟨⟨c21667, c21669⟩, ⟨c21674, c21675⟩⟩, ⟨⟨c21676, c21677⟩, ⟨c21678, c21680⟩⟩⟩⟩⟩⟩⟩⟩, c21686⟩)
#print axioms exclude
end Section6Pilot.Assemble39864
