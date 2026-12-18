import Section6Pilot.Attach104176
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch06
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104176
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104176 Attach104176 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 695 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 698 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 701 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 702 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3
  | 703 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5
  | 704 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 707 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 708 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3
  | 709 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6
  | 710 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 711 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4
  | 712 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5
  | 713 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 714 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3
  | 715 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6
  | 716 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 717 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4
  | 718 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5
  | 719 => endFull t A B {0,1,2} {3,5,6} 4 3
  | 726 => ordFull t A {0,1,2} {3,5,6} 4 5
  | 727 => ordFull t A {0,1,2} {3,5,6} 4 6
  | 728 => endFull t B A {0,1,2} {3,5,6} 4 3
  | 735 => ordFull t B {0,1,2} {3,5,6} 4 5
  | 736 => ordFull t B {0,1,2} {3,5,6} 4 6
  | 737 => ordFull t A {3,5,6} {0,1,2} 4 2
  | 738 => ordFull t B {3,5,6} {0,1,2} 4 2
  | 739 => endFull t A B {0,1,2} {4,5,6} 3 4
  | 746 => ordFull t A {0,1,2} {4,5,6} 3 5
  | 747 => ordFull t A {0,1,2} {4,5,6} 3 6
  | 757 => ordFull t A {4,5,6} {0,1,2} 3 0
  | 758 => ordFull t B {4,5,6} {0,1,2} 3 0
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104176.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104176.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104176.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104176.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupTriple (ws := ws) hi w hw X P Z ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupTriple (ws := ws) hi w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (w : Word) (P : Partition) (hi : i < ps.length)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ P ∈ (if rev then family G t B else family G t A) :=
  RawIndex.literalWord rev i w P hi hw eq

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (ps.length + k + 1) :=
  (Membership.right k hk).mpr hm

private theorem aux695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 695 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 695 (by decide)]
  rfl

private theorem aux698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 698 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 698 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

private theorem aux704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 704 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 704 (by decide)]
  rfl

private theorem aux707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 707 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 707 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 712 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 712 (by decide)]
  rfl

private theorem aux713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 713 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 713 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 718 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 718 (by decide)]
  rfl

private theorem aux719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 719 ↔ endFull t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 719 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ ordFull t A {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 727 ↔ ordFull t A {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 727 (by decide)]
  rfl

private theorem aux728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 728 ↔ endFull t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 728 (by decide)]
  rfl

private theorem aux735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 735 ↔ ordFull t B {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 735 (by decide)]
  rfl

private theorem aux736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 736 ↔ ordFull t B {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 736 (by decide)]
  rfl

private theorem aux737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 737 ↔ ordFull t A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 737 (by decide)]
  rfl

private theorem aux738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 738 ↔ ordFull t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 738 (by decide)]
  rfl

private theorem aux739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 739 ↔ endFull t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 739 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ ordFull t A {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ ordFull t A {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ ordFull t B {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach104176.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem c26461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 695 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux695.mpr h3)

private theorem c26464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux695.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux695.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux695.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux695.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 698 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux698.mpr h3)

private theorem c26478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 698 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux698.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 698 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux698.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 698 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux698.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 101 → ¬ v t A B 107 → ¬ v t A B 102 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 101 → ¬ v t A B 107 → ¬ v t A B 100 → ¬ v t A B 701 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux701.mpr h3)

private theorem c26494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux701.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 150 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux701.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux701.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux701.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 149 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux701.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux701.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux702.mp p).1)

private theorem c26505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux703.mp p).1)

private theorem c26507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 702 → ¬ v t A B 703 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux701.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux702.mpr hp)
  · exact n1 (aux703.mpr hq)

private theorem c26508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 101 → ¬ v t A B 102 → ¬ v t A B 104 → ¬ v t A B 704 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux704.mpr h3)

private theorem c26509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux704.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux704.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux704.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 707 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux707.mpr h3)

private theorem c26525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux707.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat false 54 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux707.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux707.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux708.mp p).1)

private theorem c26536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux709.mp p).1)

private theorem c26538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 708 → ¬ v t A B 709 → ¬ v t A B 100 → False := by
  intro p n0 n1 nb
  rcases (aux707.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux708.mpr hp)
  · exact n1 (aux709.mpr hq)

private theorem c26539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 710 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux710.mpr h3)

private theorem c26540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux710.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux710.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux710.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux710.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux711.mp p).1)

private theorem c26550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 711 → ¬ v t A B 101 → ¬ v t A B 104 → ¬ v t A B 107 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 80) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [101, 104, 107] (by decide +kernel) (aux711.mp p).2

private theorem c26551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux712.mp p).1)

private theorem c26552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 712 → ¬ v t A B 100 → ¬ v t A B 104 → ¬ v t A B 108 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [100, 104, 108] (by decide +kernel) (aux712.mp p).2

private theorem c26553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 711 → ¬ v t A B 712 → ¬ v t A B 104 → False := by
  intro p n0 n1 nb
  rcases (aux710.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux711.mpr hp)
  · exact n1 (aux712.mpr hq)

private theorem c26554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 103 → ¬ v t A B 105 → ¬ v t A B 106 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 103 → ¬ v t A B 105 → ¬ v t A B 100 → ¬ v t A B 713 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux713.mpr h3)

private theorem c26556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux713.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 154 → False := by
  intro p deny
  exact deny ((litPat true 54 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux713.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux713.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 714 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 2, 3] (by decide +kernel) (aux714.mp p).2

private theorem c26568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 715 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux715.mp p).2

private theorem c26569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 714 → ¬ v t A B 715 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux713.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux714.mpr hp)
  · exact n1 (aux715.mpr hq)

private theorem c26570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 103 → ¬ v t A B 106 → ¬ v t A B 104 → ¬ v t A B 716 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux716.mpr h3)

private theorem c26573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux716.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux716.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux717.mp p).1)

private theorem c26581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 717 → ¬ v t A B 2 → ¬ v t A B 5 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 80) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [2, 5, 8] (by decide +kernel) (aux717.mp p).2

private theorem c26582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux718.mp p).1)

private theorem c26583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 718 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux718.mp p).2

private theorem c26584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 717 → ¬ v t A B 718 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux716.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux717.mpr hp)
  · exact n1 (aux718.mpr hq)

private theorem c26593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 12 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((litPat false 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 111 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((litPat true 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 44 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((litPat false 43 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 143 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((litPat true 43 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c26610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 100 → ¬ v t A B 106 → ¬ v t A B 102 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c26612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 104 → ¬ v t A B 107 → ¬ v t A B 105 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c26613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 719 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux719.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 49 → False := by
  intro p deny
  have mem := ((aux726.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 48 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 49 → False := by
  intro p deny
  have mem := ((aux727.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 48 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 1 → ¬ v t A B 719 → ¬ v t A B 726 → ¬ v t A B 727 → ¬ v t A B 9 → False := by
  intro p na719 na726 na727 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104176 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104176 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na719 (aux719.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104176 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na726 (aux726.mpr hand)
    · exact na727 (aux727.mpr hand)

private theorem c26660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := (aux728.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux735.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 48 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux735.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux736.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 48 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux736.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 100 → ¬ v t A B 728 → ¬ v t A B 735 → ¬ v t A B 736 → ¬ v t A B 108 → False := by
  intro p na728 na735 na736 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104176 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104176 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na728 (aux728.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104176 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na735 (aux735.mpr hand)
    · exact na736 (aux736.mpr hand)

private theorem c26707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux737.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux737.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux737.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux737.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 1 → ¬ v t A B 737 → ¬ v t A B 49 → False := by
  intro p na737 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 48 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na737 (aux737.mpr hand)

private theorem c26716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 1 → ¬ v t A B 737 → ¬ v t A B 34 → False := by
  intro p na737 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na737 (aux737.mpr hand)

private theorem c26717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 1 → ¬ v t A B 737 → ¬ v t A B 19 → False := by
  intro p na737 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na737 (aux737.mpr hand)

private theorem c26718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := (aux738.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux738.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux738.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 102 → False := by
  intro p deny
  have mem := ((aux738.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 100 → ¬ v t A B 738 → ¬ v t A B 148 → False := by
  intro p na738 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 48 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na738 (aux738.mpr hand)

private theorem c26727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 100 → ¬ v t A B 738 → ¬ v t A B 133 → False := by
  intro p na738 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na738 (aux738.mpr hand)

private theorem c26728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 100 → ¬ v t A B 738 → ¬ v t A B 118 → False := by
  intro p na738 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na738 (aux738.mpr hand)

private theorem c26729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux739.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := ((aux746.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := ((aux747.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 5 → ¬ v t A B 739 → ¬ v t A B 746 → ¬ v t A B 747 → ¬ v t A B 9 → False := by
  intro p na739 na746 na747 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104176 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104176 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na739 (aux739.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104176 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na746 (aux746.mpr hand)
    · exact na747 (aux747.mpr hand)

private theorem c26823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 53 → False := by
  intro p deny
  have mem := (aux757.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 52 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux757.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux757.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux757.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 5 → ¬ v t A B 757 → ¬ v t A B 53 → False := by
  intro p na757 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 52 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na757 (aux757.mpr hand)

private theorem c26832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 5 → ¬ v t A B 757 → ¬ v t A B 38 → False := by
  intro p na757 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na757 (aux757.mpr hand)

private theorem c26833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 5 → ¬ v t A B 757 → ¬ v t A B 24 → False := by
  intro p na757 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na757 (aux757.mpr hand)

private theorem c26834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 152 → False := by
  intro p deny
  have mem := (aux758.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 52 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux758.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 107 → False := by
  intro p deny
  have mem := ((aux758.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 105 → False := by
  intro p deny
  have mem := ((aux758.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 104 → ¬ v t A B 758 → ¬ v t A B 152 → False := by
  intro p na758 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 52 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na758 (aux758.mpr hand)

private theorem c26843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 104 → ¬ v t A B 758 → ¬ v t A B 137 → False := by
  intro p na758 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na758 (aux758.mpr hand)

private theorem c26844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104176) : v t A B 104 → ¬ v t A B 758 → ¬ v t A B 123 → False := by
  intro p na758 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104176 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104176 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na758 (aux758.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104176 i j = true) : False := by
  have agree : Realizes G t 104176 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104176 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104176.unsat (v t A B) (show R104176.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 18 (by decide)⟩, ⟨no 19 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 27 (by decide), no 33 (by decide)⟩, ⟨no 34 (by decide), no 35 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 36 (by decide), no 37 (by decide)⟩, ⟨no 38 (by decide), no 48 (by decide)⟩⟩, ⟨⟨no 49 (by decide), no 50 (by decide)⟩, ⟨no 51 (by decide), no 52 (by decide)⟩⟩⟩, ⟨⟨⟨no 54 (by decide), row481 h.agree (rest t A B)⟩, ⟨row482 h.agree (rest t A B), row484 h.agree (rest t A B)⟩⟩, ⟨⟨row485 h.agree (rest t A B), row486 h.agree (rest t A B)⟩, ⟨row489 h.agree (rest t A B), row575 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row576 h.agree (rest t A B), row677 h.agree (rest t A B)⟩, ⟨row678 h.agree (rest t A B), row806 h.agree (rest t A B)⟩⟩, ⟨⟨row819 h.agree (rest t A B), row820 h.agree (rest t A B)⟩, ⟨row937 h.agree (rest t A B), row938 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row939 h.agree (rest t A B), row940 h.agree (rest t A B)⟩, ⟨row942 h.agree (rest t A B), row946 h.agree (rest t A B)⟩⟩, ⟨⟨row947 h.agree (rest t A B), row952 h.agree (rest t A B)⟩, ⟨row959 h.agree (rest t A B), row1074 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1075 h.agree (rest t A B), row1076 h.agree (rest t A B)⟩, ⟨row1161 h.agree (rest t A B), row1162 h.agree (rest t A B)⟩⟩, ⟨⟨row1167 h.agree (rest t A B), row1168 h.agree (rest t A B)⟩, ⟨row1255 h.agree (rest t A B), row1256 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1315 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1316 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1317 h.agree (rest t A B), row1319 h.agree (rest t A B)⟩⟩, ⟨⟨row1320 h.agree (rest t A B), row1322 h.agree (rest t A B)⟩, ⟨row1407 h.agree (rest t A B), row1408 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1501 h.agree (rest t A B), row1502 h.agree (rest t A B)⟩, ⟨row1585 h.agree (rest t A B), row1586 h.agree (rest t A B)⟩⟩, ⟨⟨row1695 h.agree (rest t A B), row1697 h.agree (rest t A B)⟩, ⟨row1699 h.agree (rest t A B), row1702 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1703 h.agree (rest t A B), row1708 h.agree (rest t A B)⟩, ⟨row1839 h.agree (rest t A B), row1840 h.agree (rest t A B)⟩⟩, ⟨⟨row1947 h.agree (rest t A B), row1965 h.agree (rest t A B)⟩, ⟨row1966 h.agree (rest t A B), row2093 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2094 h.agree (rest t A B), row2197 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2198 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2203 h.agree (rest t A B)⟩⟩, ⟨⟨row2204 h.agree (rest t A B), row2283 h.agree (rest t A B)⟩, ⟨row2284 h.agree (rest t A B), row2285 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2286 h.agree (rest t A B), row2399 h.agree (rest t A B)⟩, ⟨row2400 h.agree (rest t A B), row2402 h.agree (rest t A B)⟩⟩, ⟨⟨row2404 h.agree (rest t A B), row2409 h.agree (rest t A B)⟩, ⟨row2410 h.agree (rest t A B), row2499 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2500 h.agree (rest t A B), row2501 h.agree (rest t A B)⟩, ⟨row2502 h.agree (rest t A B), row2585 h.agree (rest t A B)⟩⟩, ⟨⟨row2586 h.agree (rest t A B), row2699 h.agree (rest t A B)⟩, ⟨row2700 h.agree (rest t A B), row2701 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2702 h.agree (rest t A B), row2873 h.agree (rest t A B)⟩, ⟨row2874 h.agree (rest t A B), row2880 h.agree (rest t A B)⟩⟩, ⟨⟨row2989 h.agree (rest t A B), row2990 h.agree (rest t A B)⟩, ⟨row2995 h.agree (rest t A B), row2996 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3079 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3080 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3921 h.agree (rest t A B), row3922 h.agree (rest t A B)⟩⟩, ⟨⟨row4003 h.agree (rest t A B), row4015 h.agree (rest t A B)⟩, ⟨row4016 h.agree (rest t A B), row4109 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4110 h.agree (rest t A B), row4195 h.agree (rest t A B)⟩, ⟨row4196 h.agree (rest t A B), row4266 h.agree (rest t A B)⟩⟩, ⟨⟨row4269 h.agree (rest t A B), row4273 h.agree (rest t A B)⟩, ⟨row4383 h.agree (rest t A B), row4384 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row4535 h.agree (rest t A B), row4537 h.agree (rest t A B)⟩, ⟨row4538 h.agree (rest t A B), row4549 h.agree (rest t A B)⟩⟩, ⟨⟨row4551 h.agree (rest t A B), row4557 h.agree (rest t A B)⟩, ⟨row4661 h.agree (rest t A B), row4663 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4664 h.agree (rest t A B), row4751 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4752 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4753 h.agree (rest t A B)⟩⟩, ⟨⟨row4754 h.agree (rest t A B), row4826 h.agree (rest t A B)⟩, ⟨row4843 h.agree (rest t A B), row4844 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4903 h.agree (rest t A B), row4947 h.agree (rest t A B)⟩, ⟨row4948 h.agree (rest t A B), row5029 h.agree (rest t A B)⟩⟩, ⟨⟨row5030 h.agree (rest t A B), row5061 h.agree (rest t A B)⟩, ⟨row5062 h.agree (rest t A B), row5104 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5105 h.agree (rest t A B), row5119 h.agree (rest t A B)⟩, ⟨row5213 h.agree (rest t A B), row5237 h.agree (rest t A B)⟩⟩, ⟨⟨row5238 h.agree (rest t A B), row5334 h.agree (rest t A B)⟩, ⟨row5337 h.agree (rest t A B), row5365 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5459 h.agree (rest t A B), row5462 h.agree (rest t A B)⟩, ⟨row5467 h.agree (rest t A B), row5468 h.agree (rest t A B)⟩⟩, ⟨⟨row5539 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5540 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5541 h.agree (rest t A B), row5542 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5615 h.agree (rest t A B), row5616 h.agree (rest t A B)⟩, ⟨row5737 h.agree (rest t A B), row5738 h.agree (rest t A B)⟩⟩, ⟨⟨row5843 h.agree (rest t A B), row5844 h.agree (rest t A B)⟩, ⟨row5951 h.agree (rest t A B), row5952 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6033 h.agree (rest t A B), row6034 h.agree (rest t A B)⟩, ⟨row6055 h.agree (rest t A B), row6131 h.agree (rest t A B)⟩⟩, ⟨⟨row6132 h.agree (rest t A B), row6137 h.agree (rest t A B)⟩, ⟨row6262 h.agree (rest t A B), row6263 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6269 h.agree (rest t A B), row6341 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6342 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6343 h.agree (rest t A B)⟩⟩, ⟨⟨row6344 h.agree (rest t A B), row6426 h.agree (rest t A B)⟩, ⟨row6433 h.agree (rest t A B), row6531 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6532 h.agree (rest t A B), row6634 h.agree (rest t A B)⟩, ⟨row6657 h.agree (rest t A B), row6723 h.agree (rest t A B)⟩⟩, ⟨⟨row6726 h.agree (rest t A B), row6804 h.agree (rest t A B)⟩, ⟨row6833 h.agree (rest t A B), row6923 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6927 h.agree (rest t A B), row6938 h.agree (rest t A B)⟩, ⟨row7064 h.agree (rest t A B), row7091 h.agree (rest t A B)⟩⟩, ⟨⟨row7199 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7200 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7201 h.agree (rest t A B), row7202 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7267 h.agree (rest t A B), row7268 h.agree (rest t A B)⟩, ⟨row7269 h.agree (rest t A B), row7359 h.agree (rest t A B)⟩⟩, ⟨⟨row7360 h.agree (rest t A B), row7361 h.agree (rest t A B)⟩, ⟨row7362 h.agree (rest t A B), row7435 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7436 h.agree (rest t A B), row7479 h.agree (rest t A B)⟩, ⟨row7557 h.agree (rest t A B), row7558 h.agree (rest t A B)⟩⟩, ⟨⟨row7562 h.agree (rest t A B), row7565 h.agree (rest t A B)⟩, ⟨row7659 h.agree (rest t A B), row7660 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7681 h.agree (rest t A B), row7757 h.agree (rest t A B)⟩, ⟨row7758 h.agree (rest t A B), row7899 h.agree (rest t A B)⟩⟩, ⟨⟨row7905 h.agree (rest t A B), row7906 h.agree (rest t A B)⟩, ⟨row8013 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8014 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row8020 h.agree (rest t A B), row8104 h.agree (rest t A B)⟩, ⟨row8106 h.agree (rest t A B), row8226 h.agree (rest t A B)⟩⟩, ⟨⟨row8334 h.agree (rest t A B), row8478 h.agree (rest t A B)⟩, ⟨row8480 h.agree (rest t A B), row8488 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8570 h.agree (rest t A B), row8658 h.agree (rest t A B)⟩, ⟨row8664 h.agree (rest t A B), row8794 h.agree (rest t A B)⟩⟩, ⟨⟨row8800 h.agree (rest t A B), row8896 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8897 h.agree (rest t A B), row8898 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8899 h.agree (rest t A B), row8900 h.agree (rest t A B)⟩, ⟨row8908 h.agree (rest t A B), row8983 h.agree (rest t A B)⟩⟩, ⟨⟨row8984 h.agree (rest t A B), row8985 h.agree (rest t A B)⟩, ⟨row8986 h.agree (rest t A B), row9069 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row9070 h.agree (rest t A B), row9085 h.agree (rest t A B)⟩, ⟨row9086 h.agree (rest t A B), row9193 h.agree (rest t A B)⟩⟩, ⟨⟨row9195 h.agree (rest t A B), row9196 h.agree (rest t A B)⟩, ⟨row9279 h.agree (rest t A B), row9280 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9391 h.agree (rest t A B), row9393 h.agree (rest t A B)⟩, ⟨row9395 h.agree (rest t A B), row9396 h.agree (rest t A B)⟩⟩, ⟨⟨row9401 h.agree (rest t A B), row9402 h.agree (rest t A B)⟩, ⟨row9487 h.agree (rest t A B), row9488 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9495 h.agree (rest t A B), row9496 h.agree (rest t A B)⟩, ⟨row9637 h.agree (rest t A B), row9639 h.agree (rest t A B)⟩⟩, ⟨⟨row9640 h.agree (rest t A B), row9642 h.agree (rest t A B)⟩, ⟨row9651 h.agree (rest t A B), row9751 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row9752 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9755 h.agree (rest t A B)⟩, ⟨row9756 h.agree (rest t A B), row9757 h.agree (rest t A B)⟩⟩, ⟨⟨row9758 h.agree (rest t A B), row9764 h.agree (rest t A B)⟩, ⟨row9827 h.agree (rest t A B), row9828 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9833 h.agree (rest t A B), row9834 h.agree (rest t A B)⟩, ⟨row9856 h.agree (rest t A B), row9939 h.agree (rest t A B)⟩⟩, ⟨⟨row9940 h.agree (rest t A B), row9941 h.agree (rest t A B)⟩, ⟨row10025 h.agree (rest t A B), row10027 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10028 h.agree (rest t A B), row10129 h.agree (rest t A B)⟩, ⟨row10130 h.agree (rest t A B), row10164 h.agree (rest t A B)⟩⟩, ⟨⟨row10219 h.agree (rest t A B), row10220 h.agree (rest t A B)⟩, ⟨row10224 h.agree (rest t A B), row10229 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10230 h.agree (rest t A B), row10233 h.agree (rest t A B)⟩, ⟨row10355 h.agree (rest t A B), row10356 h.agree (rest t A B)⟩⟩, ⟨⟨row10463 h.agree (rest t A B), row10464 h.agree (rest t A B)⟩, ⟨row10481 h.agree (rest t A B), row10579 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row10580 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11445 h.agree (rest t A B)⟩, ⟨row11446 h.agree (rest t A B), row11529 h.agree (rest t A B)⟩⟩, ⟨⟨row11530 h.agree (rest t A B), row11539 h.agree (rest t A B)⟩, ⟨row11589 h.agree (rest t A B), row11590 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row11671 h.agree (rest t A B), row11672 h.agree (rest t A B)⟩, ⟨row11673 h.agree (rest t A B), row11674 h.agree (rest t A B)⟩⟩, ⟨⟨row11761 h.agree (rest t A B), row11762 h.agree (rest t A B)⟩, ⟨row11791 h.agree (rest t A B), row11792 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11833 h.agree (rest t A B), row11834 h.agree (rest t A B)⟩, ⟨row11837 h.agree (rest t A B), row11838 h.agree (rest t A B)⟩⟩, ⟨⟨row11971 h.agree (rest t A B), row11972 h.agree (rest t A B)⟩, ⟨row11999 h.agree (rest t A B), row12000 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12093 h.agree (rest t A B), row12095 h.agree (rest t A B)⟩, ⟨row12096 h.agree (rest t A B), row12102 h.agree (rest t A B)⟩⟩, ⟨⟨row12108 h.agree (rest t A B), row12238 h.agree (rest t A B)⟩, ⟨row12239 h.agree (rest t A B), row12240 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12257 h.agree (rest t A B), row12258 h.agree (rest t A B)⟩, ⟨row12321 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12322 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12327 h.agree (rest t A B), row12407 h.agree (rest t A B)⟩, ⟨row12549 h.agree (rest t A B), row12613 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12693 h.agree (rest t A B), row12797 h.agree (rest t A B)⟩, ⟨row12953 h.agree (rest t A B), row13083 h.agree (rest t A B)⟩⟩, ⟨⟨row13175 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13177 h.agree (rest t A B)⟩, ⟨row13178 h.agree (rest t A B), row13244 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13259 h.agree (rest t A B), row13344 h.agree (rest t A B)⟩, ⟨row13345 h.agree (rest t A B), row13440 h.agree (rest t A B)⟩⟩, ⟨⟨row13451 h.agree (rest t A B), row13535 h.agree (rest t A B)⟩, ⟨row13536 h.agree (rest t A B), row13618 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13685 h.agree (rest t A B), row13753 h.agree (rest t A B)⟩, ⟨row13754 h.agree (rest t A B), row13898 h.agree (rest t A B)⟩⟩, ⟨⟨row13903 h.agree (rest t A B), row14005 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14006 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14011 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14012 h.agree (rest t A B), row14015 h.agree (rest t A B)⟩, ⟨row14071 h.agree (rest t A B), row14083 h.agree (rest t A B)⟩⟩, ⟨⟨row14095 h.agree (rest t A B), row14096 h.agree (rest t A B)⟩, ⟨row14171 h.agree (rest t A B), row14172 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row14179 h.agree (rest t A B), row14267 h.agree (rest t A B)⟩, ⟨row14283 h.agree (rest t A B), row14284 h.agree (rest t A B)⟩⟩, ⟨⟨row14389 h.agree (rest t A B), row14390 h.agree (rest t A B)⟩, ⟨row14393 h.agree (rest t A B), row14395 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14396 h.agree (rest t A B), row14407 h.agree (rest t A B)⟩, ⟨row14491 h.agree (rest t A B), row14492 h.agree (rest t A B)⟩⟩, ⟨⟨row14505 h.agree (rest t A B), row14506 h.agree (rest t A B)⟩, ⟨row14527 h.agree (rest t A B), row14528 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14599 h.agree (rest t A B), row14601 h.agree (rest t A B)⟩, ⟨row14602 h.agree (rest t A B), row14606 h.agree (rest t A B)⟩⟩, ⟨⟨row14613 h.agree (rest t A B), row14615 h.agree (rest t A B)⟩, ⟨row14635 h.agree (rest t A B), row14771 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14774 h.agree (rest t A B), row14801 h.agree (rest t A B)⟩, ⟨row14802 h.agree (rest t A B), row14825 h.agree (rest t A B)⟩⟩, ⟨⟨row14873 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14874 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14883 h.agree (rest t A B), row14884 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14955 h.agree (rest t A B), row14956 h.agree (rest t A B)⟩, ⟨row14957 h.agree (rest t A B), row14963 h.agree (rest t A B)⟩⟩, ⟨⟨row14964 h.agree (rest t A B), row15039 h.agree (rest t A B)⟩, ⟨row15040 h.agree (rest t A B), row15123 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15124 h.agree (rest t A B), row15135 h.agree (rest t A B)⟩, ⟨row15136 h.agree (rest t A B), row15245 h.agree (rest t A B)⟩⟩, ⟨⟨row15246 h.agree (rest t A B), row15249 h.agree (rest t A B)⟩, ⟨row15250 h.agree (rest t A B), row15251 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15263 h.agree (rest t A B), row15264 h.agree (rest t A B)⟩, ⟨row15341 h.agree (rest t A B), row15342 h.agree (rest t A B)⟩⟩, ⟨⟨row15446 h.agree (rest t A B), row15447 h.agree (rest t A B)⟩, ⟨row15448 h.agree (rest t A B), row15451 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15455 h.agree (rest t A B), row15460 h.agree (rest t A B)⟩, ⟨row15461 h.agree (rest t A B), row15477 h.agree (rest t A B)⟩⟩, ⟨⟨row15589 h.agree (rest t A B), row15590 h.agree (rest t A B)⟩, ⟨row15733 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15734 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15743 h.agree (rest t A B), row15821 h.agree (rest t A B)⟩, ⟨row15903 h.agree (rest t A B), row16001 h.agree (rest t A B)⟩⟩, ⟨⟨row16113 h.agree (rest t A B), row16119 h.agree (rest t A B)⟩, ⟨row16217 h.agree (rest t A B), row16331 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16333 h.agree (rest t A B), row16479 h.agree (rest t A B)⟩, ⟨row16621 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16623 h.agree (rest t A B)⟩⟩, ⟨⟨row16624 h.agree (rest t A B), row16631 h.agree (rest t A B)⟩, ⟨row16632 h.agree (rest t A B), row16717 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16718 h.agree (rest t A B), row16725 h.agree (rest t A B)⟩, ⟨row16726 h.agree (rest t A B), row16787 h.agree (rest t A B)⟩⟩, ⟨⟨row16788 h.agree (rest t A B), row16791 h.agree (rest t A B)⟩, ⟨row16792 h.agree (rest t A B), row16925 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16926 h.agree (rest t A B), row16927 h.agree (rest t A B)⟩, ⟨row16928 h.agree (rest t A B), row17013 h.agree (rest t A B)⟩⟩, ⟨⟨row17014 h.agree (rest t A B), row17129 h.agree (rest t A B)⟩, ⟨row17130 h.agree (rest t A B), row17132 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17134 h.agree (rest t A B), row17135 h.agree (rest t A B)⟩, ⟨row17136 h.agree (rest t A B), row17140 h.agree (rest t A B)⟩⟩, ⟨⟨row17233 h.agree (rest t A B), row17234 h.agree (rest t A B)⟩, ⟨row17238 h.agree (rest t A B), row17243 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17254 h.agree (rest t A B), row17393 h.agree (rest t A B)⟩, ⟨row17394 h.agree (rest t A B), row17395 h.agree (rest t A B)⟩⟩, ⟨⟨row17396 h.agree (rest t A B), row17400 h.agree (rest t A B)⟩, ⟨row17406 h.agree (rest t A B), row17407 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17501 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17502 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17511 h.agree (rest t A B), row17512 h.agree (rest t A B)⟩⟩, ⟨⟨row17595 h.agree (rest t A B), row17609 h.agree (rest t A B)⟩, ⟨row17610 h.agree (rest t A B), row17751 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17752 h.agree (rest t A B), row17847 h.agree (rest t A B)⟩, ⟨row17848 h.agree (rest t A B), row17849 h.agree (rest t A B)⟩⟩, ⟨⟨row17953 h.agree (rest t A B), row17954 h.agree (rest t A B)⟩, ⟨row18043 h.agree (rest t A B), row18050 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row18055 h.agree (rest t A B), row18171 h.agree (rest t A B)⟩, ⟨row18172 h.agree (rest t A B), row18181 h.agree (rest t A B)⟩⟩, ⟨⟨row18263 h.agree (rest t A B), row18265 h.agree (rest t A B)⟩, ⟨row18266 h.agree (rest t A B), row18267 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18367 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18368 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20717 h.agree (rest t A B), row20721 h.agree (rest t A B)⟩⟩, ⟨⟨row20805 h.agree (rest t A B), row20869 h.agree (rest t A B)⟩, ⟨row21001 h.agree (rest t A B), row21003 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21091 h.agree (rest t A B), row21201 h.agree (rest t A B)⟩, ⟨row21287 h.agree (rest t A B), row21295 h.agree (rest t A B)⟩⟩, ⟨⟨row21409 h.agree (rest t A B), row21423 h.agree (rest t A B)⟩, ⟨row21529 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21534 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21549 h.agree (rest t A B), row21550 h.agree (rest t A B)⟩, ⟨row21618 h.agree (rest t A B), row21637 h.agree (rest t A B)⟩⟩, ⟨⟨row21638 h.agree (rest t A B), row21719 h.agree (rest t A B)⟩, ⟨row21720 h.agree (rest t A B), row21809 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21810 h.agree (rest t A B), row21812 h.agree (rest t A B)⟩, ⟨row21909 h.agree (rest t A B), row21910 h.agree (rest t A B)⟩⟩, ⟨⟨row22017 h.agree (rest t A B), row22018 h.agree (rest t A B)⟩, ⟨row22142 h.agree (rest t A B), row22149 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22240 h.agree (rest t A B), row22259 h.agree (rest t A B)⟩, ⟨row22361 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22362 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row22365 h.agree (rest t A B), row22437 h.agree (rest t A B)⟩, ⟨row22527 h.agree (rest t A B), row22629 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22631 h.agree (rest t A B), row22739 h.agree (rest t A B)⟩, ⟨row22821 h.agree (rest t A B), row22929 h.agree (rest t A B)⟩⟩, ⟨⟨row23021 h.agree (rest t A B), row23035 h.agree (rest t A B)⟩, ⟨row23143 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23145 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23146 h.agree (rest t A B), row23147 h.agree (rest t A B)⟩, ⟨row23213 h.agree (rest t A B), row23214 h.agree (rest t A B)⟩⟩, ⟨⟨row23297 h.agree (rest t A B), row23298 h.agree (rest t A B)⟩, ⟨row23377 h.agree (rest t A B), row23378 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row23501 h.agree (rest t A B), row23502 h.agree (rest t A B)⟩, ⟨row23603 h.agree (rest t A B), row23604 h.agree (rest t A B)⟩⟩, ⟨⟨row23605 h.agree (rest t A B), row23606 h.agree (rest t A B)⟩, ⟨row23713 h.agree (rest t A B), row23717 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23718 h.agree (rest t A B), row23719 h.agree (rest t A B)⟩, ⟨row23817 h.agree (rest t A B), row23818 h.agree (rest t A B)⟩⟩, ⟨⟨row23830 h.agree (rest t A B), row23831 h.agree (rest t A B)⟩, ⟨row23949 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23950 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row23951 h.agree (rest t A B), row23953 h.agree (rest t A B)⟩, ⟨row24039 h.agree (rest t A B), row24145 h.agree (rest t A B)⟩⟩, ⟨⟨row24215 h.agree (rest t A B), row24325 h.agree (rest t A B)⟩, ⟨row24469 h.agree (rest t A B), row24471 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24599 h.agree (rest t A B), row24691 h.agree (rest t A B)⟩, ⟨row24813 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24817 h.agree (rest t A B)⟩⟩, ⟨⟨row24823 h.agree (rest t A B), row24824 h.agree (rest t A B)⟩, ⟨row24909 h.agree (rest t A B), row24910 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24987 h.agree (rest t A B), row24988 h.agree (rest t A B)⟩, ⟨row25109 h.agree (rest t A B), row25110 h.agree (rest t A B)⟩⟩, ⟨⟨row25225 h.agree (rest t A B), row25226 h.agree (rest t A B)⟩, ⟨row25321 h.agree (rest t A B), row25322 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25323 h.agree (rest t A B), row25411 h.agree (rest t A B)⟩, ⟨row25417 h.agree (rest t A B), row25418 h.agree (rest t A B)⟩⟩, ⟨⟨row25515 h.agree (rest t A B), row25517 h.agree (rest t A B)⟩, ⟨row25518 h.agree (rest t A B), row25627 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row25628 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25632 h.agree (rest t A B)⟩, ⟨row25740 h.agree (rest t A B), row25742 h.agree (rest t A B)⟩⟩, ⟨⟨row25842 h.agree (rest t A B), row25844 h.agree (rest t A B)⟩, ⟨row25926 h.agree (rest t A B), row26054 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26056 h.agree (rest t A B), row26156 h.agree (rest t A B)⟩, ⟨row26158 h.agree (rest t A B), row26262 h.agree (rest t A B)⟩⟩, ⟨⟨row26352 h.agree (rest t A B), row26460 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c26461 h, c26462 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c26464, c26465⟩, ⟨c26468, c26469⟩⟩, ⟨⟨c26477 h, c26478⟩, ⟨c26481, c26485⟩⟩⟩, ⟨⟨⟨c26492 h, c26493 h⟩, ⟨c26494, c26495⟩⟩, ⟨⟨c26496, c26498⟩, ⟨c26499, c26500⟩⟩⟩⟩, ⟨⟨⟨⟨c26503, c26505⟩, ⟨c26507, c26508 h⟩⟩, ⟨⟨c26509, c26512⟩, ⟨c26516, c26523 h⟩⟩⟩, ⟨⟨⟨c26524 h, c26525⟩, ⟨c26526, c26530⟩⟩, ⟨⟨c26534, c26536⟩, ⟨c26538, c26539 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26540, c26542⟩, ⟨c26544, c26546⟩⟩, ⟨⟨c26549, c26550 h⟩, ⟨c26551, c26552 h⟩⟩⟩, ⟨⟨⟨c26553, c26554 h⟩, ⟨c26555 h, c26556⟩⟩, ⟨⟨c26557, c26561⟩, ⟨c26566 h, c26568 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26569, c26570 h⟩, ⟨c26573, c26577⟩⟩, ⟨⟨c26580, c26581 h⟩, ⟨c26582, c26583 h⟩⟩⟩, ⟨⟨⟨c26584, c26593 h⟩, ⟨c26595 h, c26597 h⟩⟩, ⟨⟨c26599 h, c26609 h⟩, ⟨c26610 h, c26612 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26613, c26642⟩, ⟨c26650, c26657 h⟩⟩, ⟨⟨c26660, c26689⟩, ⟨c26691, c26697⟩⟩⟩, ⟨⟨⟨c26699, c26704 h⟩, ⟨c26707, c26708⟩⟩, ⟨⟨c26710, c26712⟩, ⟨c26715 h, c26716 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26717 h, c26718⟩, ⟨c26719, c26721⟩⟩, ⟨⟨c26723, c26726 h⟩, ⟨c26727 h, c26728 h⟩⟩⟩, ⟨⟨⟨c26729, c26760⟩, ⟨c26768, c26773 h⟩⟩, ⟨⟨c26823, c26824⟩, ⟨c26826, c26828⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c26831 h, c26832 h⟩, ⟨c26833 h, c26834⟩⟩, ⟨⟨c26835, c26837⟩, ⟨c26839, c26842 h⟩⟩⟩, ⟨c26843 h, c26844 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104176
