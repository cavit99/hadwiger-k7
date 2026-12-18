import Section6Pilot.Attach237288
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch04
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble237288
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask237288 Attach237288 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 639 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 640 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3
  | 641 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5
  | 642 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 643 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4
  | 644 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6
  | 645 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 646 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3
  | 647 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5
  | 648 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 649 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4
  | 650 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6
  | 651 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 652 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3
  | 653 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6
  | 654 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 655 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4
  | 656 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5
  | 657 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 658 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3
  | 659 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6
  | 660 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 681 => ordFull t A {3,5,6} {0,1,2} 4 2
  | 682 => ordFull t B {3,5,6} {0,1,2} 4 2
  | 683 => endFull t A B {0,1,2} {4,5,6} 3 4
  | 690 => ordFull t A {0,1,2} {4,5,6} 3 5
  | 691 => ordFull t A {0,1,2} {4,5,6} 3 6
  | 701 => ordFull t A {4,5,6} {0,1,2} 3 1
  | 702 => ordFull t B {4,5,6} {0,1,2} 3 1
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach237288.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach237288.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach237288.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach237288.val Selector.valuation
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

private theorem aux639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 639 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 639 (by decide)]
  rfl

private theorem aux640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 640 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 640 (by decide)]
  rfl

private theorem aux641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 641 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 641 (by decide)]
  rfl

private theorem aux642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 642 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 642 (by decide)]
  rfl

private theorem aux643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 643 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 643 (by decide)]
  rfl

private theorem aux644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 644 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 644 (by decide)]
  rfl

private theorem aux645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 645 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 645 (by decide)]
  rfl

private theorem aux646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 646 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 646 (by decide)]
  rfl

private theorem aux647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 647 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 647 (by decide)]
  rfl

private theorem aux648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 648 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 648 (by decide)]
  rfl

private theorem aux649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 649 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 649 (by decide)]
  rfl

private theorem aux650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 650 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 650 (by decide)]
  rfl

private theorem aux651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 651 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 651 (by decide)]
  rfl

private theorem aux652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 652 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 652 (by decide)]
  rfl

private theorem aux653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 653 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 653 (by decide)]
  rfl

private theorem aux654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 654 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 654 (by decide)]
  rfl

private theorem aux655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 655 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 655 (by decide)]
  rfl

private theorem aux656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 656 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 656 (by decide)]
  rfl

private theorem aux657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 657 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 657 (by decide)]
  rfl

private theorem aux658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 658 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 658 (by decide)]
  rfl

private theorem aux659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 659 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 659 (by decide)]
  rfl

private theorem aux660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 660 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 660 (by decide)]
  rfl

private theorem aux681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 681 ↔ ordFull t A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 681 (by decide)]
  rfl

private theorem aux682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 682 ↔ ordFull t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 682 (by decide)]
  rfl

private theorem aux683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 683 ↔ endFull t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 683 (by decide)]
  rfl

private theorem aux690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 690 ↔ ordFull t A {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 690 (by decide)]
  rfl

private theorem aux691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 691 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 691 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ ordFull t A {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ ordFull t B {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach237288.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem c18747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 639 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux639.mpr h3)

private theorem c18749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux639.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux639.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux639.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux639.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c18754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux639.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux639.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 640 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux640.mp p).1)

private theorem c18760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 641 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux641.mp p).1)

private theorem c18762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 640 → ¬ v t A B 641 → ¬ v t A B 72 → False := by
  intro p n0 n1 nb
  rcases (aux639.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux640.mpr hp)
  · exact n1 (aux641.mpr hq)

private theorem c18763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 642 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux642.mpr h3)

private theorem c18765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux642.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux642.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux642.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat false 16 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux642.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 643 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux643.mp p).1)

private theorem c18774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 643 → ¬ v t A B 75 → ¬ v t A B 76 → ¬ v t A B 77 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 48) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [75, 76, 77] (by decide +kernel) (aux643.mp p).2

private theorem c18775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 644 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux644.mp p).1)

private theorem c18776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 644 → ¬ v t A B 72 → ¬ v t A B 76 → ¬ v t A B 80 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [72, 76, 80] (by decide +kernel) (aux644.mp p).2

private theorem c18777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 643 → ¬ v t A B 644 → ¬ v t A B 76 → False := by
  intro p n0 n1 nb
  rcases (aux642.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux643.mpr hp)
  · exact n1 (aux644.mpr hq)

private theorem c18778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 73 → ¬ v t A B 79 → ¬ v t A B 74 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 73 → ¬ v t A B 79 → ¬ v t A B 72 → ¬ v t A B 645 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux645.mpr h3)

private theorem c18781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux645.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux645.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux645.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux645.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 646 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux646.mp p).1)

private theorem c18791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux647.mp p).1)

private theorem c18793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 646 → ¬ v t A B 647 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux645.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux646.mpr hp)
  · exact n1 (aux647.mpr hq)

private theorem c18794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 73 → ¬ v t A B 74 → ¬ v t A B 76 → ¬ v t A B 648 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux648.mpr h3)

private theorem c18795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux649.mp p).1)

private theorem c18806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux650.mp p).1)

private theorem c18808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 649 → ¬ v t A B 650 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux648.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux649.mpr hp)
  · exact n1 (aux650.mpr hq)

private theorem c18809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 651 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux651.mpr h3)

private theorem c18812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux651.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux651.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux651.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux651.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 652 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux652.mp p).1)

private theorem c18821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 652 → ¬ v t A B 72 → ¬ v t A B 73 → ¬ v t A B 74 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [72, 73, 74] (by decide +kernel) (aux652.mp p).2

private theorem c18822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 653 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux653.mp p).1)

private theorem c18823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 653 → ¬ v t A B 72 → ¬ v t A B 76 → ¬ v t A B 80 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [72, 76, 80] (by decide +kernel) (aux653.mp p).2

private theorem c18824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 652 → ¬ v t A B 653 → ¬ v t A B 72 → False := by
  intro p n0 n1 nb
  rcases (aux651.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux652.mpr hp)
  · exact n1 (aux653.mpr hq)

private theorem c18825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 654 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux654.mpr h3)

private theorem c18826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 655 → ¬ v t A B 73 → ¬ v t A B 76 → ¬ v t A B 79 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 80) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [73, 76, 79] (by decide +kernel) (aux655.mp p).2

private theorem c18838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 656 → ¬ v t A B 72 → ¬ v t A B 76 → ¬ v t A B 80 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [72, 76, 80] (by decide +kernel) (aux656.mp p).2

private theorem c18839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 655 → ¬ v t A B 656 → ¬ v t A B 76 → False := by
  intro p n0 n1 nb
  rcases (aux654.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux655.mpr hp)
  · exact n1 (aux656.mpr hq)

private theorem c18840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 75 → ¬ v t A B 77 → ¬ v t A B 78 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 75 → ¬ v t A B 77 → ¬ v t A B 72 → ¬ v t A B 657 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux657.mpr h3)

private theorem c18842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux657.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux657.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux657.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 115 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux657.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux657.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 658 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux658.mp p).1)

private theorem c18852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 658 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 2, 3] (by decide +kernel) (aux658.mp p).2

private theorem c18853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 74 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux659.mp p).1)

private theorem c18854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 659 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux659.mp p).2

private theorem c18855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 658 → ¬ v t A B 659 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux657.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux658.mpr hp)
  · exact n1 (aux659.mpr hq)

private theorem c18856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 75 → ¬ v t A B 78 → ¬ v t A B 76 → ¬ v t A B 660 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux660.mpr h3)

private theorem c18857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux660.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux660.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux660.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 11 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((litPat false 10 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 82 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((litPat true 10 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 26 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((litPat false 25 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 97 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((litPat true 25 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c18880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 72 → ¬ v t A B 78 → ¬ v t A B 74 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c18977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := (aux681.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux681.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux681.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux681.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 1 → ¬ v t A B 681 → ¬ v t A B 41 → False := by
  intro p na681 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 40 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na681 (aux681.mpr hand)

private theorem c18986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 1 → ¬ v t A B 681 → ¬ v t A B 31 → False := by
  intro p na681 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na681 (aux681.mpr hand)

private theorem c18987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 1 → ¬ v t A B 681 → ¬ v t A B 16 → False := by
  intro p na681 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na681 (aux681.mpr hand)

private theorem c18988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := (aux682.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 80 → False := by
  intro p deny
  have mem := ((aux682.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux682.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 74 → False := by
  intro p deny
  have mem := ((aux682.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 72 → ¬ v t A B 682 → ¬ v t A B 112 → False := by
  intro p na682 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 40 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na682 (aux682.mpr hand)

private theorem c18997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 72 → ¬ v t A B 682 → ¬ v t A B 102 → False := by
  intro p na682 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 30 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na682 (aux682.mpr hand)

private theorem c18998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 72 → ¬ v t A B 682 → ¬ v t A B 87 → False := by
  intro p na682 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na682 (aux682.mpr hand)

private theorem c18999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 683 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux683.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 20 → False := by
  intro p deny
  have mem := ((aux690.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 19 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 691 → ¬ v t A B 20 → False := by
  intro p deny
  have mem := ((aux691.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 19 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 5 → ¬ v t A B 683 → ¬ v t A B 690 → ¬ v t A B 691 → ¬ v t A B 9 → False := by
  intro p na683 na690 na691 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 237288 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 237288 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na683 (aux683.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 237288 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na690 (aux690.mpr hand)
    · exact na691 (aux691.mpr hand)

private theorem c19093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := (aux701.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 34 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux701.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux701.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux701.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 5 → ¬ v t A B 701 → ¬ v t A B 45 → False := by
  intro p na701 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 44 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na701 (aux701.mpr hand)

private theorem c19102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 5 → ¬ v t A B 701 → ¬ v t A B 35 → False := by
  intro p na701 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 34 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na701 (aux701.mpr hand)

private theorem c19103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 5 → ¬ v t A B 701 → ¬ v t A B 20 → False := by
  intro p na701 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 19 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na701 (aux701.mpr hand)

private theorem c19104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux702.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 80 → False := by
  intro p deny
  have mem := ((aux702.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := ((aux702.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux702.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 76 → ¬ v t A B 702 → ¬ v t A B 116 → False := by
  intro p na702 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 44 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na702 (aux702.mpr hand)

private theorem c19113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 76 → ¬ v t A B 702 → ¬ v t A B 106 → False := by
  intro p na702 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na702 (aux702.mpr hand)

private theorem c19114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237288) : v t A B 76 → ¬ v t A B 702 → ¬ v t A B 91 → False := by
  intro p na702 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 19 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237288 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237288 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na702 (aux702.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 237288 i j = true) : False := by
  have agree : Realizes G t 237288 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 237288 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R237288.unsat (v t A B) (show R237288.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 15 (by decide)⟩, ⟨no 16 (by decide), no 18 (by decide)⟩⟩, ⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨no 22 (by decide), no 30 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 31 (by decide), no 32 (by decide)⟩, ⟨no 33 (by decide), no 34 (by decide)⟩⟩, ⟨⟨no 36 (by decide), no 40 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩⟩, ⟨⟨⟨no 43 (by decide), no 44 (by decide)⟩, ⟨no 45 (by decide), no 46 (by decide)⟩⟩, ⟨⟨no 47 (by decide), no 48 (by decide)⟩, ⟨row340 h.agree (rest t A B), row341 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row345 h.agree (rest t A B), row411 h.agree (rest t A B)⟩, ⟨row412 h.agree (rest t A B), row457 h.agree (rest t A B)⟩⟩, ⟨⟨row458 h.agree (rest t A B), row479 h.agree (rest t A B)⟩, ⟨row531 h.agree (rest t A B), row532 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row547 h.agree (rest t A B), row596 h.agree (rest t A B)⟩, ⟨row599 h.agree (rest t A B), row611 h.agree (rest t A B)⟩⟩, ⟨⟨row715 h.agree (rest t A B), row716 h.agree (rest t A B)⟩, ⟨row789 h.agree (rest t A B), row790 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row795 h.agree (rest t A B), row861 h.agree (rest t A B)⟩, ⟨row862 h.agree (rest t A B), row873 h.agree (rest t A B)⟩⟩, ⟨⟨row915 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row916 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row917 h.agree (rest t A B), row918 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row922 h.agree (rest t A B), row989 h.agree (rest t A B)⟩, ⟨row990 h.agree (rest t A B), row1061 h.agree (rest t A B)⟩⟩, ⟨⟨row1062 h.agree (rest t A B), row1107 h.agree (rest t A B)⟩, ⟨row1108 h.agree (rest t A B), row1171 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1177 h.agree (rest t A B), row1178 h.agree (rest t A B)⟩, ⟨row1182 h.agree (rest t A B), row1205 h.agree (rest t A B)⟩⟩, ⟨⟨row1277 h.agree (rest t A B), row1278 h.agree (rest t A B)⟩, ⟨row1365 h.agree (rest t A B), row1366 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1439 h.agree (rest t A B), row1440 h.agree (rest t A B)⟩, ⟨row1493 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1494 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1495 h.agree (rest t A B), row1496 h.agree (rest t A B)⟩, ⟨row1554 h.agree (rest t A B), row1555 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1556 h.agree (rest t A B), row1623 h.agree (rest t A B)⟩, ⟨row1624 h.agree (rest t A B), row1633 h.agree (rest t A B)⟩⟩, ⟨⟨row1634 h.agree (rest t A B), row1691 h.agree (rest t A B)⟩, ⟨row1692 h.agree (rest t A B), row1746 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1747 h.agree (rest t A B), row1748 h.agree (rest t A B)⟩, ⟨row1761 h.agree (rest t A B), row1811 h.agree (rest t A B)⟩⟩, ⟨⟨row1812 h.agree (rest t A B), row1813 h.agree (rest t A B)⟩, ⟨row1908 h.agree (rest t A B), row1910 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1911 h.agree (rest t A B), row1939 h.agree (rest t A B)⟩, ⟨row1985 h.agree (rest t A B), row1986 h.agree (rest t A B)⟩⟩, ⟨⟨row1987 h.agree (rest t A B), row2055 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2056 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3315 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3391 h.agree (rest t A B), row3459 h.agree (rest t A B)⟩, ⟨row3533 h.agree (rest t A B), row3587 h.agree (rest t A B)⟩⟩, ⟨⟨row3595 h.agree (rest t A B), row3597 h.agree (rest t A B)⟩, ⟨row3671 h.agree (rest t A B), row3729 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3731 h.agree (rest t A B), row3733 h.agree (rest t A B)⟩, ⟨row3851 h.agree (rest t A B), row3917 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3919 h.agree (rest t A B), row3920 h.agree (rest t A B)⟩, ⟨row3981 h.agree (rest t A B), row3982 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4062 h.agree (rest t A B), row4063 h.agree (rest t A B)⟩, ⟨row4064 h.agree (rest t A B), row4115 h.agree (rest t A B)⟩⟩, ⟨⟨row4116 h.agree (rest t A B), row4178 h.agree (rest t A B)⟩, ⟨row4179 h.agree (rest t A B), row4245 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row4246 h.agree (rest t A B), row4330 h.agree (rest t A B)⟩, ⟨row4333 h.agree (rest t A B), row4429 h.agree (rest t A B)⟩⟩, ⟨⟨row4430 h.agree (rest t A B), row4497 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4498 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4499 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4500 h.agree (rest t A B), row4501 h.agree (rest t A B)⟩, ⟨row4551 h.agree (rest t A B), row4553 h.agree (rest t A B)⟩⟩, ⟨⟨row4555 h.agree (rest t A B), row4569 h.agree (rest t A B)⟩, ⟨row4573 h.agree (rest t A B), row4574 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4641 h.agree (rest t A B), row4642 h.agree (rest t A B)⟩, ⟨row4643 h.agree (rest t A B), row4644 h.agree (rest t A B)⟩⟩, ⟨⟨row4647 h.agree (rest t A B), row4703 h.agree (rest t A B)⟩, ⟨row4715 h.agree (rest t A B), row4717 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4718 h.agree (rest t A B), row4771 h.agree (rest t A B)⟩, ⟨row4772 h.agree (rest t A B), row4773 h.agree (rest t A B)⟩⟩, ⟨⟨row4779 h.agree (rest t A B), row4781 h.agree (rest t A B)⟩, ⟨row4853 h.agree (rest t A B), row4855 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4856 h.agree (rest t A B), row4871 h.agree (rest t A B)⟩, ⟨row4913 h.agree (rest t A B), row4914 h.agree (rest t A B)⟩⟩, ⟨⟨row4916 h.agree (rest t A B), row4917 h.agree (rest t A B)⟩, ⟨row4919 h.agree (rest t A B), row4920 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5033 h.agree (rest t A B), row5035 h.agree (rest t A B)⟩, ⟨row5036 h.agree (rest t A B), row5051 h.agree (rest t A B)⟩⟩, ⟨⟨row5101 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5102 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6319 h.agree (rest t A B), row6321 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6322 h.agree (rest t A B), row6327 h.agree (rest t A B)⟩, ⟨row6379 h.agree (rest t A B), row6381 h.agree (rest t A B)⟩⟩, ⟨⟨row6382 h.agree (rest t A B), row6440 h.agree (rest t A B)⟩, ⟨row6449 h.agree (rest t A B), row6450 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6461 h.agree (rest t A B), row6521 h.agree (rest t A B)⟩, ⟨row6523 h.agree (rest t A B), row6524 h.agree (rest t A B)⟩⟩, ⟨⟨row6581 h.agree (rest t A B), row6582 h.agree (rest t A B)⟩, ⟨row6653 h.agree (rest t A B), row6654 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6664 h.agree (rest t A B), row6719 h.agree (rest t A B)⟩, ⟨row6727 h.agree (rest t A B), row6729 h.agree (rest t A B)⟩⟩, ⟨⟨row6730 h.agree (rest t A B), row6736 h.agree (rest t A B)⟩, ⟨row6809 h.agree (rest t A B), row6810 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6813 h.agree (rest t A B), row6814 h.agree (rest t A B)⟩, ⟨row6831 h.agree (rest t A B), row6891 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6892 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6893 h.agree (rest t A B)⟩, ⟨row6894 h.agree (rest t A B), row6895 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6896 h.agree (rest t A B), row6953 h.agree (rest t A B)⟩, ⟨row6954 h.agree (rest t A B), row6963 h.agree (rest t A B)⟩⟩, ⟨⟨row6964 h.agree (rest t A B), row7035 h.agree (rest t A B)⟩, ⟨row7036 h.agree (rest t A B), row7037 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7038 h.agree (rest t A B), row7095 h.agree (rest t A B)⟩, ⟨row7096 h.agree (rest t A B), row7097 h.agree (rest t A B)⟩⟩, ⟨⟨row7098 h.agree (rest t A B), row7155 h.agree (rest t A B)⟩, ⟨row7156 h.agree (rest t A B), row7170 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7227 h.agree (rest t A B), row7228 h.agree (rest t A B)⟩, ⟨row7318 h.agree (rest t A B), row7319 h.agree (rest t A B)⟩⟩, ⟨⟨row7320 h.agree (rest t A B), row7326 h.agree (rest t A B)⟩, ⟨row7327 h.agree (rest t A B), row7328 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7383 h.agree (rest t A B), row7384 h.agree (rest t A B)⟩, ⟨row7386 h.agree (rest t A B), row7389 h.agree (rest t A B)⟩⟩, ⟨⟨row7390 h.agree (rest t A B), row7406 h.agree (rest t A B)⟩, ⟨row7465 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7466 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row9329 h.agree (rest t A B), row9330 h.agree (rest t A B)⟩, ⟨row9382 h.agree (rest t A B), row9391 h.agree (rest t A B)⟩⟩, ⟨⟨row9392 h.agree (rest t A B), row9472 h.agree (rest t A B)⟩, ⟨row9473 h.agree (rest t A B), row9474 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9525 h.agree (rest t A B), row9526 h.agree (rest t A B)⟩, ⟨row9588 h.agree (rest t A B), row9589 h.agree (rest t A B)⟩⟩, ⟨⟨row9594 h.agree (rest t A B), row9655 h.agree (rest t A B)⟩, ⟨row9656 h.agree (rest t A B), row9740 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row9743 h.agree (rest t A B), row9756 h.agree (rest t A B)⟩, ⟨row9839 h.agree (rest t A B), row9840 h.agree (rest t A B)⟩⟩, ⟨⟨row9907 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9908 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9909 h.agree (rest t A B), row9910 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9962 h.agree (rest t A B), row9979 h.agree (rest t A B)⟩, ⟨row9980 h.agree (rest t A B), row10051 h.agree (rest t A B)⟩⟩, ⟨⟨row10052 h.agree (rest t A B), row10054 h.agree (rest t A B)⟩, ⟨row10114 h.agree (rest t A B), row10125 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10126 h.agree (rest t A B), row10181 h.agree (rest t A B)⟩, ⟨row10182 h.agree (rest t A B), row10186 h.agree (rest t A B)⟩⟩, ⟨⟨row10187 h.agree (rest t A B), row10250 h.agree (rest t A B)⟩, ⟨row10263 h.agree (rest t A B), row10264 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10324 h.agree (rest t A B), row10326 h.agree (rest t A B)⟩, ⟨row10327 h.agree (rest t A B), row10329 h.agree (rest t A B)⟩⟩, ⟨⟨row10438 h.agree (rest t A B), row10440 h.agree (rest t A B)⟩, ⟨row10443 h.agree (rest t A B), row10444 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10511 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10512 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11729 h.agree (rest t A B), row11730 h.agree (rest t A B)⟩⟩, ⟨⟨row11731 h.agree (rest t A B), row11732 h.agree (rest t A B)⟩, ⟨row11735 h.agree (rest t A B), row11789 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11790 h.agree (rest t A B), row11793 h.agree (rest t A B)⟩, ⟨row11794 h.agree (rest t A B), row11849 h.agree (rest t A B)⟩⟩, ⟨⟨row11850 h.agree (rest t A B), row11859 h.agree (rest t A B)⟩, ⟨row11860 h.agree (rest t A B), row11869 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11871 h.agree (rest t A B), row11931 h.agree (rest t A B)⟩, ⟨row11932 h.agree (rest t A B), row11933 h.agree (rest t A B)⟩⟩, ⟨⟨row11934 h.agree (rest t A B), row11991 h.agree (rest t A B)⟩, ⟨row11992 h.agree (rest t A B), row11994 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12063 h.agree (rest t A B), row12064 h.agree (rest t A B)⟩, ⟨row12070 h.agree (rest t A B), row12073 h.agree (rest t A B)⟩⟩, ⟨⟨row12074 h.agree (rest t A B), row12129 h.agree (rest t A B)⟩, ⟨row12130 h.agree (rest t A B), row12131 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12135 h.agree (rest t A B), row12136 h.agree (rest t A B)⟩, ⟨row12146 h.agree (rest t A B), row12219 h.agree (rest t A B)⟩⟩, ⟨⟨row12220 h.agree (rest t A B), row12221 h.agree (rest t A B)⟩, ⟨row12222 h.agree (rest t A B), row12224 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12225 h.agree (rest t A B), row12236 h.agree (rest t A B)⟩, ⟨row12237 h.agree (rest t A B), row12301 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12302 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12303 h.agree (rest t A B)⟩, ⟨row12304 h.agree (rest t A B), row12306 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12363 h.agree (rest t A B), row12364 h.agree (rest t A B)⟩, ⟨row12445 h.agree (rest t A B), row12446 h.agree (rest t A B)⟩⟩, ⟨⟨row12447 h.agree (rest t A B), row12448 h.agree (rest t A B)⟩, ⟨row12505 h.agree (rest t A B), row12506 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12507 h.agree (rest t A B), row12508 h.agree (rest t A B)⟩, ⟨row12565 h.agree (rest t A B), row12566 h.agree (rest t A B)⟩⟩, ⟨⟨row12579 h.agree (rest t A B), row12580 h.agree (rest t A B)⟩, ⟨row12637 h.agree (rest t A B), row12638 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12640 h.agree (rest t A B), row12644 h.agree (rest t A B)⟩, ⟨row12647 h.agree (rest t A B), row12703 h.agree (rest t A B)⟩⟩, ⟨⟨row12728 h.agree (rest t A B), row12729 h.agree (rest t A B)⟩, ⟨row12730 h.agree (rest t A B), row12734 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12796 h.agree (rest t A B), row12799 h.agree (rest t A B)⟩, ⟨row12800 h.agree (rest t A B), row12810 h.agree (rest t A B)⟩⟩, ⟨⟨row12812 h.agree (rest t A B), row12875 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12876 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15277 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15278 h.agree (rest t A B), row15337 h.agree (rest t A B)⟩, ⟨row15338 h.agree (rest t A B), row15381 h.agree (rest t A B)⟩⟩, ⟨⟨row15382 h.agree (rest t A B), row15457 h.agree (rest t A B)⟩, ⟨row15459 h.agree (rest t A B), row15460 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15525 h.agree (rest t A B), row15526 h.agree (rest t A B)⟩, ⟨row15601 h.agree (rest t A B), row15603 h.agree (rest t A B)⟩⟩, ⟨⟨row15604 h.agree (rest t A B), row15667 h.agree (rest t A B)⟩, ⟨row15668 h.agree (rest t A B), row15673 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row15674 h.agree (rest t A B), row15747 h.agree (rest t A B)⟩, ⟨row15749 h.agree (rest t A B), row15750 h.agree (rest t A B)⟩⟩, ⟨⟨row15765 h.agree (rest t A B), row15849 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15850 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15851 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15852 h.agree (rest t A B), row15911 h.agree (rest t A B)⟩, ⟨row15912 h.agree (rest t A B), row15967 h.agree (rest t A B)⟩⟩, ⟨⟨row15968 h.agree (rest t A B), row16034 h.agree (rest t A B)⟩, ⟨row16035 h.agree (rest t A B), row16036 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16109 h.agree (rest t A B), row16110 h.agree (rest t A B)⟩, ⟨row16175 h.agree (rest t A B), row16177 h.agree (rest t A B)⟩⟩, ⟨⟨row16178 h.agree (rest t A B), row16252 h.agree (rest t A B)⟩, ⟨row16253 h.agree (rest t A B), row16260 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16320 h.agree (rest t A B), row16323 h.agree (rest t A B)⟩, ⟨row16340 h.agree (rest t A B), row16425 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16426 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17034 h.agree (rest t A B)⟩, ⟨row17035 h.agree (rest t A B), row17036 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17094 h.agree (rest t A B), row17107 h.agree (rest t A B)⟩, ⟨row17108 h.agree (rest t A B), row17109 h.agree (rest t A B)⟩⟩, ⟨⟨row17110 h.agree (rest t A B), row17149 h.agree (rest t A B)⟩, ⟨row17150 h.agree (rest t A B), row17215 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17216 h.agree (rest t A B), row17217 h.agree (rest t A B)⟩, ⟨row17291 h.agree (rest t A B), row17292 h.agree (rest t A B)⟩⟩, ⟨⟨row17357 h.agree (rest t A B), row17358 h.agree (rest t A B)⟩, ⟨row17359 h.agree (rest t A B), row17433 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17440 h.agree (rest t A B), row17441 h.agree (rest t A B)⟩, ⟨row17442 h.agree (rest t A B), row17499 h.agree (rest t A B)⟩⟩, ⟨⟨row17502 h.agree (rest t A B), row17516 h.agree (rest t A B)⟩, ⟨row17519 h.agree (rest t A B), row17607 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row17608 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18194 h.agree (rest t A B)⟩, ⟨row18196 h.agree (rest t A B), row18211 h.agree (rest t A B)⟩⟩, ⟨⟨row18281 h.agree (rest t A B), row18282 h.agree (rest t A B)⟩, ⟨row18291 h.agree (rest t A B), row18355 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row18356 h.agree (rest t A B), row18357 h.agree (rest t A B)⟩, ⟨row18358 h.agree (rest t A B), row18407 h.agree (rest t A B)⟩⟩, ⟨⟨row18408 h.agree (rest t A B), row18409 h.agree (rest t A B)⟩, ⟨row18410 h.agree (rest t A B), row18484 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18485 h.agree (rest t A B), row18486 h.agree (rest t A B)⟩, ⟨row18535 h.agree (rest t A B), row18536 h.agree (rest t A B)⟩⟩, ⟨⟨row18537 h.agree (rest t A B), row18538 h.agree (rest t A B)⟩, ⟨row18611 h.agree (rest t A B), row18612 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18672 h.agree (rest t A B), row18677 h.agree (rest t A B)⟩, ⟨row18678 h.agree (rest t A B), row18745 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row18746 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c18747 h⟩, ⟨c18748 h, c18749⟩⟩⟩, ⟨⟨⟨c18750, c18751⟩, ⟨c18753, c18754⟩⟩, ⟨⟨c18755, c18758⟩, ⟨c18760, c18762⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c18763 h, c18765⟩, ⟨c18767, c18769⟩⟩, ⟨⟨c18771, c18773⟩, ⟨c18774 h, c18775⟩⟩⟩, ⟨⟨⟨c18776 h, c18777⟩, ⟨c18778 h, c18779 h⟩⟩, ⟨⟨c18781, c18782⟩, ⟨c18785, c18786⟩⟩⟩⟩, ⟨⟨⟨⟨c18789, c18791⟩, ⟨c18793, c18794 h⟩⟩, ⟨⟨c18795, c18798⟩, ⟨c18802, c18804⟩⟩⟩, ⟨⟨⟨c18806, c18808⟩, ⟨c18809 h, c18810 h⟩⟩, ⟨⟨c18812, c18813⟩, ⟨c18816, c18817⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c18820, c18821 h⟩, ⟨c18822, c18823 h⟩⟩, ⟨⟨c18824, c18825 h⟩, ⟨c18826, c18827⟩⟩⟩, ⟨⟨⟨c18829, c18831⟩, ⟨c18833, c18836 h⟩⟩, ⟨⟨c18838 h, c18839⟩, ⟨c18840 h, c18841 h⟩⟩⟩⟩, ⟨⟨⟨⟨c18842, c18843⟩, ⟨c18844, c18847⟩⟩, ⟨⟨c18848, c18851⟩, ⟨c18852 h, c18853⟩⟩⟩, ⟨⟨⟨c18854 h, c18855⟩, ⟨c18856 h, c18857⟩⟩, ⟨⟨c18860, c18864⟩, ⟨c18871 h, c18873 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c18875 h, c18877 h⟩, ⟨c18879 h, c18880 h⟩⟩, ⟨⟨c18977, c18978⟩, ⟨c18980, c18982⟩⟩⟩, ⟨⟨⟨c18985 h, c18986 h⟩, ⟨c18987 h, c18988⟩⟩, ⟨⟨c18989, c18991⟩, ⟨c18993, c18996 h⟩⟩⟩⟩, ⟨⟨⟨⟨c18997 h, c18998 h⟩, ⟨c18999, c19032⟩⟩, ⟨⟨c19040, c19043 h⟩, ⟨c19093, c19094⟩⟩⟩, ⟨⟨⟨c19096, c19098⟩, ⟨c19101 h, c19102 h⟩⟩, ⟨⟨c19103 h, c19104⟩, ⟨c19105, c19107⟩⟩⟩⟩⟩⟩, ⟨⟨c19109, c19112 h⟩, ⟨c19113 h, c19114 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble237288
