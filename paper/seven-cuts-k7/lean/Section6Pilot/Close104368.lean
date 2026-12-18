import Section6Pilot.Attach104368
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch06
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104368
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104368 Attach104368 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 633 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 634 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3
  | 635 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5
  | 636 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 639 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 640 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3
  | 641 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5
  | 642 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 643 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4
  | 644 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6
  | 645 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 646 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3
  | 647 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6
  | 648 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 649 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4
  | 650 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5
  | 651 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 654 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 675 => ordFull t A {3,5,6} {0,1,2} 4 0
  | 676 => ordFull t B {3,5,6} {0,1,2} 4 0
  | 677 => endFull t A B {0,1,2} {4,5,6} 3 4
  | 684 => ordFull t A {0,1,2} {4,5,6} 3 5
  | 685 => ordFull t A {0,1,2} {4,5,6} 3 6
  | 686 => endFull t B A {0,1,2} {4,5,6} 3 4
  | 693 => ordFull t B {0,1,2} {4,5,6} 3 5
  | 694 => ordFull t B {0,1,2} {4,5,6} 3 6
  | 695 => ordFull t A {4,5,6} {0,1,2} 3 0
  | 696 => ordFull t B {4,5,6} {0,1,2} 3 0
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104368.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104368.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104368.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104368.val Selector.valuation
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

private theorem aux633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 633 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 633 (by decide)]
  rfl

private theorem aux634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 634 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 634 (by decide)]
  rfl

private theorem aux635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 635 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 635 (by decide)]
  rfl

private theorem aux636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 636 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 636 (by decide)]
  rfl

private theorem aux639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 639 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 639 (by decide)]
  rfl

private theorem aux640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 640 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 640 (by decide)]
  rfl

private theorem aux641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 641 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 641 (by decide)]
  rfl

private theorem aux642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 642 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 642 (by decide)]
  rfl

private theorem aux643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 643 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 643 (by decide)]
  rfl

private theorem aux644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 644 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 644 (by decide)]
  rfl

private theorem aux645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 645 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 645 (by decide)]
  rfl

private theorem aux646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 646 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 646 (by decide)]
  rfl

private theorem aux647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 647 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 647 (by decide)]
  rfl

private theorem aux648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 648 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 648 (by decide)]
  rfl

private theorem aux649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 649 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 649 (by decide)]
  rfl

private theorem aux650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 650 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 650 (by decide)]
  rfl

private theorem aux651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 651 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 651 (by decide)]
  rfl

private theorem aux654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 654 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 654 (by decide)]
  rfl

private theorem aux675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 675 ↔ ordFull t A {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 675 (by decide)]
  rfl

private theorem aux676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 676 ↔ ordFull t B {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 676 (by decide)]
  rfl

private theorem aux677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 677 ↔ endFull t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 677 (by decide)]
  rfl

private theorem aux684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 684 ↔ ordFull t A {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 684 (by decide)]
  rfl

private theorem aux685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 685 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 685 (by decide)]
  rfl

private theorem aux686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 686 ↔ endFull t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 686 (by decide)]
  rfl

private theorem aux693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 693 ↔ ordFull t B {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 693 (by decide)]
  rfl

private theorem aux694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 694 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 694 (by decide)]
  rfl

private theorem aux695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 695 ↔ ordFull t A {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 695 (by decide)]
  rfl

private theorem aux696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 696 ↔ ordFull t B {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach104368.val Selector.valuation
  rw [Membership.selector 696 (by decide)]
  rfl

private theorem c22988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 633 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux633.mpr h3)

private theorem c22990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 633 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux633.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 633 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux633.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 633 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux633.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 634 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux634.mp p).1)

private theorem c23000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 634 → ¬ v t A B 93 → ¬ v t A B 96 → ¬ v t A B 99 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 72) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [93, 96, 99] (by decide +kernel) (aux634.mp p).2

private theorem c23001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 635 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux635.mp p).1)

private theorem c23002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 635 → ¬ v t A B 93 → ¬ v t A B 97 → ¬ v t A B 101 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [93, 97, 101] (by decide +kernel) (aux635.mp p).2

private theorem c23003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 633 → ¬ v t A B 634 → ¬ v t A B 635 → ¬ v t A B 93 → False := by
  intro p n0 n1 nb
  rcases (aux633.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux634.mpr hp)
  · exact n1 (aux635.mpr hq)

private theorem c23004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 636 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux636.mpr h3)

private theorem c23005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 636 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux636.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c23008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 636 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux636.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c23012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 636 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux636.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c23019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 94 → ¬ v t A B 100 → ¬ v t A B 95 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c23020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 94 → ¬ v t A B 100 → ¬ v t A B 93 → ¬ v t A B 639 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux639.mpr h3)

private theorem c23021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux639.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c23023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux639.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c23027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux639.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c23030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 640 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux640.mp p).1)

private theorem c23032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 641 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux641.mp p).1)

private theorem c23034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 640 → ¬ v t A B 641 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux639.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux640.mpr hp)
  · exact n1 (aux641.mpr hq)

private theorem c23035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 94 → ¬ v t A B 95 → ¬ v t A B 97 → ¬ v t A B 642 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux642.mpr h3)

private theorem c23036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux642.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c23039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux642.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c23043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux642.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c23045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 643 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux643.mp p).1)

private theorem c23047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 644 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux644.mp p).1)

private theorem c23049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 643 → ¬ v t A B 644 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux642.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux643.mpr hp)
  · exact n1 (aux644.mpr hq)

private theorem c23050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c23051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 645 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux645.mpr h3)

private theorem c23055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux645.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c23059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux645.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c23061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 646 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux646.mp p).1)

private theorem c23063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux647.mp p).1)

private theorem c23065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 646 → ¬ v t A B 647 → ¬ v t A B 93 → False := by
  intro p n0 n1 nb
  rcases (aux645.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux646.mpr hp)
  · exact n1 (aux647.mpr hq)

private theorem c23066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 648 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux648.mpr h3)

private theorem c23069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c23073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c23076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux649.mp p).1)

private theorem c23078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux650.mp p).1)

private theorem c23080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 649 → ¬ v t A B 650 → ¬ v t A B 97 → False := by
  intro p n0 n1 nb
  rcases (aux648.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux649.mpr hp)
  · exact n1 (aux650.mpr hq)

private theorem c23081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 96 → ¬ v t A B 98 → ¬ v t A B 99 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c23082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 96 → ¬ v t A B 98 → ¬ v t A B 93 → ¬ v t A B 651 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux651.mpr h3)

private theorem c23083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux651.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c23097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 96 → ¬ v t A B 99 → ¬ v t A B 97 → ¬ v t A B 654 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux654.mpr h3)

private theorem c23100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c23104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c23105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c23112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 37 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((litPat false 36 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c23114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 129 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((litPat true 36 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c23116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 42 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((litPat false 41 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c23118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 134 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((litPat true 41 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c23122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 5 → ¬ v t A B 8 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c23123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 97 → ¬ v t A B 100 → ¬ v t A B 98 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c23218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 47 → False := by
  intro p deny
  have mem := (aux675.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 46 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux675.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux675.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux675.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 1 → ¬ v t A B 675 → ¬ v t A B 47 → False := by
  intro p na675 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 46 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na675 (aux675.mpr hand)

private theorem c23227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 1 → ¬ v t A B 675 → ¬ v t A B 27 → False := by
  intro p na675 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 26 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na675 (aux675.mpr hand)

private theorem c23228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 1 → ¬ v t A B 675 → ¬ v t A B 12 → False := by
  intro p na675 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na675 (aux675.mpr hand)

private theorem c23229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 139 → False := by
  intro p deny
  have mem := (aux676.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 46 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := ((aux676.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 99 → False := by
  intro p deny
  have mem := ((aux676.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 95 → False := by
  intro p deny
  have mem := ((aux676.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 93 → ¬ v t A B 676 → ¬ v t A B 139 → False := by
  intro p na676 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 46 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na676 (aux676.mpr hand)

private theorem c23238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 93 → ¬ v t A B 676 → ¬ v t A B 119 → False := by
  intro p na676 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 26 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na676 (aux676.mpr hand)

private theorem c23239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 93 → ¬ v t A B 676 → ¬ v t A B 104 → False := by
  intro p na676 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na676 (aux676.mpr hand)

private theorem c23240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux677.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux684.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 685 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux685.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 5 → ¬ v t A B 677 → ¬ v t A B 684 → ¬ v t A B 685 → ¬ v t A B 9 → False := by
  intro p na677 na684 na685 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104368 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104368 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na677 (aux677.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104368 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na684 (aux684.mpr hand)
    · exact na685 (aux685.mpr hand)

private theorem c23287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := (aux686.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux693.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 694 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux694.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 97 → ¬ v t A B 686 → ¬ v t A B 693 → ¬ v t A B 694 → ¬ v t A B 101 → False := by
  intro p na686 na693 na694 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104368 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104368 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na686 (aux686.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104368 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na693 (aux693.mpr hand)
    · exact na694 (aux694.mpr hand)

private theorem c23334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := (aux695.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 50 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux695.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux695.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux695.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 5 → ¬ v t A B 695 → ¬ v t A B 51 → False := by
  intro p na695 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 50 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na695 (aux695.mpr hand)

private theorem c23343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 5 → ¬ v t A B 695 → ¬ v t A B 31 → False := by
  intro p na695 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na695 (aux695.mpr hand)

private theorem c23344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 5 → ¬ v t A B 695 → ¬ v t A B 17 → False := by
  intro p na695 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na695 (aux695.mpr hand)

private theorem c23345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 143 → False := by
  intro p deny
  have mem := (aux696.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 50 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := ((aux696.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 100 → False := by
  intro p deny
  have mem := ((aux696.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux696.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c23353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 97 → ¬ v t A B 696 → ¬ v t A B 143 → False := by
  intro p na696 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 50 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na696 (aux696.mpr hand)

private theorem c23354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 97 → ¬ v t A B 696 → ¬ v t A B 123 → False := by
  intro p na696 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na696 (aux696.mpr hand)

private theorem c23355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104368) : v t A B 97 → ¬ v t A B 696 → ¬ v t A B 109 → False := by
  intro p na696 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104368 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104368 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na696 (aux696.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104368 i j = true) : False := by
  have agree : Realizes G t 104368 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104368 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104368.unsat (v t A B) (show R104368.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 16 (by decide), no 19 (by decide)⟩, ⟨no 20 (by decide), no 26 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 27 (by decide), no 28 (by decide)⟩, ⟨no 29 (by decide), no 30 (by decide)⟩⟩, ⟨⟨no 31 (by decide), no 46 (by decide)⟩, ⟨no 50 (by decide), row458 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row459 h.agree (rest t A B), row460 h.agree (rest t A B)⟩, ⟨row461 h.agree (rest t A B), row462 h.agree (rest t A B)⟩⟩, ⟨⟨row463 h.agree (rest t A B), row465 h.agree (rest t A B)⟩, ⟨row467 h.agree (rest t A B), row478 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row548 h.agree (rest t A B), row549 h.agree (rest t A B)⟩, ⟨row642 h.agree (rest t A B), row643 h.agree (rest t A B)⟩⟩, ⟨⟨row740 h.agree (rest t A B), row741 h.agree (rest t A B)⟩, ⟨row742 h.agree (rest t A B), row743 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row878 h.agree (rest t A B), row879 h.agree (rest t A B)⟩, ⟨row880 h.agree (rest t A B), row881 h.agree (rest t A B)⟩⟩, ⟨⟨row883 h.agree (rest t A B), row885 h.agree (rest t A B)⟩, ⟨row886 h.agree (rest t A B), row890 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row891 h.agree (rest t A B), row893 h.agree (rest t A B)⟩, ⟨row899 h.agree (rest t A B), row901 h.agree (rest t A B)⟩⟩, ⟨⟨row903 h.agree (rest t A B), row904 h.agree (rest t A B)⟩, ⟨row912 h.agree (rest t A B), row914 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1016 h.agree (rest t A B), row1017 h.agree (rest t A B)⟩, ⟨row1018 h.agree (rest t A B), row1019 h.agree (rest t A B)⟩⟩, ⟨⟨row1114 h.agree (rest t A B), row1115 h.agree (rest t A B)⟩, ⟨row1116 h.agree (rest t A B), row1117 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1216 h.agree (rest t A B), row1217 h.agree (rest t A B)⟩, ⟨row1292 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1293 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1294 h.agree (rest t A B), row1295 h.agree (rest t A B)⟩, ⟨row1297 h.agree (rest t A B), row1298 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1305 h.agree (rest t A B), row1314 h.agree (rest t A B)⟩, ⟨row1384 h.agree (rest t A B), row1385 h.agree (rest t A B)⟩⟩, ⟨⟨row1478 h.agree (rest t A B), row1479 h.agree (rest t A B)⟩, ⟨row1576 h.agree (rest t A B), row1577 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1579 h.agree (rest t A B), row1714 h.agree (rest t A B)⟩, ⟨row1715 h.agree (rest t A B), row1719 h.agree (rest t A B)⟩⟩, ⟨⟨row1721 h.agree (rest t A B), row1722 h.agree (rest t A B)⟩, ⟨row1726 h.agree (rest t A B), row1728 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1748 h.agree (rest t A B), row1852 h.agree (rest t A B)⟩, ⟨row1853 h.agree (rest t A B), row1855 h.agree (rest t A B)⟩⟩, ⟨⟨row1950 h.agree (rest t A B), row1951 h.agree (rest t A B)⟩, ⟨row2052 h.agree (rest t A B), row2053 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2128 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2129 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2938 h.agree (rest t A B), row2939 h.agree (rest t A B)⟩⟩, ⟨⟨row3020 h.agree (rest t A B), row3021 h.agree (rest t A B)⟩, ⟨row3120 h.agree (rest t A B), row3123 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3202 h.agree (rest t A B), row3203 h.agree (rest t A B)⟩, ⟨row3281 h.agree (rest t A B), row3296 h.agree (rest t A B)⟩⟩, ⟨⟨row3366 h.agree (rest t A B), row3367 h.agree (rest t A B)⟩, ⟨row3509 h.agree (rest t A B), row3521 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3528 h.agree (rest t A B), row3531 h.agree (rest t A B)⟩, ⟨row3634 h.agree (rest t A B), row3635 h.agree (rest t A B)⟩⟩, ⟨⟨row3748 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3749 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3750 h.agree (rest t A B), row3751 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3816 h.agree (rest t A B), row3818 h.agree (rest t A B)⟩, ⟨row3819 h.agree (rest t A B), row3861 h.agree (rest t A B)⟩⟩, ⟨⟨row3924 h.agree (rest t A B), row3925 h.agree (rest t A B)⟩, ⟨row3926 h.agree (rest t A B), row3927 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3998 h.agree (rest t A B), row3999 h.agree (rest t A B)⟩, ⟨row4026 h.agree (rest t A B), row4027 h.agree (rest t A B)⟩⟩, ⟨⟨row4089 h.agree (rest t A B), row4090 h.agree (rest t A B)⟩, ⟨row4091 h.agree (rest t A B), row4096 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4097 h.agree (rest t A B), row4190 h.agree (rest t A B)⟩, ⟨row4191 h.agree (rest t A B), row4216 h.agree (rest t A B)⟩⟩, ⟨⟨row4217 h.agree (rest t A B), row4311 h.agree (rest t A B)⟩, ⟨row4312 h.agree (rest t A B), row4313 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4317 h.agree (rest t A B), row4318 h.agree (rest t A B)⟩, ⟨row4322 h.agree (rest t A B), row4334 h.agree (rest t A B)⟩⟩, ⟨⟨row4335 h.agree (rest t A B), row4449 h.agree (rest t A B)⟩, ⟨row4450 h.agree (rest t A B), row4451 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4474 h.agree (rest t A B), row4475 h.agree (rest t A B)⟩, ⟨row4538 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4539 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4544 h.agree (rest t A B), row4545 h.agree (rest t A B)⟩, ⟨row4622 h.agree (rest t A B), row4623 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4624 h.agree (rest t A B), row4625 h.agree (rest t A B)⟩, ⟨row4753 h.agree (rest t A B), row4754 h.agree (rest t A B)⟩⟩, ⟨⟨row4755 h.agree (rest t A B), row4880 h.agree (rest t A B)⟩, ⟨row4881 h.agree (rest t A B), row4930 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5003 h.agree (rest t A B), row5005 h.agree (rest t A B)⟩, ⟨row5010 h.agree (rest t A B), row5011 h.agree (rest t A B)⟩⟩, ⟨⟨row5090 h.agree (rest t A B), row5091 h.agree (rest t A B)⟩, ⟨row5108 h.agree (rest t A B), row5109 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5172 h.agree (rest t A B), row5173 h.agree (rest t A B)⟩, ⟨row5174 h.agree (rest t A B), row5175 h.agree (rest t A B)⟩⟩, ⟨⟨row5184 h.agree (rest t A B), row5196 h.agree (rest t A B)⟩, ⟨row5318 h.agree (rest t A B), row5319 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5320 h.agree (rest t A B), row5321 h.agree (rest t A B)⟩, ⟨row5340 h.agree (rest t A B), row5341 h.agree (rest t A B)⟩⟩, ⟨⟨row5402 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5403 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5405 h.agree (rest t A B), row5485 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5587 h.agree (rest t A B), row5669 h.agree (rest t A B)⟩, ⟨row5751 h.agree (rest t A B), row5833 h.agree (rest t A B)⟩⟩, ⟨⟨row5995 h.agree (rest t A B), row6099 h.agree (rest t A B)⟩, ⟨row6215 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6216 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6217 h.agree (rest t A B), row6282 h.agree (rest t A B)⟩, ⟨row6283 h.agree (rest t A B), row6390 h.agree (rest t A B)⟩⟩, ⟨⟨row6391 h.agree (rest t A B), row6464 h.agree (rest t A B)⟩, ⟨row6465 h.agree (rest t A B), row6557 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6562 h.agree (rest t A B), row6566 h.agree (rest t A B)⟩, ⟨row6657 h.agree (rest t A B), row6682 h.agree (rest t A B)⟩⟩, ⟨⟨row6776 h.agree (rest t A B), row6783 h.agree (rest t A B)⟩, ⟨row6915 h.agree (rest t A B), row6916 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7004 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7005 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7010 h.agree (rest t A B), row7011 h.agree (rest t A B)⟩⟩, ⟨⟨row7088 h.agree (rest t A B), row7089 h.agree (rest t A B)⟩, ⟨row7090 h.agree (rest t A B), row7144 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7218 h.agree (rest t A B), row7219 h.agree (rest t A B)⟩, ⟨row7220 h.agree (rest t A B), row7346 h.agree (rest t A B)⟩⟩, ⟨⟨row7347 h.agree (rest t A B), row7470 h.agree (rest t A B)⟩, ⟨row7471 h.agree (rest t A B), row7476 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7480 h.agree (rest t A B), row7556 h.agree (rest t A B)⟩, ⟨row7557 h.agree (rest t A B), row7574 h.agree (rest t A B)⟩⟩, ⟨⟨row7640 h.agree (rest t A B), row7644 h.agree (rest t A B)⟩, ⟨row7645 h.agree (rest t A B), row7650 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7652 h.agree (rest t A B), row7784 h.agree (rest t A B)⟩, ⟨row7785 h.agree (rest t A B), row7786 h.agree (rest t A B)⟩⟩, ⟨⟨row7804 h.agree (rest t A B), row7868 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7869 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7872 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7873 h.agree (rest t A B), row7874 h.agree (rest t A B)⟩, ⟨row7875 h.agree (rest t A B), row7958 h.agree (rest t A B)⟩⟩, ⟨⟨row7959 h.agree (rest t A B), row7964 h.agree (rest t A B)⟩, ⟨row7965 h.agree (rest t A B), row8052 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row8053 h.agree (rest t A B), row8058 h.agree (rest t A B)⟩, ⟨row8059 h.agree (rest t A B), row8146 h.agree (rest t A B)⟩⟩, ⟨⟨row8147 h.agree (rest t A B), row8148 h.agree (rest t A B)⟩, ⟨row8149 h.agree (rest t A B), row8216 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8217 h.agree (rest t A B), row8336 h.agree (rest t A B)⟩, ⟨row8337 h.agree (rest t A B), row8340 h.agree (rest t A B)⟩⟩, ⟨⟨row8344 h.agree (rest t A B), row8345 h.agree (rest t A B)⟩, ⟨row8347 h.agree (rest t A B), row8356 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8456 h.agree (rest t A B), row8457 h.agree (rest t A B)⟩, ⟨row8459 h.agree (rest t A B), row8460 h.agree (rest t A B)⟩⟩, ⟨⟨row8464 h.agree (rest t A B), row8465 h.agree (rest t A B)⟩, ⟨row8466 h.agree (rest t A B), row8576 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8577 h.agree (rest t A B), row8578 h.agree (rest t A B)⟩, ⟨row8579 h.agree (rest t A B), row8581 h.agree (rest t A B)⟩⟩, ⟨⟨row8588 h.agree (rest t A B), row8590 h.agree (rest t A B)⟩, ⟨row8599 h.agree (rest t A B), row8600 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8674 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8675 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9484 h.agree (rest t A B), row9485 h.agree (rest t A B)⟩⟩, ⟨⟨row9552 h.agree (rest t A B), row9553 h.agree (rest t A B)⟩, ⟨row9660 h.agree (rest t A B), row9661 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9732 h.agree (rest t A B), row9733 h.agree (rest t A B)⟩, ⟨row9822 h.agree (rest t A B), row9823 h.agree (rest t A B)⟩⟩, ⟨⟨row9828 h.agree (rest t A B), row9829 h.agree (rest t A B)⟩, ⟨row9924 h.agree (rest t A B), row9925 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9950 h.agree (rest t A B), row9951 h.agree (rest t A B)⟩, ⟨row10044 h.agree (rest t A B), row10046 h.agree (rest t A B)⟩⟩, ⟨⟨row10047 h.agree (rest t A B), row10050 h.agree (rest t A B)⟩, ⟨row10064 h.agree (rest t A B), row10065 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10184 h.agree (rest t A B), row10185 h.agree (rest t A B)⟩, ⟨row10208 h.agree (rest t A B), row10209 h.agree (rest t A B)⟩⟩, ⟨⟨row10272 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10273 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10274 h.agree (rest t A B), row10275 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10356 h.agree (rest t A B), row10357 h.agree (rest t A B)⟩, ⟨row10458 h.agree (rest t A B), row10459 h.agree (rest t A B)⟩⟩, ⟨⟨row10538 h.agree (rest t A B), row10539 h.agree (rest t A B)⟩, ⟨row10614 h.agree (rest t A B), row10618 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10619 h.agree (rest t A B), row10702 h.agree (rest t A B)⟩, ⟨row10703 h.agree (rest t A B), row10850 h.agree (rest t A B)⟩⟩, ⟨⟨row10862 h.agree (rest t A B), row10863 h.agree (rest t A B)⟩, ⟨row10969 h.agree (rest t A B), row10970 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10971 h.agree (rest t A B), row11084 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11085 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11090 h.agree (rest t A B)⟩⟩, ⟨⟨row11091 h.agree (rest t A B), row11168 h.agree (rest t A B)⟩, ⟨row11170 h.agree (rest t A B), row11171 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11190 h.agree (rest t A B), row11191 h.agree (rest t A B)⟩, ⟨row11258 h.agree (rest t A B), row11259 h.agree (rest t A B)⟩⟩, ⟨⟨row11384 h.agree (rest t A B), row11385 h.agree (rest t A B)⟩, ⟨row11402 h.agree (rest t A B), row11403 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11466 h.agree (rest t A B), row11467 h.agree (rest t A B)⟩, ⟨row11468 h.agree (rest t A B), row11471 h.agree (rest t A B)⟩⟩, ⟨⟨row11472 h.agree (rest t A B), row11554 h.agree (rest t A B)⟩, ⟨row11555 h.agree (rest t A B), row11604 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11605 h.agree (rest t A B), row11676 h.agree (rest t A B)⟩, ⟨row11678 h.agree (rest t A B), row11679 h.agree (rest t A B)⟩⟩, ⟨⟨row11682 h.agree (rest t A B), row11696 h.agree (rest t A B)⟩, ⟨row11697 h.agree (rest t A B), row11822 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11823 h.agree (rest t A B), row11824 h.agree (rest t A B)⟩, ⟨row11825 h.agree (rest t A B), row11881 h.agree (rest t A B)⟩⟩, ⟨⟨row11948 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11949 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11950 h.agree (rest t A B), row11951 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12016 h.agree (rest t A B), row12019 h.agree (rest t A B)⟩, ⟨row12060 h.agree (rest t A B), row12061 h.agree (rest t A B)⟩⟩, ⟨⟨row12124 h.agree (rest t A B), row12125 h.agree (rest t A B)⟩, ⟨row12198 h.agree (rest t A B), row12224 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row12225 h.agree (rest t A B), row12288 h.agree (rest t A B)⟩, ⟨row12289 h.agree (rest t A B), row12292 h.agree (rest t A B)⟩⟩, ⟨⟨row12294 h.agree (rest t A B), row12390 h.agree (rest t A B)⟩, ⟨row12391 h.agree (rest t A B), row12416 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12417 h.agree (rest t A B), row12510 h.agree (rest t A B)⟩, ⟨row12511 h.agree (rest t A B), row12513 h.agree (rest t A B)⟩⟩, ⟨⟨row12518 h.agree (rest t A B), row12522 h.agree (rest t A B)⟩, ⟨row12525 h.agree (rest t A B), row12528 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12648 h.agree (rest t A B), row12651 h.agree (rest t A B)⟩, ⟨row12672 h.agree (rest t A B), row12673 h.agree (rest t A B)⟩⟩, ⟨⟨row12738 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12739 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12740 h.agree (rest t A B), row12741 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12820 h.agree (rest t A B), row12821 h.agree (rest t A B)⟩, ⟨row12922 h.agree (rest t A B), row12923 h.agree (rest t A B)⟩⟩, ⟨⟨row13004 h.agree (rest t A B), row13005 h.agree (rest t A B)⟩, ⟨row13079 h.agree (rest t A B), row13098 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13168 h.agree (rest t A B), row13169 h.agree (rest t A B)⟩, ⟨row13309 h.agree (rest t A B), row13332 h.agree (rest t A B)⟩⟩, ⟨⟨row13342 h.agree (rest t A B), row13434 h.agree (rest t A B)⟩, ⟨row13435 h.agree (rest t A B), row13550 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row13551 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13556 h.agree (rest t A B)⟩, ⟨row13557 h.agree (rest t A B), row13634 h.agree (rest t A B)⟩⟩, ⟨⟨row13635 h.agree (rest t A B), row13637 h.agree (rest t A B)⟩, ⟨row13654 h.agree (rest t A B), row13655 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13722 h.agree (rest t A B), row13723 h.agree (rest t A B)⟩, ⟨row13725 h.agree (rest t A B), row13850 h.agree (rest t A B)⟩⟩, ⟨⟨row13851 h.agree (rest t A B), row13868 h.agree (rest t A B)⟩, ⟨row13869 h.agree (rest t A B), row13933 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13934 h.agree (rest t A B), row13939 h.agree (rest t A B)⟩, ⟨row14020 h.agree (rest t A B), row14021 h.agree (rest t A B)⟩⟩, ⟨⟨row14069 h.agree (rest t A B), row14142 h.agree (rest t A B)⟩, ⟨row14143 h.agree (rest t A B), row14145 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14150 h.agree (rest t A B), row14154 h.agree (rest t A B)⟩, ⟨row14160 h.agree (rest t A B), row14161 h.agree (rest t A B)⟩⟩, ⟨⟨row14288 h.agree (rest t A B), row14289 h.agree (rest t A B)⟩, ⟨row14291 h.agree (rest t A B), row14414 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row14415 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14418 h.agree (rest t A B)⟩, ⟨row14419 h.agree (rest t A B), row14420 h.agree (rest t A B)⟩⟩, ⟨⟨row14421 h.agree (rest t A B), row14504 h.agree (rest t A B)⟩, ⟨row14510 h.agree (rest t A B), row14511 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14598 h.agree (rest t A B), row14599 h.agree (rest t A B)⟩, ⟨row14604 h.agree (rest t A B), row14605 h.agree (rest t A B)⟩⟩, ⟨⟨row14692 h.agree (rest t A B), row14693 h.agree (rest t A B)⟩, ⟨row14694 h.agree (rest t A B), row14695 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14762 h.agree (rest t A B), row14763 h.agree (rest t A B)⟩, ⟨row14882 h.agree (rest t A B), row14883 h.agree (rest t A B)⟩⟩, ⟨⟨row14893 h.agree (rest t A B), row15002 h.agree (rest t A B)⟩, ⟨row15003 h.agree (rest t A B), row15005 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15009 h.agree (rest t A B), row15012 h.agree (rest t A B)⟩, ⟨row15023 h.agree (rest t A B), row15122 h.agree (rest t A B)⟩⟩, ⟨⟨row15123 h.agree (rest t A B), row15124 h.agree (rest t A B)⟩, ⟨row15125 h.agree (rest t A B), row15127 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15143 h.agree (rest t A B), row15220 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15221 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17432 h.agree (rest t A B)⟩⟩, ⟨⟨row17433 h.agree (rest t A B), row17500 h.agree (rest t A B)⟩, ⟨row17501 h.agree (rest t A B), row17554 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17555 h.agree (rest t A B), row17653 h.agree (rest t A B)⟩, ⟨row17654 h.agree (rest t A B), row17655 h.agree (rest t A B)⟩⟩, ⟨⟨row17744 h.agree (rest t A B), row17745 h.agree (rest t A B)⟩, ⟨row17842 h.agree (rest t A B), row17844 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17845 h.agree (rest t A B), row17934 h.agree (rest t A B)⟩, ⟨row17935 h.agree (rest t A B), row17940 h.agree (rest t A B)⟩⟩, ⟨⟨row18042 h.agree (rest t A B), row18043 h.agree (rest t A B)⟩, ⟨row18060 h.agree (rest t A B), row18160 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row18161 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18162 h.agree (rest t A B)⟩, ⟨row18164 h.agree (rest t A B), row18165 h.agree (rest t A B)⟩⟩, ⟨⟨row18186 h.agree (rest t A B), row18244 h.agree (rest t A B)⟩, ⟨row18245 h.agree (rest t A B), row18266 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18328 h.agree (rest t A B), row18329 h.agree (rest t A B)⟩, ⟨row18410 h.agree (rest t A B), row18411 h.agree (rest t A B)⟩⟩, ⟨⟨row18522 h.agree (rest t A B), row18523 h.agree (rest t A B)⟩, ⟨row18646 h.agree (rest t A B), row18648 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18649 h.agree (rest t A B), row18784 h.agree (rest t A B)⟩, ⟨row18785 h.agree (rest t A B), row18792 h.agree (rest t A B)⟩⟩, ⟨⟨row18793 h.agree (rest t A B), row18866 h.agree (rest t A B)⟩, ⟨row18867 h.agree (rest t A B), row18870 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18879 h.agree (rest t A B), row18888 h.agree (rest t A B)⟩, ⟨row18984 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18985 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row18986 h.agree (rest t A B), row18988 h.agree (rest t A B)⟩, ⟨row18989 h.agree (rest t A B), row19011 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19068 h.agree (rest t A B), row19069 h.agree (rest t A B)⟩, ⟨row19091 h.agree (rest t A B), row19152 h.agree (rest t A B)⟩⟩, ⟨⟨row19153 h.agree (rest t A B), row19278 h.agree (rest t A B)⟩, ⟨row19279 h.agree (rest t A B), row19414 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19415 h.agree (rest t A B), row19494 h.agree (rest t A B)⟩, ⟨row19495 h.agree (rest t A B), row19497 h.agree (rest t A B)⟩⟩, ⟨⟨row19615 h.agree (rest t A B), row19616 h.agree (rest t A B)⟩, ⟨row19709 h.agree (rest t A B), row19711 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19712 h.agree (rest t A B), row19713 h.agree (rest t A B)⟩, ⟨row19808 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19809 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19810 h.agree (rest t A B), row19811 h.agree (rest t A B)⟩, ⟨row19880 h.agree (rest t A B), row19881 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19934 h.agree (rest t A B), row19935 h.agree (rest t A B)⟩, ⟨row20033 h.agree (rest t A B), row20034 h.agree (rest t A B)⟩⟩, ⟨⟨row20124 h.agree (rest t A B), row20125 h.agree (rest t A B)⟩, ⟨row20222 h.agree (rest t A B), row20223 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row20315 h.agree (rest t A B), row20321 h.agree (rest t A B)⟩, ⟨row20322 h.agree (rest t A B), row20421 h.agree (rest t A B)⟩⟩, ⟨⟨row20422 h.agree (rest t A B), row20439 h.agree (rest t A B)⟩, ⟨row20445 h.agree (rest t A B), row20540 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row20541 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20542 h.agree (rest t A B)⟩, ⟨row20543 h.agree (rest t A B), row20564 h.agree (rest t A B)⟩⟩, ⟨⟨row20624 h.agree (rest t A B), row20625 h.agree (rest t A B)⟩, ⟨row20646 h.agree (rest t A B), row20708 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20709 h.agree (rest t A B), row20788 h.agree (rest t A B)⟩, ⟨row20789 h.agree (rest t A B), row20790 h.agree (rest t A B)⟩⟩, ⟨⟨row20902 h.agree (rest t A B), row20903 h.agree (rest t A B)⟩, ⟨row21026 h.agree (rest t A B), row21027 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21164 h.agree (rest t A B), row21165 h.agree (rest t A B)⟩, ⟨row21168 h.agree (rest t A B), row21169 h.agree (rest t A B)⟩⟩, ⟨⟨row21171 h.agree (rest t A B), row21244 h.agree (rest t A B)⟩, ⟨row21247 h.agree (rest t A B), row21257 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21263 h.agree (rest t A B), row21264 h.agree (rest t A B)⟩, ⟨row21364 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21365 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21366 h.agree (rest t A B), row21367 h.agree (rest t A B)⟩, ⟨row21388 h.agree (rest t A B), row21448 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21449 h.agree (rest t A B), row21470 h.agree (rest t A B)⟩, ⟨row21532 h.agree (rest t A B), row21533 h.agree (rest t A B)⟩⟩, ⟨⟨row21570 h.agree (rest t A B), row21656 h.agree (rest t A B)⟩, ⟨row21657 h.agree (rest t A B), row21710 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21794 h.agree (rest t A B), row21795 h.agree (rest t A B)⟩, ⟨row21874 h.agree (rest t A B), row21875 h.agree (rest t A B)⟩⟩, ⟨⟨row21876 h.agree (rest t A B), row21988 h.agree (rest t A B)⟩, ⟨row21990 h.agree (rest t A B), row21994 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21995 h.agree (rest t A B), row21996 h.agree (rest t A B)⟩, ⟨row22068 h.agree (rest t A B), row22070 h.agree (rest t A B)⟩⟩, ⟨⟨row22074 h.agree (rest t A B), row22076 h.agree (rest t A B)⟩, ⟨row22086 h.agree (rest t A B), row22087 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row22090 h.agree (rest t A B), row22188 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22189 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c22988 h⟩⟩, ⟨⟨c22989 h, c22990⟩, ⟨c22992, c22996⟩⟩⟩, ⟨⟨⟨c22999, c23000 h⟩, ⟨c23001, c23002 h⟩⟩, ⟨⟨c23003, c23004 h⟩, ⟨c23005, c23008⟩⟩⟩⟩, ⟨⟨⟨⟨c23012, c23019 h⟩, ⟨c23020 h, c23021⟩⟩, ⟨⟨c23023, c23027⟩, ⟨c23030, c23032⟩⟩⟩, ⟨⟨⟨c23034, c23035 h⟩, ⟨c23036, c23039⟩⟩, ⟨⟨c23043, c23045⟩, ⟨c23047, c23049⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c23050 h, c23051 h⟩, ⟨c23055, c23059⟩⟩, ⟨⟨c23061, c23063⟩, ⟨c23065, c23066 h⟩⟩⟩, ⟨⟨⟨c23069, c23073⟩, ⟨c23076, c23078⟩⟩, ⟨⟨c23080, c23081 h⟩, ⟨c23082 h, c23083⟩⟩⟩⟩, ⟨⟨⟨⟨c23097 h, c23100⟩, ⟨c23104, c23105⟩⟩, ⟨⟨c23112 h, c23114 h⟩, ⟨c23116 h, c23118 h⟩⟩⟩, ⟨⟨⟨c23122 h, c23123 h⟩, ⟨c23218, c23219⟩⟩, ⟨⟨c23221, c23223⟩, ⟨c23226 h, c23227 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c23228 h, c23229⟩, ⟨c23230, c23232⟩⟩, ⟨⟨c23234, c23237 h⟩, ⟨c23238 h, c23239 h⟩⟩⟩, ⟨⟨⟨c23240, c23273⟩, ⟨c23281, c23284 h⟩⟩, ⟨⟨c23287, c23318⟩, ⟨c23326, c23331 h⟩⟩⟩⟩, ⟨⟨⟨⟨c23334, c23335⟩, ⟨c23337, c23339⟩⟩, ⟨⟨c23342 h, c23343 h⟩, ⟨c23344 h, c23345⟩⟩⟩, ⟨⟨⟨c23346, c23348⟩, ⟨c23350, c23353 h⟩⟩, ⟨c23354 h, c23355 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104368
