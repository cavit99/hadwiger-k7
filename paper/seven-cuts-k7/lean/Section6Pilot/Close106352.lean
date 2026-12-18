import Section6Pilot.Attach106352
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106352
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106352 Attach106352 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 661 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 662 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3
  | 663 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5
  | 664 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 667 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 670 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 673 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 674 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3
  | 675 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6
  | 676 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 677 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4
  | 678 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5
  | 679 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 680 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3
  | 681 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6
  | 682 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 683 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4
  | 684 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5
  | 703 => ordFull t A {3,5,6} {0,1,2} 4 1
  | 704 => ordFull t B {3,5,6} {0,1,2} 4 1
  | 723 => ordFull t A {4,5,6} {0,1,2} 3 0
  | 724 => ordFull t B {4,5,6} {0,1,2} 3 0
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach106352.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach106352.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach106352.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach106352.val Selector.valuation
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

private theorem aux661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 661 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 661 (by decide)]
  rfl

private theorem aux662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 662 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 662 (by decide)]
  rfl

private theorem aux663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 663 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 663 (by decide)]
  rfl

private theorem aux664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 664 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 664 (by decide)]
  rfl

private theorem aux667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 667 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 667 (by decide)]
  rfl

private theorem aux670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 670 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 670 (by decide)]
  rfl

private theorem aux673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 673 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 673 (by decide)]
  rfl

private theorem aux674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 674 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 674 (by decide)]
  rfl

private theorem aux675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 675 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 675 (by decide)]
  rfl

private theorem aux676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 676 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 676 (by decide)]
  rfl

private theorem aux677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 677 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 677 (by decide)]
  rfl

private theorem aux678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 678 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 678 (by decide)]
  rfl

private theorem aux679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 679 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 679 (by decide)]
  rfl

private theorem aux680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 680 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 680 (by decide)]
  rfl

private theorem aux681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 681 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 681 (by decide)]
  rfl

private theorem aux682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 682 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 682 (by decide)]
  rfl

private theorem aux683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 683 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 683 (by decide)]
  rfl

private theorem aux684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 684 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 684 (by decide)]
  rfl

private theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ ordFull t A {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

private theorem aux704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 704 ↔ ordFull t B {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 704 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ ordFull t A {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 724 ↔ ordFull t B {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach106352.val Selector.valuation
  rw [Membership.selector 724 (by decide)]
  rfl

private theorem c22530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 661 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux661.mpr h3)

private theorem c22532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 661 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux661.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 661 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux661.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 661 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux661.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 662 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux662.mp p).1)

private theorem c22543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 663 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux663.mp p).1)

private theorem c22545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 661 → ¬ v t A B 662 → ¬ v t A B 663 → ¬ v t A B 83 → False := by
  intro p n0 n1 nb
  rcases (aux661.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux662.mpr hp)
  · exact n1 (aux663.mpr hq)

private theorem c22546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 664 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux664.mpr h3)

private theorem c22549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 664 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux664.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 664 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux664.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c22553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 664 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux664.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 664 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux664.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c22561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 84 → ¬ v t A B 90 → ¬ v t A B 85 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 84 → ¬ v t A B 90 → ¬ v t A B 83 → ¬ v t A B 667 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux667.mpr h3)

private theorem c22563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 667 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux667.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 667 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux667.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 667 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux667.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 84 → ¬ v t A B 85 → ¬ v t A B 87 → ¬ v t A B 670 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux670.mpr h3)

private theorem c22580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux670.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux670.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c22582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux670.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux670.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux670.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c22592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 673 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux673.mpr h3)

private theorem c22594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 673 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux673.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 674 → ¬ v t A B 83 → ¬ v t A B 84 → ¬ v t A B 85 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [83, 84, 85] (by decide +kernel) (aux674.mp p).2

private theorem c22606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 675 → ¬ v t A B 83 → ¬ v t A B 87 → ¬ v t A B 91 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [83, 87, 91] (by decide +kernel) (aux675.mp p).2

private theorem c22607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 673 → ¬ v t A B 674 → ¬ v t A B 675 → ¬ v t A B 83 → False := by
  intro p n0 n1 nb
  rcases (aux673.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux674.mpr hp)
  · exact n1 (aux675.mpr hq)

private theorem c22608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 676 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux676.mpr h3)

private theorem c22611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux676.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux676.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux677.mp p).1)

private theorem c22619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 677 → ¬ v t A B 84 → ¬ v t A B 87 → ¬ v t A B 90 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 80) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [84, 87, 90] (by decide +kernel) (aux677.mp p).2

private theorem c22620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux678.mp p).1)

private theorem c22621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 678 → ¬ v t A B 83 → ¬ v t A B 87 → ¬ v t A B 91 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [83, 87, 91] (by decide +kernel) (aux678.mp p).2

private theorem c22622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 677 → ¬ v t A B 678 → ¬ v t A B 87 → False := by
  intro p n0 n1 nb
  rcases (aux676.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux677.mpr hp)
  · exact n1 (aux678.mpr hq)

private theorem c22623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 86 → ¬ v t A B 88 → ¬ v t A B 89 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 86 → ¬ v t A B 88 → ¬ v t A B 83 → ¬ v t A B 679 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux679.mpr h3)

private theorem c22626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 679 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux679.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 679 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux679.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c22630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 679 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux679.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 679 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux679.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c22635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 680 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 2, 3] (by decide +kernel) (aux680.mp p).2

private theorem c22637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 681 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux681.mp p).2

private theorem c22638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 679 → ¬ v t A B 680 → ¬ v t A B 681 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux679.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux680.mpr hp)
  · exact n1 (aux681.mpr hq)

private theorem c22639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 86 → ¬ v t A B 89 → ¬ v t A B 87 → ¬ v t A B 682 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux682.mpr h3)

private theorem c22640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux682.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux682.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux682.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux682.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 683 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux683.mp p).1)

private theorem c22651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux684.mp p).1)

private theorem c22653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 683 → ¬ v t A B 684 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux682.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux683.mpr hp)
  · exact n1 (aux684.mpr hq)

private theorem c22654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 24 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,2⟩) h (by decide) (by decide) ((litPat false 23 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 106 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,2⟩) h.flip (by decide) (by decide) ((litPat true 23 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 39 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((litPat false 38 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 121 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((litPat true 38 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 83 → ¬ v t A B 89 → ¬ v t A B 85 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c22760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 29 → False := by
  intro p deny
  have mem := (aux703.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 28 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux703.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux703.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux703.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 1 → ¬ v t A B 703 → ¬ v t A B 44 → False := by
  intro p na703 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na703 (aux703.mpr hand)

private theorem c22769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 1 → ¬ v t A B 703 → ¬ v t A B 29 → False := by
  intro p na703 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 28 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na703 (aux703.mpr hand)

private theorem c22770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 1 → ¬ v t A B 703 → ¬ v t A B 12 → False := by
  intro p na703 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na703 (aux703.mpr hand)

private theorem c22771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := (aux704.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 28 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux704.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 89 → False := by
  intro p deny
  have mem := ((aux704.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux704.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 83 → ¬ v t A B 704 → ¬ v t A B 126 → False := by
  intro p na704 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na704 (aux704.mpr hand)

private theorem c22780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 83 → ¬ v t A B 704 → ¬ v t A B 111 → False := by
  intro p na704 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 28 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na704 (aux704.mpr hand)

private theorem c22781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 83 → ¬ v t A B 704 → ¬ v t A B 94 → False := by
  intro p na704 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na704 (aux704.mpr hand)

private theorem c22876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := (aux723.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux723.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux723.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux723.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 5 → ¬ v t A B 723 → ¬ v t A B 48 → False := by
  intro p na723 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na723 (aux723.mpr hand)

private theorem c22885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 5 → ¬ v t A B 723 → ¬ v t A B 33 → False := by
  intro p na723 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 32 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na723 (aux723.mpr hand)

private theorem c22886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 5 → ¬ v t A B 723 → ¬ v t A B 17 → False := by
  intro p na723 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na723 (aux723.mpr hand)

private theorem c22887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := (aux724.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux724.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 90 → False := by
  intro p deny
  have mem := ((aux724.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := ((aux724.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 87 → ¬ v t A B 724 → ¬ v t A B 130 → False := by
  intro p na724 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na724 (aux724.mpr hand)

private theorem c22896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 87 → ¬ v t A B 724 → ¬ v t A B 115 → False := by
  intro p na724 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 32 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na724 (aux724.mpr hand)

private theorem c22897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106352) : v t A B 87 → ¬ v t A B 724 → ¬ v t A B 99 → False := by
  intro p na724 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106352 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106352 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na724 (aux724.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106352 i j = true) : False := by
  have agree : Realizes G t 106352 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106352 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R106352.unsat (v t A B) (show R106352.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 16 (by decide), no 19 (by decide)⟩, ⟨no 20 (by decide), no 28 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 29 (by decide), no 31 (by decide)⟩, ⟨no 32 (by decide), no 33 (by decide)⟩⟩, ⟨⟨no 35 (by decide), no 43 (by decide)⟩, ⟨no 44 (by decide), no 45 (by decide)⟩⟩⟩, ⟨⟨⟨no 46 (by decide), no 47 (by decide)⟩, ⟨no 49 (by decide), row403 h.agree (rest t A B)⟩⟩, ⟨⟨row404 h.agree (rest t A B), row484 h.agree (rest t A B)⟩, ⟨row485 h.agree (rest t A B), row574 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row575 h.agree (rest t A B), row668 h.agree (rest t A B)⟩, ⟨row669 h.agree (rest t A B), row773 h.agree (rest t A B)⟩⟩, ⟨⟨row778 h.agree (rest t A B), row892 h.agree (rest t A B)⟩, ⟨row893 h.agree (rest t A B), row976 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row977 h.agree (rest t A B), row1052 h.agree (rest t A B)⟩, ⟨row1053 h.agree (rest t A B), row1104 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1105 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1106 h.agree (rest t A B)⟩, ⟨row1111 h.agree (rest t A B), row1123 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1188 h.agree (rest t A B), row1189 h.agree (rest t A B)⟩, ⟨row1240 h.agree (rest t A B), row1241 h.agree (rest t A B)⟩⟩, ⟨⟨row1324 h.agree (rest t A B), row1325 h.agree (rest t A B)⟩, ⟨row1406 h.agree (rest t A B), row1418 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1421 h.agree (rest t A B), row1435 h.agree (rest t A B)⟩, ⟨row1538 h.agree (rest t A B), row1539 h.agree (rest t A B)⟩⟩, ⟨⟨row1640 h.agree (rest t A B), row1641 h.agree (rest t A B)⟩, ⟨row1718 h.agree (rest t A B), row1719 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1808 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1809 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1810 h.agree (rest t A B), row1811 h.agree (rest t A B)⟩⟩, ⟨⟨row1888 h.agree (rest t A B), row1890 h.agree (rest t A B)⟩, ⟨row1891 h.agree (rest t A B), row1970 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1981 h.agree (rest t A B), row2060 h.agree (rest t A B)⟩, ⟨row2063 h.agree (rest t A B), row2122 h.agree (rest t A B)⟩⟩, ⟨⟨row2127 h.agree (rest t A B), row2213 h.agree (rest t A B)⟩, ⟨row2214 h.agree (rest t A B), row2350 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2355 h.agree (rest t A B), row2447 h.agree (rest t A B)⟩, ⟨row2448 h.agree (rest t A B), row2528 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2529 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3287 h.agree (rest t A B)⟩, ⟨row3365 h.agree (rest t A B), row3413 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3487 h.agree (rest t A B), row3549 h.agree (rest t A B)⟩, ⟨row3569 h.agree (rest t A B), row3617 h.agree (rest t A B)⟩⟩, ⟨⟨row3621 h.agree (rest t A B), row3709 h.agree (rest t A B)⟩, ⟨row3731 h.agree (rest t A B), row3829 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3839 h.agree (rest t A B), row3951 h.agree (rest t A B)⟩, ⟨row3965 h.agree (rest t A B), row4031 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4788 h.agree (rest t A B), row4789 h.agree (rest t A B)⟩, ⟨row4850 h.agree (rest t A B), row4864 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4865 h.agree (rest t A B), row4944 h.agree (rest t A B)⟩, ⟨row4946 h.agree (rest t A B), row4947 h.agree (rest t A B)⟩⟩, ⟨⟨row5044 h.agree (rest t A B), row5045 h.agree (rest t A B)⟩, ⟨row5120 h.agree (rest t A B), row5139 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5197 h.agree (rest t A B), row5214 h.agree (rest t A B)⟩, ⟨row5284 h.agree (rest t A B), row5317 h.agree (rest t A B)⟩⟩, ⟨⟨row5425 h.agree (rest t A B), row5446 h.agree (rest t A B)⟩, ⟨row5514 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5515 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row5516 h.agree (rest t A B), row5517 h.agree (rest t A B)⟩, ⟨row5588 h.agree (rest t A B), row5589 h.agree (rest t A B)⟩⟩, ⟨⟨row5668 h.agree (rest t A B), row5669 h.agree (rest t A B)⟩, ⟨row5732 h.agree (rest t A B), row5733 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row5850 h.agree (rest t A B), row5851 h.agree (rest t A B)⟩, ⟨row5855 h.agree (rest t A B), row5859 h.agree (rest t A B)⟩⟩, ⟨⟨row5942 h.agree (rest t A B), row5943 h.agree (rest t A B)⟩, ⟨row6010 h.agree (rest t A B), row6011 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6025 h.agree (rest t A B), row6031 h.agree (rest t A B)⟩, ⟨row6140 h.agree (rest t A B), row6141 h.agree (rest t A B)⟩⟩, ⟨⟨row6260 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6261 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6263 h.agree (rest t A B), row6321 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6339 h.agree (rest t A B), row6419 h.agree (rest t A B)⟩, ⟨row6497 h.agree (rest t A B), row6519 h.agree (rest t A B)⟩⟩, ⟨⟨row6595 h.agree (rest t A B), row6599 h.agree (rest t A B)⟩, ⟨row6603 h.agree (rest t A B), row6671 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6689 h.agree (rest t A B), row6759 h.agree (rest t A B)⟩, ⟨row6773 h.agree (rest t A B), row6779 h.agree (rest t A B)⟩⟩, ⟨⟨row6897 h.agree (rest t A B), row6919 h.agree (rest t A B)⟩, ⟨row6989 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7746 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7747 h.agree (rest t A B), row7750 h.agree (rest t A B)⟩, ⟨row7751 h.agree (rest t A B), row7826 h.agree (rest t A B)⟩⟩, ⟨⟨row7827 h.agree (rest t A B), row7832 h.agree (rest t A B)⟩, ⟨row7833 h.agree (rest t A B), row7896 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7897 h.agree (rest t A B), row7902 h.agree (rest t A B)⟩, ⟨row7903 h.agree (rest t A B), row8014 h.agree (rest t A B)⟩⟩, ⟨⟨row8015 h.agree (rest t A B), row8016 h.agree (rest t A B)⟩, ⟨row8017 h.agree (rest t A B), row8080 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8081 h.agree (rest t A B), row8166 h.agree (rest t A B)⟩, ⟨row8167 h.agree (rest t A B), row8170 h.agree (rest t A B)⟩⟩, ⟨⟨row8177 h.agree (rest t A B), row8254 h.agree (rest t A B)⟩, ⟨row8255 h.agree (rest t A B), row8263 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8378 h.agree (rest t A B), row8381 h.agree (rest t A B)⟩, ⟨row8383 h.agree (rest t A B), row8392 h.agree (rest t A B)⟩⟩, ⟨⟨row8478 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8479 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8480 h.agree (rest t A B), row8484 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8485 h.agree (rest t A B), row8498 h.agree (rest t A B)⟩, ⟨row8499 h.agree (rest t A B), row8560 h.agree (rest t A B)⟩⟩, ⟨⟨row8566 h.agree (rest t A B), row8567 h.agree (rest t A B)⟩, ⟨row8590 h.agree (rest t A B), row8591 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8678 h.agree (rest t A B), row8679 h.agree (rest t A B)⟩, ⟨row8684 h.agree (rest t A B), row8685 h.agree (rest t A B)⟩⟩, ⟨⟨row8748 h.agree (rest t A B), row8749 h.agree (rest t A B)⟩, ⟨row8750 h.agree (rest t A B), row8751 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8814 h.agree (rest t A B), row8815 h.agree (rest t A B)⟩, ⟨row8839 h.agree (rest t A B), row8900 h.agree (rest t A B)⟩⟩, ⟨⟨row8901 h.agree (rest t A B), row8909 h.agree (rest t A B)⟩, ⟨row9024 h.agree (rest t A B), row9025 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9031 h.agree (rest t A B), row9032 h.agree (rest t A B)⟩, ⟨row9035 h.agree (rest t A B), row9043 h.agree (rest t A B)⟩⟩, ⟨⟨row9112 h.agree (rest t A B), row9113 h.agree (rest t A B)⟩, ⟨row9133 h.agree (rest t A B), row9134 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9145 h.agree (rest t A B), row9212 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9213 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11355 h.agree (rest t A B)⟩⟩, ⟨⟨row11423 h.agree (rest t A B), row11495 h.agree (rest t A B)⟩, ⟨row11599 h.agree (rest t A B), row11659 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11751 h.agree (rest t A B), row11829 h.agree (rest t A B)⟩, ⟨row11969 h.agree (rest t A B), row12043 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12044 h.agree (rest t A B), row12045 h.agree (rest t A B)⟩, ⟨row12104 h.agree (rest t A B), row12105 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12113 h.agree (rest t A B), row12176 h.agree (rest t A B)⟩, ⟨row12177 h.agree (rest t A B), row12242 h.agree (rest t A B)⟩⟩, ⟨⟨row12243 h.agree (rest t A B), row12263 h.agree (rest t A B)⟩, ⟨row12348 h.agree (rest t A B), row12349 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12355 h.agree (rest t A B), row12442 h.agree (rest t A B)⟩, ⟨row12443 h.agree (rest t A B), row12469 h.agree (rest t A B)⟩⟩, ⟨⟨row12516 h.agree (rest t A B), row12517 h.agree (rest t A B)⟩, ⟨row12533 h.agree (rest t A B), row12636 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row12637 h.agree (rest t A B), row12681 h.agree (rest t A B)⟩, ⟨row12734 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12735 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14156 h.agree (rest t A B), row14157 h.agree (rest t A B)⟩, ⟨row14158 h.agree (rest t A B), row14159 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14162 h.agree (rest t A B), row14163 h.agree (rest t A B)⟩, ⟨row14220 h.agree (rest t A B), row14221 h.agree (rest t A B)⟩⟩, ⟨⟨row14224 h.agree (rest t A B), row14225 h.agree (rest t A B)⟩, ⟨row14290 h.agree (rest t A B), row14291 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14296 h.agree (rest t A B), row14314 h.agree (rest t A B)⟩, ⟨row14315 h.agree (rest t A B), row14388 h.agree (rest t A B)⟩⟩, ⟨⟨row14389 h.agree (rest t A B), row14390 h.agree (rest t A B)⟩, ⟨row14391 h.agree (rest t A B), row14466 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14467 h.agree (rest t A B), row14500 h.agree (rest t A B)⟩, ⟨row14501 h.agree (rest t A B), row14558 h.agree (rest t A B)⟩⟩, ⟨⟨row14559 h.agree (rest t A B), row14568 h.agree (rest t A B)⟩, ⟨row14569 h.agree (rest t A B), row14640 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14641 h.agree (rest t A B), row14644 h.agree (rest t A B)⟩, ⟨row14650 h.agree (rest t A B), row14661 h.agree (rest t A B)⟩⟩, ⟨⟨row14752 h.agree (rest t A B), row14754 h.agree (rest t A B)⟩, ⟨row14755 h.agree (rest t A B), row14756 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14757 h.agree (rest t A B), row14766 h.agree (rest t A B)⟩, ⟨row14840 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14841 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14842 h.agree (rest t A B), row14844 h.agree (rest t A B)⟩, ⟨row14845 h.agree (rest t A B), row14848 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14849 h.agree (rest t A B), row14912 h.agree (rest t A B)⟩, ⟨row14913 h.agree (rest t A B), row14930 h.agree (rest t A B)⟩⟩, ⟨⟨row14931 h.agree (rest t A B), row15004 h.agree (rest t A B)⟩, ⟨row15005 h.agree (rest t A B), row15006 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15007 h.agree (rest t A B), row15074 h.agree (rest t A B)⟩, ⟨row15075 h.agree (rest t A B), row15076 h.agree (rest t A B)⟩⟩, ⟨⟨row15077 h.agree (rest t A B), row15152 h.agree (rest t A B)⟩, ⟨row15153 h.agree (rest t A B), row15244 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15245 h.agree (rest t A B), row15250 h.agree (rest t A B)⟩, ⟨row15251 h.agree (rest t A B), row15261 h.agree (rest t A B)⟩⟩, ⟨⟨row15356 h.agree (rest t A B), row15357 h.agree (rest t A B)⟩, ⟨row15363 h.agree (rest t A B), row15438 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15440 h.agree (rest t A B), row15441 h.agree (rest t A B)⟩, ⟨row15454 h.agree (rest t A B), row15455 h.agree (rest t A B)⟩⟩, ⟨⟨row15467 h.agree (rest t A B), row15526 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15527 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18336 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18337 h.agree (rest t A B), row18340 h.agree (rest t A B)⟩, ⟨row18341 h.agree (rest t A B), row18342 h.agree (rest t A B)⟩⟩, ⟨⟨row18414 h.agree (rest t A B), row18415 h.agree (rest t A B)⟩, ⟨row18416 h.agree (rest t A B), row18466 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18467 h.agree (rest t A B), row18538 h.agree (rest t A B)⟩, ⟨row18539 h.agree (rest t A B), row18638 h.agree (rest t A B)⟩⟩, ⟨⟨row18639 h.agree (rest t A B), row18724 h.agree (rest t A B)⟩, ⟨row18725 h.agree (rest t A B), row18820 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18821 h.agree (rest t A B), row18827 h.agree (rest t A B)⟩, ⟨row18828 h.agree (rest t A B), row18902 h.agree (rest t A B)⟩⟩, ⟨⟨row18905 h.agree (rest t A B), row18924 h.agree (rest t A B)⟩, ⟨row18931 h.agree (rest t A B), row19022 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row19023 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19736 h.agree (rest t A B)⟩, ⟨row19737 h.agree (rest t A B), row19742 h.agree (rest t A B)⟩⟩, ⟨⟨row19800 h.agree (rest t A B), row19801 h.agree (rest t A B)⟩, ⟨row19816 h.agree (rest t A B), row19868 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19869 h.agree (rest t A B), row19938 h.agree (rest t A B)⟩, ⟨row19939 h.agree (rest t A B), row20040 h.agree (rest t A B)⟩⟩, ⟨⟨row20041 h.agree (rest t A B), row20124 h.agree (rest t A B)⟩, ⟨row20125 h.agree (rest t A B), row20127 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20222 h.agree (rest t A B), row20223 h.agree (rest t A B)⟩, ⟨row20230 h.agree (rest t A B), row20304 h.agree (rest t A B)⟩⟩, ⟨⟨row20307 h.agree (rest t A B), row20324 h.agree (rest t A B)⟩, ⟨row20424 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20425 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row20432 h.agree (rest t A B), row20433 h.agree (rest t A B)⟩, ⟨row20506 h.agree (rest t A B), row20507 h.agree (rest t A B)⟩⟩, ⟨⟨row20556 h.agree (rest t A B), row20557 h.agree (rest t A B)⟩, ⟨row20648 h.agree (rest t A B), row20649 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20651 h.agree (rest t A B), row20734 h.agree (rest t A B)⟩, ⟨row20735 h.agree (rest t A B), row20850 h.agree (rest t A B)⟩⟩, ⟨⟨row20851 h.agree (rest t A B), row20924 h.agree (rest t A B)⟩, ⟨row20925 h.agree (rest t A B), row20931 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20941 h.agree (rest t A B), row21024 h.agree (rest t A B)⟩, ⟨row21027 h.agree (rest t A B), row21041 h.agree (rest t A B)⟩⟩, ⟨⟨row21044 h.agree (rest t A B), row21053 h.agree (rest t A B)⟩, ⟨row21132 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21133 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row21134 h.agree (rest t A B), row21212 h.agree (rest t A B)⟩, ⟨row21294 h.agree (rest t A B), row21384 h.agree (rest t A B)⟩⟩, ⟨⟨row21506 h.agree (rest t A B), row21578 h.agree (rest t A B)⟩, ⟨row21664 h.agree (rest t A B), row21666 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21734 h.agree (rest t A B), row21738 h.agree (rest t A B)⟩, ⟨row21844 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21849 h.agree (rest t A B)⟩⟩, ⟨⟨row21941 h.agree (rest t A B), row22031 h.agree (rest t A B)⟩, ⟨row22089 h.agree (rest t A B), row22187 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22269 h.agree (rest t A B), row22369 h.agree (rest t A B)⟩, ⟨row22439 h.agree (rest t A B), row22529 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨c22530 h, c22531 h⟩, ⟨c22532, c22533⟩⟩⟩⟩, ⟨⟨⟨⟨c22537, c22541⟩, ⟨c22543, c22545⟩⟩, ⟨⟨c22546 h, c22549⟩, ⟨c22550, c22553⟩⟩⟩, ⟨⟨⟨c22554, c22561 h⟩, ⟨c22562 h, c22563⟩⟩, ⟨⟨c22564, c22568⟩, ⟨c22577 h, c22580⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c22581, c22582⟩, ⟨c22584, c22585⟩⟩, ⟨⟨c22592 h, c22593 h⟩, ⟨c22594, c22604 h⟩⟩⟩, ⟨⟨⟨c22606 h, c22607⟩, ⟨c22608 h, c22611⟩⟩, ⟨⟨c22615, c22618⟩, ⟨c22619 h, c22620⟩⟩⟩⟩, ⟨⟨⟨⟨c22621 h, c22622⟩, ⟨c22623 h, c22624 h⟩⟩, ⟨⟨c22626, c22628⟩, ⟨c22630, c22632⟩⟩⟩, ⟨⟨⟨c22635 h, c22637 h⟩, ⟨c22638, c22639 h⟩⟩, ⟨⟨c22640, c22642⟩, ⟨c22644, c22646⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c22649, c22651⟩, ⟨c22653, c22654 h⟩⟩, ⟨⟨c22656 h, c22658 h⟩, ⟨c22660 h, c22663 h⟩⟩⟩, ⟨⟨⟨c22760, c22761⟩, ⟨c22763, c22765⟩⟩, ⟨⟨c22768 h, c22769 h⟩, ⟨c22770 h, c22771⟩⟩⟩⟩, ⟨⟨⟨⟨c22772, c22774⟩, ⟨c22776, c22779 h⟩⟩, ⟨⟨c22780 h, c22781 h⟩, ⟨c22876, c22877⟩⟩⟩, ⟨⟨⟨c22879, c22881⟩, ⟨c22884 h, c22885 h⟩⟩, ⟨⟨c22886 h, c22887⟩, ⟨c22888, c22890⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨c22892, c22895 h⟩, ⟨c22896 h, c22897 h⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106352
