import Section6Pilot.Attach39666
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch05
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39666
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39666 Attach39666 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 697 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,2,4,6⟩
  | 700 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,1,2⟩
  | 701 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,1,2⟩ 4
  | 702 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,1,2⟩ 6
  | 703 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,2,4,6⟩
  | 706 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,1,2⟩
  | 709 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,4,2⟩
  | 712 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,2,1,6⟩
  | 713 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,2,1,6⟩ 2
  | 714 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,2,1,6⟩ 4
  | 715 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,6,4,2⟩
  | 716 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,6,4,2⟩ 1
  | 717 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,6,4,2⟩ 6
  | 718 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,2,1,6⟩
  | 719 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,2,1,6⟩ 2
  | 720 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,2,1,6⟩ 4
  | 730 => endFull t B A {0,3,5} {1,2,6} 4 1
  | 737 => ordFull t B {0,3,5} {1,2,6} 4 2
  | 738 => ordFull t B {0,3,5} {1,2,6} 4 6
  | 739 => ordFull t A {1,2,6} {0,3,5} 4 5
  | 740 => ordFull t B {1,2,6} {0,3,5} 4 5
  | 741 => ordFull t A {0,3,5} {2,4,6} 1 2
  | 742 => endFull t A B {0,3,5} {2,4,6} 1 4
  | 749 => ordFull t A {0,3,5} {2,4,6} 1 6
  | 759 => ordFull t A {2,4,6} {0,3,5} 1 0
  | 760 => ordFull t B {2,4,6} {0,3,5} 1 0
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39666.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach39666.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach39666.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach39666.val Selector.valuation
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

private theorem aux697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 697 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,2,4,6⟩ := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 697 (by decide)]
  rfl

private theorem aux700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 700 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,1,2⟩ := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 700 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,1,2⟩ 4 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,1,2⟩ 6 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,2,4,6⟩ := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

private theorem aux706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 706 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,1,2⟩ := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 706 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,4,2⟩ := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 712 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,2,1,6⟩ := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 712 (by decide)]
  rfl

private theorem aux713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 713 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,2,1,6⟩ 2 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 713 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,2,1,6⟩ 4 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,6,4,2⟩ := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,6,4,2⟩ 1 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,6,4,2⟩ 6 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 718 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,2,1,6⟩ := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 718 (by decide)]
  rfl

private theorem aux719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 719 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,2,1,6⟩ 2 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 719 (by decide)]
  rfl

private theorem aux720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 720 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,2,1,6⟩ 4 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 720 (by decide)]
  rfl

private theorem aux730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 730 ↔ endFull t B A {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 730 (by decide)]
  rfl

private theorem aux737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 737 ↔ ordFull t B {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 737 (by decide)]
  rfl

private theorem aux738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 738 ↔ ordFull t B {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 738 (by decide)]
  rfl

private theorem aux739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 739 ↔ ordFull t A {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 739 (by decide)]
  rfl

private theorem aux740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 740 ↔ ordFull t B {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 740 (by decide)]
  rfl

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ ordFull t A {0,3,5} {2,4,6} 1 2 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ endFull t A B {0,3,5} {2,4,6} 1 4 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ ordFull t A {0,3,5} {2,4,6} 1 6 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ ordFull t A {2,4,6} {0,3,5} 1 0 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ ordFull t B {2,4,6} {0,3,5} 1 0 := by
  unfold v Attach39666.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem c25962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 1 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((litPat false 0 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 101 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((litPat true 0 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 22 → ¬ v t A B 57 → ¬ v t A B 23 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide)
    ((litPat false 21 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 56 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 22 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 22 → ¬ v t A B 57 → ¬ v t A B 21 → ¬ v t A B 697 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,2,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 21 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 56 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux697.mpr h3)

private theorem c25977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 697 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨1,2,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux697.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 697 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨1,2,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux697.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 22 → ¬ v t A B 23 → ¬ v t A B 49 → ¬ v t A B 700 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,1,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 21 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 22 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 48 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux700.mpr h3)

private theorem c25993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 3, 4, 0, 4] (TradeIndex.paint ⟨4,6,1,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux700.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat false 64 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨4,6,1,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux700.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c25997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 1, 2, 3, 0, 3] (TradeIndex.paint ⟨4,6,1,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux700.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c25998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 1, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨4,6,1,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux700.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.armFace ⟨4,6,1,2⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux701.mp p).1)

private theorem c26002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.armFace ⟨4,6,1,2⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux702.mp p).1)

private theorem c26004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 701 → ¬ v t A B 702 → ¬ v t A B 149 → False := by
  intro p n0 n1 nb
  rcases (aux700.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 48 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux701.mpr hp)
  · exact n1 (aux702.mpr hq)

private theorem c26005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 122 → ¬ v t A B 157 → ¬ v t A B 123 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 21 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 56 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 22 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 122 → ¬ v t A B 157 → ¬ v t A B 121 → ¬ v t A B 703 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 21 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 56 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux703.mpr h3)

private theorem c26008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨1,2,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux703.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨1,2,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux703.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 122 → ¬ v t A B 123 → ¬ v t A B 149 → ¬ v t A B 706 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,1,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 21 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 22 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 48 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux706.mpr h3)

private theorem c26022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.paint ⟨4,6,1,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 83 [0, 1, 2, 3, 4, 0, 4] (TradeIndex.paint ⟨4,6,1,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c26028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 1, 2, 3, 0, 3] (TradeIndex.paint ⟨4,6,1,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c26036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 24 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,5,0,3⟩) h (by decide) (by decide) ((litPat false 23 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 124 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,5,0,3⟩) h.flip (by decide) (by decide) ((litPat true 23 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 48 → ¬ v t A B 50 → ¬ v t A B 55 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,2,4⟩) h (by decide) (by decide)
    ((litPat false 47 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 49 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 54 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 48 → ¬ v t A B 50 → ¬ v t A B 21 → ¬ v t A B 709 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,4,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 47 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 49 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,4,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux709.mpr h3)

private theorem c26051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 3, 4, 3, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat false 80 [0, 1, 2, 3, 4, 0, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c26055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat false 71 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c26064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 48 → ¬ v t A B 55 → ¬ v t A B 49 → ¬ v t A B 712 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,2,1,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 47 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 54 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 48 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux712.mpr h3)

private theorem c26074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.armFace ⟨4,2,1,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux713.mp p).1)

private theorem c26076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.armFace ⟨4,2,1,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux714.mp p).1)

private theorem c26078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 713 → ¬ v t A B 714 → ¬ v t A B 149 → False := by
  intro p n0 n1 nb
  rcases (aux712.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 48 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux714.mpr hp)
  · exact n0 (aux713.mpr hq)

private theorem c26079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 148 → ¬ v t A B 150 → ¬ v t A B 155 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide)
    ((litPat true 47 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 49 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 54 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 148 → ¬ v t A B 150 → ¬ v t A B 121 → ¬ v t A B 715 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,4,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 47 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 49 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,4,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux715.mpr h3)

private theorem c26081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 54 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.paint ⟨1,6,4,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 186 → False := by
  intro p deny
  exact deny ((litPat true 85 [0, 1, 2, 3, 4, 3, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 172 → False := by
  intro p deny
  exact deny ((litPat true 71 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 716 → ¬ v t A B 21 → ¬ v t A B 22 → ¬ v t A B 23 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 41 6) (fun q => TradeIndex.armTest ⟨1,6,4,2⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 22, 23] (by decide +kernel) (aux716.mp p).2

private theorem c26093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 717 → ¬ v t A B 21 → ¬ v t A B 49 → ¬ v t A B 56 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 41 68) (fun q => TradeIndex.armTest ⟨1,6,4,2⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 49, 56] (by decide +kernel) (aux717.mp p).2

private theorem c26094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 716 → ¬ v t A B 717 → ¬ v t A B 21 → False := by
  intro p n0 n1 nb
  rcases (aux715.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 20 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux716.mpr hp)
  · exact n1 (aux717.mpr hq)

private theorem c26095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 148 → ¬ v t A B 155 → ¬ v t A B 149 → ¬ v t A B 718 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,2,1,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 47 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 54 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 48 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux718.mpr h3)

private theorem c26096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 150 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.paint ⟨4,2,1,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux718.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 719 → ¬ v t A B 21 → ¬ v t A B 49 → ¬ v t A B 56 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 41 68) (fun q => TradeIndex.armTest ⟨4,2,1,6⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 49, 56] (by decide +kernel) (aux719.mp p).2

private theorem c26108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 720 → ¬ v t A B 22 → ¬ v t A B 49 → ¬ v t A B 57 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 41 80) (fun q => TradeIndex.armTest ⟨4,2,1,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [22, 49, 57] (by decide +kernel) (aux720.mp p).2

private theorem c26109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 719 → ¬ v t A B 720 → ¬ v t A B 49 → False := by
  intro p n0 n1 nb
  rcases (aux718.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 48 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux720.mpr hp)
  · exact n0 (aux719.mpr hq)

private theorem c26111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 121 → ¬ v t A B 155 → ¬ v t A B 123 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 20 54 22 {0,3,5} {1,2,6} 4 1 2 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c26112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 49 → ¬ v t A B 57 → ¬ v t A B 50 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 48 56 49 {0,3,5} {2,4,6} 1 4 2 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 0, 2, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c26113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 149 → ¬ v t A B 157 → ¬ v t A B 150 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 48 56 49 {0,3,5} {2,4,6} 1 4 2 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 0, 2, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c26161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 730 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := (aux730.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 55 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 135 → False := by
  intro p deny
  have mem := ((aux737.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux737.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 30 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 135 → False := by
  intro p deny
  have mem := ((aux738.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux738.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 30 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 121 → ¬ v t A B 730 → ¬ v t A B 737 → ¬ v t A B 738 → ¬ v t A B 156 → False := by
  intro p na730 na737 na738 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth true 55 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39666 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39666 4 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na730 (aux730.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39666 4 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na737 (aux737.mpr hand)
    · exact na738 (aux738.mpr hand)

private theorem c26208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := (aux739.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := ((aux739.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 55 → False := by
  intro p deny
  have mem := ((aux739.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth false 54 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux739.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 21 → ¬ v t A B 739 → ¬ v t A B 35 → False := by
  intro p na739 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth false 34 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {1,2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na739 (aux739.mpr hand)

private theorem c26217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 21 → ¬ v t A B 739 → ¬ v t A B 31 → False := by
  intro p na739 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na739 (aux739.mpr hand)

private theorem c26218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 21 → ¬ v t A B 739 → ¬ v t A B 27 → False := by
  intro p na739 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth false 26 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na739 (aux739.mpr hand)

private theorem c26219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := (aux740.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 26 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := ((aux740.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 55 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := ((aux740.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 54 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux740.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 121 → ¬ v t A B 740 → ¬ v t A B 135 → False := by
  intro p na740 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth true 34 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {1,2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na740 (aux740.mpr hand)

private theorem c26228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 121 → ¬ v t A B 740 → ¬ v t A B 131 → False := by
  intro p na740 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth true 30 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na740 (aux740.mpr hand)

private theorem c26229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 121 → ¬ v t A B 740 → ¬ v t A B 127 → False := by
  intro p na740 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth true 26 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na740 (aux740.mpr hand)

private theorem c26235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux741.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := (aux742.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux749.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 49 → ¬ v t A B 741 → ¬ v t A B 742 → ¬ v t A B 749 → ¬ v t A B 56 → False := by
  intro p na741 na742 na749 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 48 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth false 55 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39666 1 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39666 1 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na742 (aux742.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39666 1 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na741 (aux741.mpr hand)
    · exact na749 (aux749.mpr hand)

private theorem c26324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := (aux759.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := ((aux759.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := ((aux759.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := ((aux759.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 49 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {2,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 49 → ¬ v t A B 759 → ¬ v t A B 73 → False := by
  intro p na759 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 48 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth false 72 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na759 (aux759.mpr hand)

private theorem c26333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 49 → ¬ v t A B 759 → ¬ v t A B 69 → False := by
  intro p na759 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 48 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth false 68 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na759 (aux759.mpr hand)

private theorem c26334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 49 → ¬ v t A B 759 → ¬ v t A B 52 → False := by
  intro p na759 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 48 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth false 51 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na759 (aux759.mpr hand)

private theorem c26335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := (aux760.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 72 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux760.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := ((aux760.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 55 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := ((aux760.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 49 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {2,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 149 → ¬ v t A B 760 → ¬ v t A B 173 → False := by
  intro p na760 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 48 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth true 72 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na760 (aux760.mpr hand)

private theorem c26344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 149 → ¬ v t A B 760 → ¬ v t A B 169 → False := by
  intro p na760 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 48 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth true 68 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na760 (aux760.mpr hand)

private theorem c26345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39666) : v t A B 149 → ¬ v t A B 760 → ¬ v t A B 152 → False := by
  intro p na760 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 48 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth true 51 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39666 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39666 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na760 (aux760.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39666 i j = true) : False := by
  have agree : Realizes G t 39666 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39666 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39666.unsat (v t A B) (show R39666.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 13 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 22 (by decide)⟩⟩, ⟨⟨no 26 (by decide), no 27 (by decide)⟩, ⟨no 30 (by decide), no 32 (by decide)⟩⟩⟩, ⟨⟨⟨no 34 (by decide), no 35 (by decide)⟩, ⟨no 36 (by decide), no 37 (by decide)⟩⟩, ⟨⟨no 47 (by decide), no 48 (by decide)⟩, ⟨no 49 (by decide), no 51 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 54 (by decide), no 55 (by decide)⟩, ⟨no 56 (by decide), no 64 (by decide)⟩⟩, ⟨⟨no 67 (by decide), no 68 (by decide)⟩, ⟨no 71 (by decide), no 72 (by decide)⟩⟩⟩, ⟨⟨⟨no 80 (by decide), no 83 (by decide)⟩, ⟨no 85 (by decide), row480 h.agree (rest t A B)⟩⟩, ⟨⟨row501 h.agree (rest t A B), row574 h.agree (rest t A B)⟩, ⟨row575 h.agree (rest t A B), row653 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row654 h.agree (rest t A B), row794 h.agree (rest t A B)⟩, ⟨row795 h.agree (rest t A B), row936 h.agree (rest t A B)⟩⟩, ⟨⟨row938 h.agree (rest t A B), row939 h.agree (rest t A B)⟩, ⟨row944 h.agree (rest t A B), row945 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row972 h.agree (rest t A B), row1070 h.agree (rest t A B)⟩, ⟨row1071 h.agree (rest t A B), row1149 h.agree (rest t A B)⟩⟩, ⟨⟨row1158 h.agree (rest t A B), row1278 h.agree (rest t A B)⟩, ⟨row1279 h.agree (rest t A B), row1358 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row1359 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1360 h.agree (rest t A B)⟩, ⟨row1361 h.agree (rest t A B), row1364 h.agree (rest t A B)⟩⟩, ⟨⟨row1365 h.agree (rest t A B), row1379 h.agree (rest t A B)⟩, ⟨row1396 h.agree (rest t A B), row1456 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1457 h.agree (rest t A B), row1458 h.agree (rest t A B)⟩, ⟨row1459 h.agree (rest t A B), row1468 h.agree (rest t A B)⟩⟩, ⟨⟨row1540 h.agree (rest t A B), row1541 h.agree (rest t A B)⟩, ⟨row1570 h.agree (rest t A B), row1571 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1626 h.agree (rest t A B), row1630 h.agree (rest t A B)⟩, ⟨row1631 h.agree (rest t A B), row1632 h.agree (rest t A B)⟩⟩, ⟨⟨row1648 h.agree (rest t A B), row1649 h.agree (rest t A B)⟩, ⟨row1651 h.agree (rest t A B), row1729 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1730 h.agree (rest t A B), row1731 h.agree (rest t A B)⟩, ⟨row1736 h.agree (rest t A B), row1737 h.agree (rest t A B)⟩⟩, ⟨⟨row1764 h.agree (rest t A B), row1765 h.agree (rest t A B)⟩, ⟨row1784 h.agree (rest t A B), row1858 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1859 h.agree (rest t A B), row1860 h.agree (rest t A B)⟩, ⟨row1861 h.agree (rest t A B), row1872 h.agree (rest t A B)⟩⟩, ⟨⟨row1932 h.agree (rest t A B), row1934 h.agree (rest t A B)⟩, ⟨row1935 h.agree (rest t A B), row1936 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1938 h.agree (rest t A B), row1939 h.agree (rest t A B)⟩, ⟨row1949 h.agree (rest t A B), row1951 h.agree (rest t A B)⟩⟩, ⟨⟨row2027 h.agree (rest t A B), row2082 h.agree (rest t A B)⟩, ⟨row2087 h.agree (rest t A B), row2090 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2092 h.agree (rest t A B), row2095 h.agree (rest t A B)⟩, ⟨row2096 h.agree (rest t A B), row2108 h.agree (rest t A B)⟩⟩, ⟨⟨row2109 h.agree (rest t A B), row2212 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2213 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2214 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2296 h.agree (rest t A B), row2318 h.agree (rest t A B)⟩, ⟨row2394 h.agree (rest t A B), row2398 h.agree (rest t A B)⟩⟩, ⟨⟨row2430 h.agree (rest t A B), row2502 h.agree (rest t A B)⟩, ⟨row2530 h.agree (rest t A B), row2594 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2614 h.agree (rest t A B), row2694 h.agree (rest t A B)⟩, ⟨row2696 h.agree (rest t A B), row2726 h.agree (rest t A B)⟩⟩, ⟨⟨row2864 h.agree (rest t A B), row2866 h.agree (rest t A B)⟩, ⟨row2872 h.agree (rest t A B), row2970 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2980 h.agree (rest t A B), row2998 h.agree (rest t A B)⟩, ⟨row3084 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3086 h.agree (rest t A B)⟩⟩, ⟨⟨row3087 h.agree (rest t A B), row3172 h.agree (rest t A B)⟩, ⟨row3173 h.agree (rest t A B), row3244 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3245 h.agree (rest t A B), row3256 h.agree (rest t A B)⟩, ⟨row3257 h.agree (rest t A B), row3354 h.agree (rest t A B)⟩⟩, ⟨⟨row3358 h.agree (rest t A B), row3359 h.agree (rest t A B)⟩, ⟨row3386 h.agree (rest t A B), row3387 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3492 h.agree (rest t A B), row3493 h.agree (rest t A B)⟩, ⟨row3499 h.agree (rest t A B), row3532 h.agree (rest t A B)⟩⟩, ⟨⟨row3632 h.agree (rest t A B), row3633 h.agree (rest t A B)⟩, ⟨row3704 h.agree (rest t A B), row3705 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3714 h.agree (rest t A B), row3715 h.agree (rest t A B)⟩, ⟨row3837 h.agree (rest t A B), row3840 h.agree (rest t A B)⟩⟩, ⟨⟨row3928 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3929 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3930 h.agree (rest t A B), row3931 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3935 h.agree (rest t A B), row3941 h.agree (rest t A B)⟩, ⟨row4025 h.agree (rest t A B), row4029 h.agree (rest t A B)⟩⟩, ⟨⟨row4031 h.agree (rest t A B), row4032 h.agree (rest t A B)⟩, ⟨row4033 h.agree (rest t A B), row4037 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4045 h.agree (rest t A B), row4058 h.agree (rest t A B)⟩, ⟨row4061 h.agree (rest t A B), row4065 h.agree (rest t A B)⟩⟩, ⟨⟨row4166 h.agree (rest t A B), row4167 h.agree (rest t A B)⟩, ⟨row4270 h.agree (rest t A B), row4271 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4355 h.agree (rest t A B), row4364 h.agree (rest t A B)⟩, ⟨row4365 h.agree (rest t A B), row4482 h.agree (rest t A B)⟩⟩, ⟨⟨row4483 h.agree (rest t A B), row4487 h.agree (rest t A B)⟩, ⟨row4582 h.agree (rest t A B), row4592 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4622 h.agree (rest t A B), row4623 h.agree (rest t A B)⟩, ⟨row4708 h.agree (rest t A B), row4709 h.agree (rest t A B)⟩⟩, ⟨⟨row4764 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4765 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5624 h.agree (rest t A B), row5704 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5800 h.agree (rest t A B), row5904 h.agree (rest t A B)⟩, ⟨row6018 h.agree (rest t A B), row6110 h.agree (rest t A B)⟩⟩, ⟨⟨row6244 h.agree (rest t A B), row6376 h.agree (rest t A B)⟩, ⟨row6452 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6454 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6455 h.agree (rest t A B), row6538 h.agree (rest t A B)⟩, ⟨row6539 h.agree (rest t A B), row6540 h.agree (rest t A B)⟩⟩, ⟨⟨row6542 h.agree (rest t A B), row6543 h.agree (rest t A B)⟩, ⟨row6544 h.agree (rest t A B), row6548 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6549 h.agree (rest t A B), row6563 h.agree (rest t A B)⟩, ⟨row6638 h.agree (rest t A B), row6639 h.agree (rest t A B)⟩⟩, ⟨⟨row6646 h.agree (rest t A B), row6647 h.agree (rest t A B)⟩, ⟨row6649 h.agree (rest t A B), row6650 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6653 h.agree (rest t A B), row6748 h.agree (rest t A B)⟩, ⟨row6749 h.agree (rest t A B), row6752 h.agree (rest t A B)⟩⟩, ⟨⟨row6753 h.agree (rest t A B), row6754 h.agree (rest t A B)⟩, ⟨row6756 h.agree (rest t A B), row6757 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6761 h.agree (rest t A B), row6768 h.agree (rest t A B)⟩, ⟨row6769 h.agree (rest t A B), row6776 h.agree (rest t A B)⟩⟩, ⟨⟨row6781 h.agree (rest t A B), row6868 h.agree (rest t A B)⟩, ⟨row6869 h.agree (rest t A B), row6872 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6873 h.agree (rest t A B), row6886 h.agree (rest t A B)⟩, ⟨row6887 h.agree (rest t A B), row6968 h.agree (rest t A B)⟩⟩, ⟨⟨row6969 h.agree (rest t A B), row6970 h.agree (rest t A B)⟩, ⟨row6971 h.agree (rest t A B), row7049 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7050 h.agree (rest t A B), row7051 h.agree (rest t A B)⟩, ⟨row7060 h.agree (rest t A B), row7061 h.agree (rest t A B)⟩⟩, ⟨⟨row7069 h.agree (rest t A B), row7200 h.agree (rest t A B)⟩, ⟨row7201 h.agree (rest t A B), row7204 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7205 h.agree (rest t A B), row7294 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7295 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7296 h.agree (rest t A B)⟩⟩, ⟨⟨row7297 h.agree (rest t A B), row7376 h.agree (rest t A B)⟩, ⟨row7380 h.agree (rest t A B), row7381 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7385 h.agree (rest t A B), row7386 h.agree (rest t A B)⟩, ⟨row7387 h.agree (rest t A B), row7398 h.agree (rest t A B)⟩⟩, ⟨⟨row7476 h.agree (rest t A B), row7477 h.agree (rest t A B)⟩, ⟨row7478 h.agree (rest t A B), row7479 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row7552 h.agree (rest t A B), row7556 h.agree (rest t A B)⟩, ⟨row7557 h.agree (rest t A B), row7560 h.agree (rest t A B)⟩⟩, ⟨⟨row7561 h.agree (rest t A B), row7573 h.agree (rest t A B)⟩, ⟨row7580 h.agree (rest t A B), row7582 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7702 h.agree (rest t A B), row7703 h.agree (rest t A B)⟩, ⟨row7706 h.agree (rest t A B), row7707 h.agree (rest t A B)⟩⟩, ⟨⟨row7804 h.agree (rest t A B), row7805 h.agree (rest t A B)⟩, ⟨row7884 h.agree (rest t A B), row7885 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7890 h.agree (rest t A B), row7891 h.agree (rest t A B)⟩, ⟨row8015 h.agree (rest t A B), row8026 h.agree (rest t A B)⟩⟩, ⟨⟨row8027 h.agree (rest t A B), row8144 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8145 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8146 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8150 h.agree (rest t A B), row8151 h.agree (rest t A B)⟩, ⟨row8238 h.agree (rest t A B), row8239 h.agree (rest t A B)⟩⟩, ⟨⟨row8322 h.agree (rest t A B), row8324 h.agree (rest t A B)⟩, ⟨row8325 h.agree (rest t A B), row8414 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8415 h.agree (rest t A B), row8416 h.agree (rest t A B)⟩, ⟨row8522 h.agree (rest t A B), row8530 h.agree (rest t A B)⟩⟩, ⟨⟨row8531 h.agree (rest t A B), row8532 h.agree (rest t A B)⟩, ⟨row8664 h.agree (rest t A B), row8666 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8667 h.agree (rest t A B), row8740 h.agree (rest t A B)⟩, ⟨row8742 h.agree (rest t A B), row8743 h.agree (rest t A B)⟩⟩, ⟨⟨row8748 h.agree (rest t A B), row8880 h.agree (rest t A B)⟩, ⟨row8890 h.agree (rest t A B), row8902 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8903 h.agree (rest t A B), row9012 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9013 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9014 h.agree (rest t A B)⟩⟩, ⟨⟨row9015 h.agree (rest t A B), row9017 h.agree (rest t A B)⟩, ⟨row9106 h.agree (rest t A B), row9107 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9198 h.agree (rest t A B), row9199 h.agree (rest t A B)⟩, ⟨row9201 h.agree (rest t A B), row9202 h.agree (rest t A B)⟩⟩, ⟨⟨row9204 h.agree (rest t A B), row9206 h.agree (rest t A B)⟩, ⟨row9208 h.agree (rest t A B), row9212 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9346 h.agree (rest t A B), row9347 h.agree (rest t A B)⟩, ⟨row9448 h.agree (rest t A B), row9449 h.agree (rest t A B)⟩⟩, ⟨⟨row9540 h.agree (rest t A B), row9541 h.agree (rest t A B)⟩, ⟨row9654 h.agree (rest t A B), row9655 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9782 h.agree (rest t A B), row9783 h.agree (rest t A B)⟩, ⟨row9870 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9871 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row10764 h.agree (rest t A B), row10765 h.agree (rest t A B)⟩, ⟨row10772 h.agree (rest t A B), row10854 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10855 h.agree (rest t A B), row10916 h.agree (rest t A B)⟩, ⟨row10917 h.agree (rest t A B), row11036 h.agree (rest t A B)⟩⟩, ⟨⟨row11037 h.agree (rest t A B), row11152 h.agree (rest t A B)⟩, ⟨row11153 h.agree (rest t A B), row11254 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11255 h.agree (rest t A B), row11332 h.agree (rest t A B)⟩, ⟨row11350 h.agree (rest t A B), row11351 h.agree (rest t A B)⟩⟩, ⟨⟨row11452 h.agree (rest t A B), row11453 h.agree (rest t A B)⟩, ⟨row11476 h.agree (rest t A B), row11564 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11565 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11572 h.agree (rest t A B)⟩, ⟨row11672 h.agree (rest t A B), row11756 h.agree (rest t A B)⟩⟩, ⟨⟨row11764 h.agree (rest t A B), row11866 h.agree (rest t A B)⟩, ⟨row11948 h.agree (rest t A B), row12078 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12206 h.agree (rest t A B), row12330 h.agree (rest t A B)⟩, ⟨row12410 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13241 h.agree (rest t A B)⟩⟩, ⟨⟨row13305 h.agree (rest t A B), row13413 h.agree (rest t A B)⟩, ⟨row13535 h.agree (rest t A B), row13643 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13721 h.agree (rest t A B), row13821 h.agree (rest t A B)⟩, ⟨row13985 h.agree (rest t A B), row14049 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14050 h.agree (rest t A B), row14051 h.agree (rest t A B)⟩, ⟨row14052 h.agree (rest t A B), row14053 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14058 h.agree (rest t A B), row14060 h.agree (rest t A B)⟩, ⟨row14061 h.agree (rest t A B), row14122 h.agree (rest t A B)⟩⟩, ⟨⟨row14123 h.agree (rest t A B), row14128 h.agree (rest t A B)⟩, ⟨row14129 h.agree (rest t A B), row14131 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row14134 h.agree (rest t A B), row14135 h.agree (rest t A B)⟩, ⟨row14202 h.agree (rest t A B), row14203 h.agree (rest t A B)⟩⟩, ⟨⟨row14212 h.agree (rest t A B), row14213 h.agree (rest t A B)⟩, ⟨row14230 h.agree (rest t A B), row14232 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14233 h.agree (rest t A B), row14314 h.agree (rest t A B)⟩, ⟨row14315 h.agree (rest t A B), row14320 h.agree (rest t A B)⟩⟩, ⟨⟨row14321 h.agree (rest t A B), row14323 h.agree (rest t A B)⟩, ⟨row14326 h.agree (rest t A B), row14327 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14414 h.agree (rest t A B), row14415 h.agree (rest t A B)⟩, ⟨row14430 h.agree (rest t A B), row14431 h.agree (rest t A B)⟩⟩, ⟨⟨row14470 h.agree (rest t A B), row14471 h.agree (rest t A B)⟩, ⟨row14518 h.agree (rest t A B), row14519 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14520 h.agree (rest t A B), row14522 h.agree (rest t A B)⟩, ⟨row14523 h.agree (rest t A B), row14524 h.agree (rest t A B)⟩⟩, ⟨⟨row14526 h.agree (rest t A B), row14527 h.agree (rest t A B)⟩, ⟨row14532 h.agree (rest t A B), row14534 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14535 h.agree (rest t A B), row14614 h.agree (rest t A B)⟩, ⟨row14615 h.agree (rest t A B), row14616 h.agree (rest t A B)⟩⟩, ⟨⟨row14617 h.agree (rest t A B), row14618 h.agree (rest t A B)⟩, ⟨row14620 h.agree (rest t A B), row14621 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14635 h.agree (rest t A B), row14636 h.agree (rest t A B)⟩, ⟨row14637 h.agree (rest t A B), row14638 h.agree (rest t A B)⟩⟩, ⟨⟨row14644 h.agree (rest t A B), row14645 h.agree (rest t A B)⟩, ⟨row14709 h.agree (rest t A B), row14744 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14745 h.agree (rest t A B), row14748 h.agree (rest t A B)⟩, ⟨row14749 h.agree (rest t A B), row14750 h.agree (rest t A B)⟩⟩, ⟨⟨row14751 h.agree (rest t A B), row14752 h.agree (rest t A B)⟩, ⟨row14755 h.agree (rest t A B), row14756 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14768 h.agree (rest t A B), row14776 h.agree (rest t A B)⟩, ⟨row14840 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14841 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14842 h.agree (rest t A B), row14914 h.agree (rest t A B)⟩, ⟨row14992 h.agree (rest t A B), row15082 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15208 h.agree (rest t A B), row15304 h.agree (rest t A B)⟩, ⟨row15410 h.agree (rest t A B), row15524 h.agree (rest t A B)⟩⟩, ⟨⟨row15624 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15626 h.agree (rest t A B)⟩, ⟨row15632 h.agree (rest t A B), row15732 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15790 h.agree (rest t A B), row15792 h.agree (rest t A B)⟩, ⟨row15894 h.agree (rest t A B), row16030 h.agree (rest t A B)⟩⟩, ⟨⟨row16136 h.agree (rest t A B), row16210 h.agree (rest t A B)⟩, ⟨row16238 h.agree (rest t A B), row16322 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16426 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17004 h.agree (rest t A B)⟩, ⟨row18103 h.agree (rest t A B), row18181 h.agree (rest t A B)⟩⟩, ⟨⟨row18187 h.agree (rest t A B), row18251 h.agree (rest t A B)⟩, ⟨row18259 h.agree (rest t A B), row18359 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18441 h.agree (rest t A B), row18443 h.agree (rest t A B)⟩, ⟨row18545 h.agree (rest t A B), row18557 h.agree (rest t A B)⟩⟩, ⟨⟨row18657 h.agree (rest t A B), row18659 h.agree (rest t A B)⟩, ⟨row18673 h.agree (rest t A B), row18785 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18791 h.agree (rest t A B), row18867 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19598 h.agree (rest t A B), row19602 h.agree (rest t A B)⟩⟩, ⟨⟨row19603 h.agree (rest t A B), row19674 h.agree (rest t A B)⟩, ⟨row19675 h.agree (rest t A B), row19754 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19759 h.agree (rest t A B), row19761 h.agree (rest t A B)⟩, ⟨row19782 h.agree (rest t A B), row19878 h.agree (rest t A B)⟩⟩, ⟨⟨row19879 h.agree (rest t A B), row19980 h.agree (rest t A B)⟩, ⟨row19981 h.agree (rest t A B), row20072 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20073 h.agree (rest t A B), row20084 h.agree (rest t A B)⟩, ⟨row20085 h.agree (rest t A B), row20163 h.agree (rest t A B)⟩⟩, ⟨⟨row20189 h.agree (rest t A B), row20194 h.agree (rest t A B)⟩, ⟨row20195 h.agree (rest t A B), row20286 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20296 h.agree (rest t A B), row20297 h.agree (rest t A B)⟩, ⟨row20368 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20369 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21178 h.agree (rest t A B), row21246 h.agree (rest t A B)⟩, ⟨row21338 h.agree (rest t A B), row21434 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row21446 h.agree (rest t A B), row21554 h.agree (rest t A B)⟩, ⟨row21558 h.agree (rest t A B), row21632 h.agree (rest t A B)⟩⟩, ⟨⟨row21732 h.agree (rest t A B), row21740 h.agree (rest t A B)⟩, ⟨row21876 h.agree (rest t A B), row21958 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row22756 h.agree (rest t A B), row22762 h.agree (rest t A B)⟩, ⟨row22763 h.agree (rest t A B), row22826 h.agree (rest t A B)⟩⟩, ⟨⟨row22832 h.agree (rest t A B), row22833 h.agree (rest t A B)⟩, ⟨row22838 h.agree (rest t A B), row22912 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22913 h.agree (rest t A B), row22914 h.agree (rest t A B)⟩, ⟨row22990 h.agree (rest t A B), row22991 h.agree (rest t A B)⟩⟩, ⟨⟨row23008 h.agree (rest t A B), row23102 h.agree (rest t A B)⟩, ⟨row23104 h.agree (rest t A B), row23106 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23107 h.agree (rest t A B), row23110 h.agree (rest t A B)⟩, ⟨row23111 h.agree (rest t A B), row23200 h.agree (rest t A B)⟩⟩, ⟨⟨row23204 h.agree (rest t A B), row23205 h.agree (rest t A B)⟩, ⟨row23206 h.agree (rest t A B), row23221 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row23320 h.agree (rest t A B), row23334 h.agree (rest t A B)⟩, ⟨row23335 h.agree (rest t A B), row23412 h.agree (rest t A B)⟩⟩, ⟨⟨row23414 h.agree (rest t A B), row23444 h.agree (rest t A B)⟩, ⟨row23445 h.agree (rest t A B), row23530 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row23531 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23532 h.agree (rest t A B)⟩, ⟨row23533 h.agree (rest t A B), row23536 h.agree (rest t A B)⟩⟩, ⟨⟨row23537 h.agree (rest t A B), row23606 h.agree (rest t A B)⟩, ⟨row23607 h.agree (rest t A B), row23608 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23609 h.agree (rest t A B), row23692 h.agree (rest t A B)⟩, ⟨row23693 h.agree (rest t A B), row23697 h.agree (rest t A B)⟩⟩, ⟨⟨row23698 h.agree (rest t A B), row23699 h.agree (rest t A B)⟩, ⟨row23709 h.agree (rest t A B), row23721 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23784 h.agree (rest t A B), row23785 h.agree (rest t A B)⟩, ⟨row23786 h.agree (rest t A B), row23789 h.agree (rest t A B)⟩⟩, ⟨⟨row23791 h.agree (rest t A B), row23800 h.agree (rest t A B)⟩, ⟨row23801 h.agree (rest t A B), row23898 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row23899 h.agree (rest t A B), row23990 h.agree (rest t A B)⟩, ⟨row23991 h.agree (rest t A B), row23993 h.agree (rest t A B)⟩⟩, ⟨⟨row24001 h.agree (rest t A B), row24005 h.agree (rest t A B)⟩, ⟨row24080 h.agree (rest t A B), row24081 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24094 h.agree (rest t A B), row24095 h.agree (rest t A B)⟩, ⟨row24100 h.agree (rest t A B), row24101 h.agree (rest t A B)⟩⟩, ⟨⟨row24192 h.agree (rest t A B), row24193 h.agree (rest t A B)⟩, ⟨row24194 h.agree (rest t A B), row24195 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24209 h.agree (rest t A B), row24224 h.agree (rest t A B)⟩, ⟨row24225 h.agree (rest t A B), row24312 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row24313 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24337 h.agree (rest t A B)⟩, ⟨row24413 h.agree (rest t A B), row24473 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24593 h.agree (rest t A B), row24689 h.agree (rest t A B)⟩, ⟨row24813 h.agree (rest t A B), row24909 h.agree (rest t A B)⟩⟩, ⟨⟨row25039 h.agree (rest t A B), row25121 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c25962 h, c25964 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25974 h, c25975 h⟩, ⟨c25977, c25981⟩⟩, ⟨⟨c25990 h, c25993⟩, ⟨c25994, c25997⟩⟩⟩, ⟨⟨⟨c25998, c26000⟩, ⟨c26002, c26004⟩⟩, ⟨⟨c26005 h, c26006 h⟩, ⟨c26008, c26012⟩⟩⟩⟩, ⟨⟨⟨⟨c26021 h, c26022⟩, ⟨c26024, c26028⟩⟩, ⟨⟨c26036 h, c26038 h⟩, ⟨c26048 h, c26049 h⟩⟩⟩, ⟨⟨⟨c26051, c26052⟩, ⟨c26055, c26056⟩⟩, ⟨⟨c26064 h, c26074⟩, ⟨c26076, c26078⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26079 h, c26080 h⟩, ⟨c26081, c26082⟩⟩, ⟨⟨c26086, c26091 h⟩, ⟨c26093 h, c26094⟩⟩⟩, ⟨⟨⟨c26095 h, c26096⟩, ⟨c26106 h, c26108 h⟩⟩, ⟨⟨c26109, c26111 h⟩, ⟨c26112 h, c26113 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26161, c26190⟩, ⟨c26192, c26198⟩⟩, ⟨⟨c26200, c26205 h⟩, ⟨c26208, c26209⟩⟩⟩, ⟨⟨⟨c26211, c26213⟩, ⟨c26216 h, c26217 h⟩⟩, ⟨⟨c26218 h, c26219⟩, ⟨c26220, c26222⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26224, c26227 h⟩, ⟨c26228 h, c26229 h⟩⟩, ⟨⟨c26235, c26238⟩, ⟨c26271, c26275 h⟩⟩⟩, ⟨⟨⟨c26324, c26325⟩, ⟨c26327, c26329⟩⟩, ⟨⟨c26332 h, c26333 h⟩, ⟨c26334 h, c26335⟩⟩⟩⟩, ⟨⟨⟨c26336, c26338⟩, ⟨c26340, c26343 h⟩⟩, ⟨c26344 h, c26345 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39666
