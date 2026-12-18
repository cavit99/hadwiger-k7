import Section6Pilot.Attach104168
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch05
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104168
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104168 Attach104168 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 699 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 702 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 705 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 708 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 711 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 714 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 715 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4
  | 716 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5
  | 717 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 720 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 721 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4
  | 722 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5
  | 723 => endFull t A B {0,1,2} {3,5,6} 4 3
  | 730 => ordFull t A {0,1,2} {3,5,6} 4 5
  | 731 => ordFull t A {0,1,2} {3,5,6} 4 6
  | 741 => ordFull t A {3,5,6} {0,1,2} 4 2
  | 742 => ordFull t B {3,5,6} {0,1,2} 4 2
  | 743 => endFull t A B {0,1,2} {4,5,6} 3 4
  | 750 => ordFull t A {0,1,2} {4,5,6} 3 5
  | 751 => ordFull t A {0,1,2} {4,5,6} 3 6
  | 761 => ordFull t A {4,5,6} {0,1,2} 3 1
  | 762 => ordFull t B {4,5,6} {0,1,2} 3 1
  | 763 => ordFull t A {1,3,5} {2,4,6} 0 2
  | 764 => ordFull t B {1,3,5} {2,4,6} 0 2
  | 765 => ordFull t A {2,4,6} {1,3,5} 0 1
  | 766 => ordFull t B {2,4,6} {1,3,5} 0 1
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104168.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104168.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104168.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104168.val Selector.valuation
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

private theorem aux699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 699 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 720 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 720 (by decide)]
  rfl

private theorem aux721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 721 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 721 (by decide)]
  rfl

private theorem aux722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 722 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 722 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ endFull t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 730 ↔ ordFull t A {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 730 (by decide)]
  rfl

private theorem aux731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 731 ↔ ordFull t A {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 731 (by decide)]
  rfl

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ ordFull t A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ ordFull t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ endFull t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ ordFull t A {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ ordFull t A {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ ordFull t B {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ ordFull t A {1,3,5} {2,4,6} 0 2 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ ordFull t B {1,3,5} {2,4,6} 0 2 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ ordFull t A {2,4,6} {1,3,5} 0 1 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

private theorem aux766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 766 ↔ ordFull t B {2,4,6} {1,3,5} 0 1 := by
  unfold v Attach104168.val Selector.valuation
  rw [Membership.selector 766 (by decide)]
  rfl

private theorem c25293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 699 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux699.mpr h3)

private theorem c25296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 702 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux702.mpr h3)

private theorem c25313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 103 → ¬ v t A B 109 → ¬ v t A B 102 → ¬ v t A B 705 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux705.mpr h3)

private theorem c25326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 103 → ¬ v t A B 104 → ¬ v t A B 106 → ¬ v t A B 708 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux708.mpr h3)

private theorem c25342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 711 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux711.mpr h3)

private theorem c25357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 714 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux714.mpr h3)

private theorem c25372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux715.mp p).1)

private theorem c25383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux716.mp p).1)

private theorem c25385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 715 → ¬ v t A B 716 → ¬ v t A B 106 → False := by
  intro p n0 n1 nb
  rcases (aux714.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux715.mpr hp)
  · exact n1 (aux716.mpr hq)

private theorem c25386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 105 → ¬ v t A B 107 → ¬ v t A B 108 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 105 → ¬ v t A B 107 → ¬ v t A B 102 → ¬ v t A B 717 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux717.mpr h3)

private theorem c25388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 105 → ¬ v t A B 108 → ¬ v t A B 106 → ¬ v t A B 720 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux720.mpr h3)

private theorem c25404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 721 → ¬ v t A B 2 → ¬ v t A B 5 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 80) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [2, 5, 8] (by decide +kernel) (aux721.mp p).2

private theorem c25415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 722 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux722.mp p).2

private theorem c25416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 721 → ¬ v t A B 722 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux720.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux721.mpr hp)
  · exact n1 (aux722.mpr hq)

private theorem c25417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 11 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((litPat false 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 112 → ¬ v t A B 180 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((litPat true 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 12 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((litPat false 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 113 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((litPat true 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 31 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((litPat false 30 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 132 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat true 66 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((litPat true 30 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 33 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((litPat false 32 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 134 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((litPat true 32 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c25435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 5 → ¬ v t A B 8 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c25437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux723.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 730 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux730.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 731 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux731.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 1 → ¬ v t A B 723 → ¬ v t A B 730 → ¬ v t A B 731 → ¬ v t A B 9 → False := by
  intro p na723 na730 na731 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104168 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104168 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na723 (aux723.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104168 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na730 (aux730.mpr hand)
    · exact na731 (aux731.mpr hand)

private theorem c25531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux741.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux741.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux741.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux741.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 1 → ¬ v t A B 741 → ¬ v t A B 51 → False := by
  intro p na741 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 50 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na741 (aux741.mpr hand)

private theorem c25540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 1 → ¬ v t A B 741 → ¬ v t A B 41 → False := by
  intro p na741 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na741 (aux741.mpr hand)

private theorem c25541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 1 → ¬ v t A B 741 → ¬ v t A B 19 → False := by
  intro p na741 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na741 (aux741.mpr hand)

private theorem c25542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := (aux742.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux742.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux742.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux742.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 102 → ¬ v t A B 742 → ¬ v t A B 152 → False := by
  intro p na742 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 50 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na742 (aux742.mpr hand)

private theorem c25551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 102 → ¬ v t A B 742 → ¬ v t A B 142 → False := by
  intro p na742 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na742 (aux742.mpr hand)

private theorem c25552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 102 → ¬ v t A B 742 → ¬ v t A B 120 → False := by
  intro p na742 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na742 (aux742.mpr hand)

private theorem c25553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux743.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux750.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux751.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 5 → ¬ v t A B 743 → ¬ v t A B 750 → ¬ v t A B 751 → ¬ v t A B 9 → False := by
  intro p na743 na750 na751 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104168 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104168 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na743 (aux743.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104168 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na750 (aux750.mpr hand)
    · exact na751 (aux751.mpr hand)

private theorem c25647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := (aux761.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux761.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux761.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux761.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 5 → ¬ v t A B 761 → ¬ v t A B 55 → False := by
  intro p na761 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 54 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na761 (aux761.mpr hand)

private theorem c25656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 5 → ¬ v t A B 761 → ¬ v t A B 45 → False := by
  intro p na761 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na761 (aux761.mpr hand)

private theorem c25657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 5 → ¬ v t A B 761 → ¬ v t A B 24 → False := by
  intro p na761 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na761 (aux761.mpr hand)

private theorem c25658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := (aux762.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux762.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 109 → False := by
  intro p deny
  have mem := ((aux762.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 107 → False := by
  intro p deny
  have mem := ((aux762.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 106 → ¬ v t A B 762 → ¬ v t A B 156 → False := by
  intro p na762 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 54 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na762 (aux762.mpr hand)

private theorem c25667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 106 → ¬ v t A B 762 → ¬ v t A B 146 → False := by
  intro p na762 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na762 (aux762.mpr hand)

private theorem c25668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 106 → ¬ v t A B 762 → ¬ v t A B 125 → False := by
  intro p na762 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104168 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104168 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na762 (aux762.mpr hand)

private theorem c25669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 67 → False := by
  intro p deny
  have mem := (aux763.mp p).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 66 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 75 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 63 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 62 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 61 → ¬ v t A B 763 → ¬ v t A B 67 → False := by
  intro p na763 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 60 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth false 66 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104168 0 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104168 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104168 0 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na763 (aux763.mpr hand)

private theorem c25678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 61 → ¬ v t A B 763 → ¬ v t A B 66 → False := by
  intro p na763 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 60 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth false 65 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {1,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104168 0 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104168 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104168 0 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na763 (aux763.mpr hand)

private theorem c25680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := (aux764.mp p).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 180 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 75 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 162 → ¬ v t A B 764 → ¬ v t A B 168 → False := by
  intro p na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 60 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104168 0 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104168 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104168 0 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na764 (aux764.mpr hand)

private theorem c25689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 162 → ¬ v t A B 764 → ¬ v t A B 167 → False := by
  intro p na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 60 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth true 65 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {1,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104168 0 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104168 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104168 0 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na764 (aux764.mpr hand)

private theorem c25691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := (aux765.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := ((aux765.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 65 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 61 → ¬ v t A B 765 → ¬ v t A B 79 → False := by
  intro p na765 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 60 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth false 78 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104168 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104168 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104168 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na765 (aux765.mpr hand)

private theorem c25700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 61 → ¬ v t A B 765 → ¬ v t A B 76 → False := by
  intro p na765 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 60 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth false 75 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104168 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104168 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104168 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na765 (aux765.mpr hand)

private theorem c25701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 61 → ¬ v t A B 765 → ¬ v t A B 63 → False := by
  intro p na765 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 60 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth false 62 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104168 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104168 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104168 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na765 (aux765.mpr hand)

private theorem c25702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 180 → False := by
  intro p deny
  have mem := (aux766.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := ((aux766.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux766.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 65 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104168) : v t A B 162 → ¬ v t A B 766 → ¬ v t A B 164 → False := by
  intro p na766 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 60 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth true 62 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104168 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104168 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104168 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na766 (aux766.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104168 i j = true) : False := by
  have agree : Realizes G t 104168 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104168 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104168.unsat (v t A B) (show R104168.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 18 (by decide)⟩, ⟨no 19 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 27 (by decide), no 40 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 44 (by decide), no 50 (by decide)⟩, ⟨no 51 (by decide), no 52 (by decide)⟩⟩, ⟨⟨no 53 (by decide), no 54 (by decide)⟩, ⟨no 55 (by decide), no 56 (by decide)⟩⟩⟩, ⟨⟨⟨no 57 (by decide), no 58 (by decide)⟩, ⟨no 60 (by decide), no 61 (by decide)⟩⟩, ⟨⟨no 62 (by decide), no 65 (by decide)⟩, ⟨no 66 (by decide), no 75 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 78 (by decide), no 85 (by decide)⟩, ⟨row475 h.agree (rest t A B), row476 h.agree (rest t A B)⟩⟩, ⟨⟨row479 h.agree (rest t A B), row480 h.agree (rest t A B)⟩, ⟨row487 h.agree (rest t A B), row488 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row505 h.agree (rest t A B), row506 h.agree (rest t A B)⟩, ⟨row567 h.agree (rest t A B), row568 h.agree (rest t A B)⟩⟩, ⟨⟨row571 h.agree (rest t A B), row572 h.agree (rest t A B)⟩, ⟨row647 h.agree (rest t A B), row648 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row650 h.agree (rest t A B), row652 h.agree (rest t A B)⟩, ⟨row656 h.agree (rest t A B), row661 h.agree (rest t A B)⟩⟩, ⟨⟨row762 h.agree (rest t A B), row763 h.agree (rest t A B)⟩, ⟨row764 h.agree (rest t A B), row766 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row769 h.agree (rest t A B), row770 h.agree (rest t A B)⟩, ⟨row855 h.agree (rest t A B), row856 h.agree (rest t A B)⟩⟩, ⟨⟨row857 h.agree (rest t A B), row858 h.agree (rest t A B)⟩, ⟨row860 h.agree (rest t A B), row867 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row883 h.agree (rest t A B), row916 h.agree (rest t A B)⟩, ⟨row997 h.agree (rest t A B), row1006 h.agree (rest t A B)⟩⟩, ⟨⟨row1039 h.agree (rest t A B), row1040 h.agree (rest t A B)⟩, ⟨row1125 h.agree (rest t A B), row1126 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1127 h.agree (rest t A B), row1128 h.agree (rest t A B)⟩, ⟨row1131 h.agree (rest t A B), row1132 h.agree (rest t A B)⟩⟩, ⟨⟨row1223 h.agree (rest t A B), row1224 h.agree (rest t A B)⟩, ⟨row1227 h.agree (rest t A B), row1228 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1297 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1298 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1299 h.agree (rest t A B), row1300 h.agree (rest t A B)⟩⟩, ⟨⟨row1301 h.agree (rest t A B), row1302 h.agree (rest t A B)⟩, ⟨row1303 h.agree (rest t A B), row1311 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1317 h.agree (rest t A B), row1330 h.agree (rest t A B)⟩, ⟨row1391 h.agree (rest t A B), row1393 h.agree (rest t A B)⟩⟩, ⟨⟨row1395 h.agree (rest t A B), row1398 h.agree (rest t A B)⟩, ⟨row1399 h.agree (rest t A B), row1405 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1406 h.agree (rest t A B), row1449 h.agree (rest t A B)⟩, ⟨row1505 h.agree (rest t A B), row1506 h.agree (rest t A B)⟩⟩, ⟨⟨row1507 h.agree (rest t A B), row1509 h.agree (rest t A B)⟩, ⟨row1510 h.agree (rest t A B), row1585 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1586 h.agree (rest t A B), row1594 h.agree (rest t A B)⟩, ⟨row1609 h.agree (rest t A B), row1679 h.agree (rest t A B)⟩⟩, ⟨⟨row1680 h.agree (rest t A B), row1682 h.agree (rest t A B)⟩, ⟨row1685 h.agree (rest t A B), row1688 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1689 h.agree (rest t A B), row1691 h.agree (rest t A B)⟩, ⟨row1693 h.agree (rest t A B), row1703 h.agree (rest t A B)⟩⟩, ⟨⟨row1707 h.agree (rest t A B), row1740 h.agree (rest t A B)⟩, ⟨row1823 h.agree (rest t A B), row1824 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1826 h.agree (rest t A B), row1831 h.agree (rest t A B)⟩, ⟨row1832 h.agree (rest t A B), row1843 h.agree (rest t A B)⟩⟩, ⟨⟨row1921 h.agree (rest t A B), row1922 h.agree (rest t A B)⟩, ⟨row1923 h.agree (rest t A B), row1925 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1928 h.agree (rest t A B), row1929 h.agree (rest t A B)⟩, ⟨row1936 h.agree (rest t A B), row1961 h.agree (rest t A B)⟩⟩, ⟨⟨row1962 h.agree (rest t A B), row2047 h.agree (rest t A B)⟩, ⟨row2048 h.agree (rest t A B), row2052 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2065 h.agree (rest t A B), row2121 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2122 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2123 h.agree (rest t A B)⟩⟩, ⟨⟨row2124 h.agree (rest t A B), row2191 h.agree (rest t A B)⟩, ⟨row2192 h.agree (rest t A B), row2193 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2200 h.agree (rest t A B), row2286 h.agree (rest t A B)⟩, ⟨row2296 h.agree (rest t A B), row2297 h.agree (rest t A B)⟩⟩, ⟨⟨row2371 h.agree (rest t A B), row2372 h.agree (rest t A B)⟩, ⟨row2374 h.agree (rest t A B), row2463 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2474 h.agree (rest t A B), row2476 h.agree (rest t A B)⟩, ⟨row2549 h.agree (rest t A B), row2550 h.agree (rest t A B)⟩⟩, ⟨⟨row2551 h.agree (rest t A B), row2552 h.agree (rest t A B)⟩, ⟨row2553 h.agree (rest t A B), row2554 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2556 h.agree (rest t A B), row2557 h.agree (rest t A B)⟩, ⟨row2568 h.agree (rest t A B), row2694 h.agree (rest t A B)⟩⟩, ⟨⟨row2698 h.agree (rest t A B), row2717 h.agree (rest t A B)⟩, ⟨row2814 h.agree (rest t A B), row2816 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2817 h.agree (rest t A B), row2818 h.agree (rest t A B)⟩, ⟨row2905 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2906 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3715 h.agree (rest t A B), row3724 h.agree (rest t A B)⟩, ⟨row3749 h.agree (rest t A B), row3807 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3808 h.agree (rest t A B), row3813 h.agree (rest t A B)⟩, ⟨row3891 h.agree (rest t A B), row3892 h.agree (rest t A B)⟩⟩, ⟨⟨row3893 h.agree (rest t A B), row3981 h.agree (rest t A B)⟩, ⟨row3982 h.agree (rest t A B), row3983 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4093 h.agree (rest t A B), row4109 h.agree (rest t A B)⟩, ⟨row4110 h.agree (rest t A B), row4117 h.agree (rest t A B)⟩⟩, ⟨⟨row4213 h.agree (rest t A B), row4217 h.agree (rest t A B)⟩, ⟨row4218 h.agree (rest t A B), row4309 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4335 h.agree (rest t A B), row4341 h.agree (rest t A B)⟩, ⟨row4342 h.agree (rest t A B), row4437 h.agree (rest t A B)⟩⟩, ⟨⟨row4475 h.agree (rest t A B), row4476 h.agree (rest t A B)⟩, ⟨row4553 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4554 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row4556 h.agree (rest t A B), row4684 h.agree (rest t A B)⟩, ⟨row4736 h.agree (rest t A B), row4740 h.agree (rest t A B)⟩⟩, ⟨⟨row4860 h.agree (rest t A B), row4934 h.agree (rest t A B)⟩, ⟨row5054 h.agree (rest t A B), row5172 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5302 h.agree (rest t A B), row5376 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5377 h.agree (rest t A B), row5489 h.agree (rest t A B)⟩⟩, ⟨⟨row5569 h.agree (rest t A B), row5653 h.agree (rest t A B)⟩, ⟨row5745 h.agree (rest t A B), row5749 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5821 h.agree (rest t A B), row5823 h.agree (rest t A B)⟩, ⟨row5841 h.agree (rest t A B), row5947 h.agree (rest t A B)⟩⟩, ⟨⟨row5953 h.agree (rest t A B), row6045 h.agree (rest t A B)⟩, ⟨row6117 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6123 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6124 h.agree (rest t A B), row6198 h.agree (rest t A B)⟩, ⟨row6223 h.agree (rest t A B), row6224 h.agree (rest t A B)⟩⟩, ⟨⟨row6311 h.agree (rest t A B), row6316 h.agree (rest t A B)⟩, ⟨row6346 h.agree (rest t A B), row6348 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6418 h.agree (rest t A B), row6435 h.agree (rest t A B)⟩, ⟨row6436 h.agree (rest t A B), row6507 h.agree (rest t A B)⟩⟩, ⟨⟨row6508 h.agree (rest t A B), row6510 h.agree (rest t A B)⟩, ⟨row6516 h.agree (rest t A B), row6599 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6602 h.agree (rest t A B), row6606 h.agree (rest t A B)⟩, ⟨row6614 h.agree (rest t A B), row6668 h.agree (rest t A B)⟩⟩, ⟨⟨row6711 h.agree (rest t A B), row6714 h.agree (rest t A B)⟩, ⟨row6716 h.agree (rest t A B), row6720 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6732 h.agree (rest t A B), row6865 h.agree (rest t A B)⟩, ⟨row6866 h.agree (rest t A B), row6873 h.agree (rest t A B)⟩⟩, ⟨⟨row6874 h.agree (rest t A B), row6907 h.agree (rest t A B)⟩, ⟨row6969 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6970 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row6972 h.agree (rest t A B), row6975 h.agree (rest t A B)⟩, ⟨row6976 h.agree (rest t A B), row7057 h.agree (rest t A B)⟩⟩, ⟨⟨row7060 h.agree (rest t A B), row7064 h.agree (rest t A B)⟩, ⟨row7086 h.agree (rest t A B), row7163 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7164 h.agree (rest t A B), row7172 h.agree (rest t A B)⟩, ⟨row7257 h.agree (rest t A B), row7258 h.agree (rest t A B)⟩⟩, ⟨⟨row7260 h.agree (rest t A B), row7264 h.agree (rest t A B)⟩, ⟨row7272 h.agree (rest t A B), row7310 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7370 h.agree (rest t A B), row7375 h.agree (rest t A B)⟩, ⟨row7491 h.agree (rest t A B), row7492 h.agree (rest t A B)⟩⟩, ⟨⟨row7494 h.agree (rest t A B), row7584 h.agree (rest t A B)⟩, ⟨row7607 h.agree (rest t A B), row7738 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7741 h.agree (rest t A B), row7742 h.agree (rest t A B)⟩, ⟨row7845 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7846 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row7847 h.agree (rest t A B), row7848 h.agree (rest t A B)⟩, ⟨row7921 h.agree (rest t A B), row7922 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8009 h.agree (rest t A B), row8010 h.agree (rest t A B)⟩, ⟨row8011 h.agree (rest t A B), row8079 h.agree (rest t A B)⟩⟩, ⟨⟨row8088 h.agree (rest t A B), row8202 h.agree (rest t A B)⟩, ⟨row8209 h.agree (rest t A B), row8213 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8279 h.agree (rest t A B), row8280 h.agree (rest t A B)⟩, ⟨row8360 h.agree (rest t A B), row8379 h.agree (rest t A B)⟩⟩, ⟨⟨row8381 h.agree (rest t A B), row8495 h.agree (rest t A B)⟩, ⟨row8496 h.agree (rest t A B), row8593 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row8594 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8605 h.agree (rest t A B)⟩, ⟨row8606 h.agree (rest t A B), row8684 h.agree (rest t A B)⟩⟩, ⟨⟨row8685 h.agree (rest t A B), row8686 h.agree (rest t A B)⟩, ⟨row8782 h.agree (rest t A B), row8784 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8796 h.agree (rest t A B), row8819 h.agree (rest t A B)⟩, ⟨row8820 h.agree (rest t A B), row8906 h.agree (rest t A B)⟩⟩, ⟨⟨row8907 h.agree (rest t A B), row8908 h.agree (rest t A B)⟩, ⟨row8995 h.agree (rest t A B), row8996 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9086 h.agree (rest t A B), row9094 h.agree (rest t A B)⟩, ⟨row9096 h.agree (rest t A B), row9097 h.agree (rest t A B)⟩⟩, ⟨⟨row9178 h.agree (rest t A B), row9185 h.agree (rest t A B)⟩, ⟨row9186 h.agree (rest t A B), row9296 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9300 h.agree (rest t A B), row9316 h.agree (rest t A B)⟩, ⟨row9327 h.agree (rest t A B), row9405 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row9406 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9411 h.agree (rest t A B)⟩, ⟨row9412 h.agree (rest t A B), row9487 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9488 h.agree (rest t A B), row9591 h.agree (rest t A B)⟩, ⟨row9592 h.agree (rest t A B), row9671 h.agree (rest t A B)⟩⟩, ⟨⟨row9672 h.agree (rest t A B), row9771 h.agree (rest t A B)⟩, ⟨row9772 h.agree (rest t A B), row9858 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9883 h.agree (rest t A B), row9995 h.agree (rest t A B)⟩, ⟨row9996 h.agree (rest t A B), row10088 h.agree (rest t A B)⟩⟩, ⟨⟨row10111 h.agree (rest t A B), row10205 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10206 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11019 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11020 h.agree (rest t A B), row11022 h.agree (rest t A B)⟩, ⟨row11102 h.agree (rest t A B), row11103 h.agree (rest t A B)⟩⟩, ⟨⟨row11107 h.agree (rest t A B), row11127 h.agree (rest t A B)⟩, ⟨row11128 h.agree (rest t A B), row11208 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11209 h.agree (rest t A B), row11210 h.agree (rest t A B)⟩, ⟨row11301 h.agree (rest t A B), row11352 h.agree (rest t A B)⟩⟩, ⟨⟨row11419 h.agree (rest t A B), row11432 h.agree (rest t A B)⟩, ⟨row11442 h.agree (rest t A B), row11535 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11536 h.agree (rest t A B), row11563 h.agree (rest t A B)⟩, ⟨row11564 h.agree (rest t A B), row11627 h.agree (rest t A B)⟩⟩, ⟨⟨row11628 h.agree (rest t A B), row11644 h.agree (rest t A B)⟩, ⟨row11660 h.agree (rest t A B), row11787 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11788 h.agree (rest t A B), row11825 h.agree (rest t A B)⟩, ⟨row11826 h.agree (rest t A B), row11889 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11890 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11895 h.agree (rest t A B)⟩, ⟨row11896 h.agree (rest t A B), row11897 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row11970 h.agree (rest t A B), row11971 h.agree (rest t A B)⟩, ⟨row11972 h.agree (rest t A B), row11975 h.agree (rest t A B)⟩⟩, ⟨⟨row11993 h.agree (rest t A B), row11994 h.agree (rest t A B)⟩, ⟨row12083 h.agree (rest t A B), row12085 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12088 h.agree (rest t A B), row12120 h.agree (rest t A B)⟩, ⟨row12189 h.agree (rest t A B), row12190 h.agree (rest t A B)⟩⟩, ⟨⟨row12205 h.agree (rest t A B), row12206 h.agree (rest t A B)⟩, ⟨row12279 h.agree (rest t A B), row12280 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12285 h.agree (rest t A B), row12290 h.agree (rest t A B)⟩, ⟨row12371 h.agree (rest t A B), row12373 h.agree (rest t A B)⟩⟩, ⟨⟨row12374 h.agree (rest t A B), row12376 h.agree (rest t A B)⟩, ⟨row12378 h.agree (rest t A B), row12382 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12386 h.agree (rest t A B), row12442 h.agree (rest t A B)⟩, ⟨row12483 h.agree (rest t A B), row12484 h.agree (rest t A B)⟩⟩, ⟨⟨row12486 h.agree (rest t A B), row12507 h.agree (rest t A B)⟩, ⟨row12527 h.agree (rest t A B), row12638 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12639 h.agree (rest t A B), row12643 h.agree (rest t A B)⟩, ⟨row12644 h.agree (rest t A B), row12741 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12742 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12743 h.agree (rest t A B)⟩, ⟨row12744 h.agree (rest t A B), row12817 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12818 h.agree (rest t A B), row12913 h.agree (rest t A B)⟩, ⟨row12915 h.agree (rest t A B), row12916 h.agree (rest t A B)⟩⟩, ⟨⟨row12983 h.agree (rest t A B), row12984 h.agree (rest t A B)⟩, ⟨row13070 h.agree (rest t A B), row13075 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13141 h.agree (rest t A B), row13144 h.agree (rest t A B)⟩, ⟨row13146 h.agree (rest t A B), row13148 h.agree (rest t A B)⟩⟩, ⟨⟨row13152 h.agree (rest t A B), row13264 h.agree (rest t A B)⟩, ⟨row13279 h.agree (rest t A B), row13291 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13399 h.agree (rest t A B), row13400 h.agree (rest t A B)⟩, ⟨row13489 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13490 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14117 h.agree (rest t A B), row14229 h.agree (rest t A B)⟩, ⟨row14313 h.agree (rest t A B), row14347 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14403 h.agree (rest t A B), row14405 h.agree (rest t A B)⟩, ⟨row14485 h.agree (rest t A B), row14489 h.agree (rest t A B)⟩⟩, ⟨⟨row14579 h.agree (rest t A B), row14581 h.agree (rest t A B)⟩, ⟨row14691 h.agree (rest t A B), row14697 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14703 h.agree (rest t A B), row14811 h.agree (rest t A B)⟩, ⟨row14815 h.agree (rest t A B), row14907 h.agree (rest t A B)⟩⟩, ⟨⟨row14923 h.agree (rest t A B), row14931 h.agree (rest t A B)⟩, ⟨row15035 h.agree (rest t A B), row15071 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15151 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15153 h.agree (rest t A B)⟩, ⟨row15227 h.agree (rest t A B), row15297 h.agree (rest t A B)⟩⟩, ⟨⟨row15377 h.agree (rest t A B), row15487 h.agree (rest t A B)⟩, ⟨row15569 h.agree (rest t A B), row15671 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15811 h.agree (rest t A B), row15893 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15901 h.agree (rest t A B), row15902 h.agree (rest t A B)⟩⟩, ⟨⟨row15969 h.agree (rest t A B), row15970 h.agree (rest t A B)⟩, ⟨row16052 h.agree (rest t A B), row16057 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16058 h.agree (rest t A B), row16161 h.agree (rest t A B)⟩, ⟨row16162 h.agree (rest t A B), row16255 h.agree (rest t A B)⟩⟩, ⟨⟨row16256 h.agree (rest t A B), row16259 h.agree (rest t A B)⟩, ⟨row16260 h.agree (rest t A B), row16345 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16346 h.agree (rest t A B), row16356 h.agree (rest t A B)⟩, ⟨row16453 h.agree (rest t A B), row16458 h.agree (rest t A B)⟩⟩, ⟨⟨row16478 h.agree (rest t A B), row16575 h.agree (rest t A B)⟩, ⟨row16576 h.agree (rest t A B), row16580 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16693 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16694 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16703 h.agree (rest t A B), row16704 h.agree (rest t A B)⟩⟩, ⟨⟨row16783 h.agree (rest t A B), row16823 h.agree (rest t A B)⟩, ⟨row16824 h.agree (rest t A B), row16905 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16906 h.agree (rest t A B), row17005 h.agree (rest t A B)⟩, ⟨row17006 h.agree (rest t A B), row17007 h.agree (rest t A B)⟩⟩, ⟨⟨row17095 h.agree (rest t A B), row17096 h.agree (rest t A B)⟩, ⟨row17186 h.agree (rest t A B), row17191 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row17197 h.agree (rest t A B), row17311 h.agree (rest t A B)⟩, ⟨row17322 h.agree (rest t A B), row17323 h.agree (rest t A B)⟩⟩, ⟨⟨row17396 h.agree (rest t A B), row17411 h.agree (rest t A B)⟩, ⟨row17419 h.agree (rest t A B), row17505 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row17506 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19767 h.agree (rest t A B)⟩, ⟨row19768 h.agree (rest t A B), row19783 h.agree (rest t A B)⟩⟩, ⟨⟨row19849 h.agree (rest t A B), row19850 h.agree (rest t A B)⟩, ⟨row19863 h.agree (rest t A B), row19941 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19942 h.agree (rest t A B), row19943 h.agree (rest t A B)⟩, ⟨row19945 h.agree (rest t A B), row20053 h.agree (rest t A B)⟩⟩, ⟨⟨row20054 h.agree (rest t A B), row20055 h.agree (rest t A B)⟩, ⟨row20157 h.agree (rest t A B), row20158 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20159 h.agree (rest t A B), row20251 h.agree (rest t A B)⟩, ⟨row20252 h.agree (rest t A B), row20253 h.agree (rest t A B)⟩⟩, ⟨⟨row20255 h.agree (rest t A B), row20257 h.agree (rest t A B)⟩, ⟨row20369 h.agree (rest t A B), row20385 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20393 h.agree (rest t A B), row20394 h.agree (rest t A B)⟩, ⟨row20479 h.agree (rest t A B), row20480 h.agree (rest t A B)⟩⟩, ⟨⟨row20481 h.agree (rest t A B), row20505 h.agree (rest t A B)⟩, ⟨row20515 h.agree (rest t A B), row20527 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20528 h.agree (rest t A B), row20615 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20616 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20627 h.agree (rest t A B)⟩⟩, ⟨⟨row20628 h.agree (rest t A B), row20709 h.agree (rest t A B)⟩, ⟨row20710 h.agree (rest t A B), row20773 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20774 h.agree (rest t A B), row20867 h.agree (rest t A B)⟩, ⟨row20870 h.agree (rest t A B), row20950 h.agree (rest t A B)⟩⟩, ⟨⟨row20952 h.agree (rest t A B), row20954 h.agree (rest t A B)⟩, ⟨row20958 h.agree (rest t A B), row20981 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21060 h.agree (rest t A B), row21061 h.agree (rest t A B)⟩, ⟨row21162 h.agree (rest t A B), row21163 h.agree (rest t A B)⟩⟩, ⟨⟨row21278 h.agree (rest t A B), row21281 h.agree (rest t A B)⟩, ⟨row21375 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21376 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row22129 h.agree (rest t A B), row22130 h.agree (rest t A B)⟩, ⟨row22215 h.agree (rest t A B), row22216 h.agree (rest t A B)⟩⟩, ⟨⟨row22339 h.agree (rest t A B), row22340 h.agree (rest t A B)⟩, ⟨row22407 h.agree (rest t A B), row22408 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22525 h.agree (rest t A B), row22526 h.agree (rest t A B)⟩, ⟨row22663 h.agree (rest t A B), row22664 h.agree (rest t A B)⟩⟩, ⟨⟨row22746 h.agree (rest t A B), row22759 h.agree (rest t A B)⟩, ⟨row22861 h.agree (rest t A B), row22868 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22983 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22984 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23745 h.agree (rest t A B), row23746 h.agree (rest t A B)⟩⟩, ⟨⟨row23829 h.agree (rest t A B), row23830 h.agree (rest t A B)⟩, ⟨row23893 h.agree (rest t A B), row23896 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23898 h.agree (rest t A B), row23900 h.agree (rest t A B)⟩, ⟨row23902 h.agree (rest t A B), row23904 h.agree (rest t A B)⟩⟩, ⟨⟨row23927 h.agree (rest t A B), row24001 h.agree (rest t A B)⟩, ⟨row24005 h.agree (rest t A B), row24008 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24101 h.agree (rest t A B), row24102 h.agree (rest t A B)⟩, ⟨row24195 h.agree (rest t A B), row24196 h.agree (rest t A B)⟩⟩, ⟨⟨row24276 h.agree (rest t A B), row24283 h.agree (rest t A B)⟩, ⟨row24287 h.agree (rest t A B), row24380 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24399 h.agree (rest t A B), row24411 h.agree (rest t A B)⟩, ⟨row24495 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24496 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row24497 h.agree (rest t A B), row24498 h.agree (rest t A B)⟩, ⟨row24601 h.agree (rest t A B), row24602 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24713 h.agree (rest t A B), row24716 h.agree (rest t A B)⟩, ⟨row24794 h.agree (rest t A B), row24795 h.agree (rest t A B)⟩⟩, ⟨⟨row24923 h.agree (rest t A B), row24924 h.agree (rest t A B)⟩, ⟨row25001 h.agree (rest t A B), row25038 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25101 h.agree (rest t A B), row25102 h.agree (rest t A B)⟩, ⟨row25185 h.agree (rest t A B), row25196 h.agree (rest t A B)⟩⟩, ⟨⟨row25291 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25292 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c25293 h, c25294 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c25296, c25297⟩, ⟨c25300, c25301⟩⟩, ⟨⟨c25309 h, c25313⟩, ⟨c25317, c25325 h⟩⟩⟩, ⟨⟨⟨c25326, c25340 h⟩, ⟨c25342, c25344⟩⟩, ⟨⟨c25346, c25348⟩, ⟨c25355 h, c25356 h⟩⟩⟩⟩, ⟨⟨⟨⟨c25357, c25358⟩, ⟨c25362, c25371 h⟩⟩, ⟨⟨c25372, c25373⟩, ⟨c25376, c25377⟩⟩⟩, ⟨⟨⟨c25381, c25383⟩, ⟨c25385, c25386 h⟩⟩, ⟨⟨c25387 h, c25388⟩, ⟨c25389, c25393⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25402 h, c25404⟩, ⟨c25408, c25413 h⟩⟩, ⟨⟨c25415 h, c25416⟩, ⟨c25417 h, c25419 h⟩⟩⟩, ⟨⟨⟨c25421 h, c25423 h⟩, ⟨c25425 h, c25427 h⟩⟩, ⟨⟨c25429 h, c25431 h⟩, ⟨c25433 h, c25435 h⟩⟩⟩⟩, ⟨⟨⟨⟨c25437, c25468⟩, ⟨c25476, c25481 h⟩⟩, ⟨⟨c25531, c25532⟩, ⟨c25534, c25536⟩⟩⟩, ⟨⟨⟨c25539 h, c25540 h⟩, ⟨c25541 h, c25542⟩⟩, ⟨⟨c25543, c25545⟩, ⟨c25547, c25550 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c25551 h, c25552 h⟩, ⟨c25553, c25586⟩⟩, ⟨⟨c25594, c25597 h⟩, ⟨c25647, c25648⟩⟩⟩, ⟨⟨⟨c25650, c25652⟩, ⟨c25655 h, c25656 h⟩⟩, ⟨⟨c25657 h, c25658⟩, ⟨c25659, c25661⟩⟩⟩⟩, ⟨⟨⟨⟨c25663, c25666 h⟩, ⟨c25667 h, c25668 h⟩⟩, ⟨⟨c25669, c25670⟩, ⟨c25672, c25674⟩⟩⟩, ⟨⟨⟨c25677 h, c25678 h⟩, ⟨c25680, c25681⟩⟩, ⟨⟨c25683, c25688 h⟩, ⟨c25689 h, c25691⟩⟩⟩⟩⟩, ⟨⟨⟨c25694, c25699 h⟩, ⟨c25700 h, c25701 h⟩⟩, ⟨⟨c25702, c25703⟩, ⟨c25705, c25712 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104168
