import Section6Pilot.Attach102188
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch06
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble102188
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask102188 Attach102188 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 693 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩
  | 694 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 2
  | 695 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 5
  | 696 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,5⟩
  | 697 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 3
  | 698 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 6
  | 699 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩
  | 700 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 2
  | 701 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 5
  | 702 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩
  | 703 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 3
  | 704 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 6
  | 705 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,5⟩
  | 706 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 2
  | 707 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 6
  | 708 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩
  | 709 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 3
  | 710 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 5
  | 711 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩
  | 712 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2
  | 713 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6
  | 714 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩
  | 715 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 3
  | 716 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 5
  | 717 => endFull t A B {0,1,4} {2,5,6} 3 2
  | 724 => ordFull t A {0,1,4} {2,5,6} 3 5
  | 725 => ordFull t A {0,1,4} {2,5,6} 3 6
  | 735 => ordFull t A {2,5,6} {0,1,4} 3 1
  | 736 => ordFull t B {2,5,6} {0,1,4} 3 1
  | 755 => ordFull t A {3,5,6} {0,1,4} 2 0
  | 756 => ordFull t B {3,5,6} {0,1,4} 2 0
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach102188.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach102188.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach102188.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach102188.val Selector.valuation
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

private theorem aux693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 693 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩ := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 693 (by decide)]
  rfl

private theorem aux694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 694 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 2 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 694 (by decide)]
  rfl

private theorem aux695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 695 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 5 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 695 (by decide)]
  rfl

private theorem aux696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 696 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,5⟩ := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 696 (by decide)]
  rfl

private theorem aux697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 697 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 3 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 697 (by decide)]
  rfl

private theorem aux698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 698 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 6 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 698 (by decide)]
  rfl

private theorem aux699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 699 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩ := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 700 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 2 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 700 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 5 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩ := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 3 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

private theorem aux704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 704 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 6 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 704 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,5⟩ := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 706 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 706 (by decide)]
  rfl

private theorem aux707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 707 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 707 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩ := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 3 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 5 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩ := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 712 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 712 (by decide)]
  rfl

private theorem aux713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 713 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 713 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩ := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 3 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 5 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ endFull t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 724 ↔ ordFull t A {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 724 (by decide)]
  rfl

private theorem aux725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 725 ↔ ordFull t A {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 725 (by decide)]
  rfl

private theorem aux735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 735 ↔ ordFull t A {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 735 (by decide)]
  rfl

private theorem aux736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 736 ↔ ordFull t B {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 736 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ ordFull t A {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ ordFull t B {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach102188.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem c26836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 693 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux693.mpr h3)

private theorem c26838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.paint ⟨2,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat false 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.paint ⟨2,5,3,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 74 → False := by
  intro p deny
  exact deny ((litPat false 73 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 694 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,5,3,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux694.mp p).1)

private theorem c26849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨2,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux695.mp p).1)

private theorem c26851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 694 → ¬ v t A B 695 → ¬ v t A B 99 → False := by
  intro p n0 n1 nb
  rcases (aux693.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux694.mpr hp)
  · exact n1 (aux695.mpr hq)

private theorem c26852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 696 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face ⟨3,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux696.mpr h3)

private theorem c26853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨3,6,2,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 70 → False := by
  intro p deny
  exact deny ((litPat false 69 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨3,6,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨3,6,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 697 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux697.mp p).1)

private theorem c26864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 698 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux698.mp p).1)

private theorem c26866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 697 → ¬ v t A B 698 → ¬ v t A B 103 → False := by
  intro p n0 n1 nb
  rcases (aux696.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux697.mpr hp)
  · exact n1 (aux698.mpr hq)

private theorem c26867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 100 → ¬ v t A B 106 → ¬ v t A B 101 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 100 → ¬ v t A B 106 → ¬ v t A B 99 → ¬ v t A B 699 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux699.mpr h3)

private theorem c26869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.paint ⟨2,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat true 74 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 172 → False := by
  intro p deny
  exact deny ((litPat true 73 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,5,3,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux700.mp p).1)

private theorem c26880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨2,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux701.mp p).1)

private theorem c26882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 700 → ¬ v t A B 701 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux699.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux700.mpr hp)
  · exact n1 (aux701.mpr hq)

private theorem c26883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 100 → ¬ v t A B 101 → ¬ v t A B 103 → ¬ v t A B 702 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face ⟨3,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux702.mpr h3)

private theorem c26886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat true 69 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨3,6,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 162 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨3,6,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux703.mp p).1)

private theorem c26895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux704.mp p).1)

private theorem c26897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 703 → ¬ v t A B 704 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux702.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux703.mpr hp)
  · exact n1 (aux704.mpr hq)

private theorem c26898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 705 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux705.mpr h3)

private theorem c26900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.paint ⟨2,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat false 75 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux706.mp p).1)

private theorem c26910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 706 → ¬ v t A B 99 → ¬ v t A B 100 → ¬ v t A B 101 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 19 36) (fun q => TradeIndex.armTest ⟨2,6,3,5⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [99, 100, 101] (by decide +kernel) (aux706.mp p).2

private theorem c26911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux707.mp p).1)

private theorem c26912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 707 → ¬ v t A B 99 → ¬ v t A B 103 → ¬ v t A B 107 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 19 96) (fun q => TradeIndex.armTest ⟨2,6,3,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [99, 103, 107] (by decide +kernel) (aux707.mp p).2

private theorem c26913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 706 → ¬ v t A B 707 → ¬ v t A B 99 → False := by
  intro p n0 n1 nb
  rcases (aux705.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux706.mpr hp)
  · exact n1 (aux707.mpr hq)

private theorem c26914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 708 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux708.mpr h3)

private theorem c26915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 3, 0, 3, 4] (TradeIndex.paint ⟨3,5,2,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,2,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨3,5,2,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux709.mp p).1)

private theorem c26926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.armFace ⟨3,5,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux710.mp p).1)

private theorem c26928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 709 → ¬ v t A B 710 → ¬ v t A B 103 → False := by
  intro p n0 n1 nb
  rcases (aux708.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux709.mpr hp)
  · exact n1 (aux710.mpr hq)

private theorem c26929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 102 → ¬ v t A B 104 → ¬ v t A B 105 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 102 → ¬ v t A B 104 → ¬ v t A B 99 → ¬ v t A B 711 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux711.mpr h3)

private theorem c26931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.paint ⟨2,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 177 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.paint ⟨2,6,3,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 174 → False := by
  intro p deny
  exact deny ((litPat true 75 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux712.mp p).1)

private theorem c26941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 712 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 19 36) (fun q => TradeIndex.armTest ⟨2,6,3,5⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 2, 3] (by decide +kernel) (aux712.mp p).2

private theorem c26942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux713.mp p).1)

private theorem c26943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 713 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 19 96) (fun q => TradeIndex.armTest ⟨2,6,3,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux713.mp p).2

private theorem c26944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 712 → ¬ v t A B 713 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux711.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux712.mpr hp)
  · exact n1 (aux713.mpr hq)

private theorem c26945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 102 → ¬ v t A B 105 → ¬ v t A B 103 → ¬ v t A B 714 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux714.mpr h3)

private theorem c26946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 166 → False := by
  intro p deny
  exact deny ((litPat true 67 [0, 1, 2, 3, 0, 3, 4] (TradeIndex.paint ⟨3,5,2,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,2,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨3,5,2,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux715.mp p).1)

private theorem c26956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 715 → ¬ v t A B 2 → ¬ v t A B 5 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 19 72) (fun q => TradeIndex.armTest ⟨3,5,2,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [2, 5, 8] (by decide +kernel) (aux715.mp p).2

private theorem c26957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.armFace ⟨3,5,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux716.mp p).1)

private theorem c26958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 716 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 19 96) (fun q => TradeIndex.armTest ⟨3,5,2,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux716.mp p).2

private theorem c26959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 715 → ¬ v t A B 716 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux714.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux715.mpr hp)
  · exact n1 (aux716.mpr hq)

private theorem c26968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 33 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((litPat false 32 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 131 → ¬ v t A B 175 → False := by
  intro p deny
  exact deny ((litPat true 76 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((litPat true 32 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 48 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,4⟩) h (by decide) (by decide) ((litPat false 47 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 146 → ¬ v t A B 161 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,4⟩) h.flip (by decide) (by decide) ((litPat true 47 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,4} {2,5,6} 3 2 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 3] rfl (by decide +kernel))

private theorem c26977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 99 → ¬ v t A B 105 → ¬ v t A B 101 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,4} {2,5,6} 3 2 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 3] rfl (by decide +kernel))

private theorem c26978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 5 → ¬ v t A B 8 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 7 5 {0,1,4} {3,5,6} 2 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 3] rfl (by decide +kernel))

private theorem c26979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 103 → ¬ v t A B 106 → ¬ v t A B 104 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 7 5 {0,1,4} {3,5,6} 2 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 3] rfl (by decide +kernel))

private theorem c26980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux717.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux724.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux725.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 1 → ¬ v t A B 717 → ¬ v t A B 724 → ¬ v t A B 725 → ¬ v t A B 9 → False := by
  intro p na717 na724 na725 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102188 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102188 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na717 (aux717.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102188 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na724 (aux724.mpr hand)
    · exact na725 (aux725.mpr hand)

private theorem c27074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 63 → False := by
  intro p deny
  have mem := (aux735.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 62 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux735.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux735.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux735.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 1 → ¬ v t A B 735 → ¬ v t A B 73 → False := by
  intro p na735 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 72 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na735 (aux735.mpr hand)

private theorem c27083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 1 → ¬ v t A B 735 → ¬ v t A B 63 → False := by
  intro p na735 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 62 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na735 (aux735.mpr hand)

private theorem c27084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 1 → ¬ v t A B 735 → ¬ v t A B 11 → False := by
  intro p na735 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 10 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na735 (aux735.mpr hand)

private theorem c27085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := (aux736.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 62 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 107 → False := by
  intro p deny
  have mem := ((aux736.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 105 → False := by
  intro p deny
  have mem := ((aux736.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := ((aux736.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 99 → ¬ v t A B 736 → ¬ v t A B 171 → False := by
  intro p na736 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 72 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na736 (aux736.mpr hand)

private theorem c27094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 99 → ¬ v t A B 736 → ¬ v t A B 161 → False := by
  intro p na736 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 62 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na736 (aux736.mpr hand)

private theorem c27095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 99 → ¬ v t A B 736 → ¬ v t A B 109 → False := by
  intro p na736 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 10 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na736 (aux736.mpr hand)

private theorem c27190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := (aux755.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 76 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {3,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 5 → ¬ v t A B 755 → ¬ v t A B 77 → False := by
  intro p na755 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 76 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na755 (aux755.mpr hand)

private theorem c27199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 5 → ¬ v t A B 755 → ¬ v t A B 67 → False := by
  intro p na755 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 66 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na755 (aux755.mpr hand)

private theorem c27200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 5 → ¬ v t A B 755 → ¬ v t A B 16 → False := by
  intro p na755 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na755 (aux755.mpr hand)

private theorem c27201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := (aux756.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 76 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 107 → False := by
  intro p deny
  have mem := ((aux756.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux756.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux756.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {3,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 103 → ¬ v t A B 756 → ¬ v t A B 175 → False := by
  intro p na756 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 76 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na756 (aux756.mpr hand)

private theorem c27210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 103 → ¬ v t A B 756 → ¬ v t A B 165 → False := by
  intro p na756 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 66 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na756 (aux756.mpr hand)

private theorem c27211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102188) : v t A B 103 → ¬ v t A B 756 → ¬ v t A B 114 → False := by
  intro p na756 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102188 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102188 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na756 (aux756.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 102188 i j = true) : False := by
  have agree : Realizes G t 102188 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 102188 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R102188.unsat (v t A B) (show R102188.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 15 (by decide), no 20 (by decide)⟩⟩, ⟨⟨no 62 (by decide), no 63 (by decide)⟩, ⟨no 65 (by decide), no 66 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 67 (by decide), no 69 (by decide)⟩, ⟨no 72 (by decide), no 73 (by decide)⟩⟩, ⟨⟨no 74 (by decide), no 75 (by decide)⟩, ⟨no 76 (by decide), no 78 (by decide)⟩⟩⟩, ⟨⟨⟨row482 h.agree (rest t A B), row483 h.agree (rest t A B)⟩, ⟨row492 h.agree (rest t A B), row493 h.agree (rest t A B)⟩⟩, ⟨⟨row580 h.agree (rest t A B), row581 h.agree (rest t A B)⟩, ⟨row586 h.agree (rest t A B), row587 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row668 h.agree (rest t A B), row669 h.agree (rest t A B)⟩, ⟨row672 h.agree (rest t A B), row673 h.agree (rest t A B)⟩⟩, ⟨⟨row675 h.agree (rest t A B), row677 h.agree (rest t A B)⟩, ⟨row681 h.agree (rest t A B), row788 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row789 h.agree (rest t A B), row790 h.agree (rest t A B)⟩, ⟨row791 h.agree (rest t A B), row856 h.agree (rest t A B)⟩⟩, ⟨⟨row857 h.agree (rest t A B), row860 h.agree (rest t A B)⟩, ⟨row861 h.agree (rest t A B), row862 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row863 h.agree (rest t A B), row867 h.agree (rest t A B)⟩, ⟨row984 h.agree (rest t A B), row985 h.agree (rest t A B)⟩⟩, ⟨⟨row986 h.agree (rest t A B), row987 h.agree (rest t A B)⟩, ⟨row1146 h.agree (rest t A B), row1147 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1149 h.agree (rest t A B), row1151 h.agree (rest t A B)⟩, ⟨row1157 h.agree (rest t A B), row1160 h.agree (rest t A B)⟩⟩, ⟨⟨row1161 h.agree (rest t A B), row1171 h.agree (rest t A B)⟩, ⟨row1260 h.agree (rest t A B), row1261 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1266 h.agree (rest t A B), row1267 h.agree (rest t A B)⟩, ⟨row1348 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1349 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1351 h.agree (rest t A B), row1352 h.agree (rest t A B)⟩, ⟨row1353 h.agree (rest t A B), row1354 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1355 h.agree (rest t A B), row1454 h.agree (rest t A B)⟩, ⟨row1455 h.agree (rest t A B), row1561 h.agree (rest t A B)⟩⟩, ⟨⟨row1566 h.agree (rest t A B), row1567 h.agree (rest t A B)⟩, ⟨row1568 h.agree (rest t A B), row1569 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1694 h.agree (rest t A B), row1695 h.agree (rest t A B)⟩, ⟨row1782 h.agree (rest t A B), row1783 h.agree (rest t A B)⟩⟩, ⟨⟨row1907 h.agree (rest t A B), row1922 h.agree (rest t A B)⟩, ⟨row1923 h.agree (rest t A B), row2040 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2041 h.agree (rest t A B), row2134 h.agree (rest t A B)⟩, ⟨row2135 h.agree (rest t A B), row2196 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2197 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2198 h.agree (rest t A B)⟩, ⟨row2199 h.agree (rest t A B), row2296 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2297 h.agree (rest t A B), row2358 h.agree (rest t A B)⟩, ⟨row2359 h.agree (rest t A B), row2360 h.agree (rest t A B)⟩⟩, ⟨⟨row2362 h.agree (rest t A B), row2368 h.agree (rest t A B)⟩, ⟨row2370 h.agree (rest t A B), row2372 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2378 h.agree (rest t A B), row2514 h.agree (rest t A B)⟩, ⟨row2515 h.agree (rest t A B), row2630 h.agree (rest t A B)⟩⟩, ⟨⟨row2631 h.agree (rest t A B), row2750 h.agree (rest t A B)⟩, ⟨row2751 h.agree (rest t A B), row2838 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2839 h.agree (rest t A B), row2940 h.agree (rest t A B)⟩, ⟨row2941 h.agree (rest t A B), row3044 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3045 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3046 h.agree (rest t A B)⟩, ⟨row3047 h.agree (rest t A B), row3132 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3144 h.agree (rest t A B), row3145 h.agree (rest t A B)⟩, ⟨row3186 h.agree (rest t A B), row3272 h.agree (rest t A B)⟩⟩, ⟨⟨row3273 h.agree (rest t A B), row3356 h.agree (rest t A B)⟩, ⟨row3357 h.agree (rest t A B), row3384 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3433 h.agree (rest t A B), row3438 h.agree (rest t A B)⟩, ⟨row3442 h.agree (rest t A B), row3564 h.agree (rest t A B)⟩⟩, ⟨⟨row3565 h.agree (rest t A B), row3703 h.agree (rest t A B)⟩, ⟨row3714 h.agree (rest t A B), row3716 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3724 h.agree (rest t A B), row3844 h.agree (rest t A B)⟩, ⟨row3845 h.agree (rest t A B), row3928 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3929 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3931 h.agree (rest t A B)⟩, ⟨row4013 h.agree (rest t A B), row4097 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4181 h.agree (rest t A B), row4317 h.agree (rest t A B)⟩, ⟨row4323 h.agree (rest t A B), row4327 h.agree (rest t A B)⟩⟩, ⟨⟨row4451 h.agree (rest t A B), row4479 h.agree (rest t A B)⟩, ⟨row4527 h.agree (rest t A B), row4529 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4549 h.agree (rest t A B), row4675 h.agree (rest t A B)⟩, ⟨row4687 h.agree (rest t A B), row4813 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4814 h.agree (rest t A B), row4816 h.agree (rest t A B)⟩, ⟨row4817 h.agree (rest t A B), row4828 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4829 h.agree (rest t A B), row4900 h.agree (rest t A B)⟩, ⟨row4901 h.agree (rest t A B), row4902 h.agree (rest t A B)⟩⟩, ⟨⟨row4903 h.agree (rest t A B), row4988 h.agree (rest t A B)⟩, ⟨row4989 h.agree (rest t A B), row4990 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4991 h.agree (rest t A B), row5018 h.agree (rest t A B)⟩, ⟨row5019 h.agree (rest t A B), row5126 h.agree (rest t A B)⟩⟩, ⟨⟨row5127 h.agree (rest t A B), row5128 h.agree (rest t A B)⟩, ⟨row5129 h.agree (rest t A B), row5210 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5211 h.agree (rest t A B), row5220 h.agree (rest t A B)⟩, ⟨row5221 h.agree (rest t A B), row5314 h.agree (rest t A B)⟩⟩, ⟨⟨row5315 h.agree (rest t A B), row5319 h.agree (rest t A B)⟩, ⟨row5321 h.agree (rest t A B), row5324 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5325 h.agree (rest t A B), row5327 h.agree (rest t A B)⟩, ⟨row5426 h.agree (rest t A B), row5427 h.agree (rest t A B)⟩⟩, ⟨⟨row5430 h.agree (rest t A B), row5431 h.agree (rest t A B)⟩, ⟨row5433 h.agree (rest t A B), row5436 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5437 h.agree (rest t A B), row5439 h.agree (rest t A B)⟩, ⟨row5575 h.agree (rest t A B), row5577 h.agree (rest t A B)⟩⟩, ⟨⟨row5579 h.agree (rest t A B), row5585 h.agree (rest t A B)⟩, ⟨row5589 h.agree (rest t A B), row5596 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5597 h.agree (rest t A B), row5598 h.agree (rest t A B)⟩, ⟨row5684 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5685 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row5686 h.agree (rest t A B), row5687 h.agree (rest t A B)⟩, ⟨row5688 h.agree (rest t A B), row5700 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5701 h.agree (rest t A B), row5776 h.agree (rest t A B)⟩, ⟨row5777 h.agree (rest t A B), row5806 h.agree (rest t A B)⟩⟩, ⟨⟨row5807 h.agree (rest t A B), row5912 h.agree (rest t A B)⟩, ⟨row5913 h.agree (rest t A B), row5914 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5915 h.agree (rest t A B), row5998 h.agree (rest t A B)⟩, ⟨row5999 h.agree (rest t A B), row6000 h.agree (rest t A B)⟩⟩, ⟨⟨row6001 h.agree (rest t A B), row6082 h.agree (rest t A B)⟩, ⟨row6083 h.agree (rest t A B), row6092 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6093 h.agree (rest t A B), row6137 h.agree (rest t A B)⟩, ⟨row6186 h.agree (rest t A B), row6187 h.agree (rest t A B)⟩⟩, ⟨⟨row6191 h.agree (rest t A B), row6193 h.agree (rest t A B)⟩, ⟨row6194 h.agree (rest t A B), row6273 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6334 h.agree (rest t A B), row6335 h.agree (rest t A B)⟩, ⟨row6338 h.agree (rest t A B), row6339 h.agree (rest t A B)⟩⟩, ⟨⟨row6340 h.agree (rest t A B), row6341 h.agree (rest t A B)⟩, ⟨row6345 h.agree (rest t A B), row6446 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6448 h.agree (rest t A B), row6449 h.agree (rest t A B)⟩, ⟨row6457 h.agree (rest t A B), row6460 h.agree (rest t A B)⟩⟩, ⟨⟨row6461 h.agree (rest t A B), row6464 h.agree (rest t A B)⟩, ⟨row6471 h.agree (rest t A B), row6556 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row6557 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8290 h.agree (rest t A B)⟩, ⟨row8362 h.agree (rest t A B), row8462 h.agree (rest t A B)⟩⟩, ⟨⟨row8558 h.agree (rest t A B), row8668 h.agree (rest t A B)⟩, ⟨row8760 h.agree (rest t A B), row8882 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row9010 h.agree (rest t A B), row9118 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9121 h.agree (rest t A B), row9191 h.agree (rest t A B)⟩⟩, ⟨⟨row9293 h.agree (rest t A B), row9389 h.agree (rest t A B)⟩, ⟨row9495 h.agree (rest t A B), row9573 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9711 h.agree (rest t A B), row9837 h.agree (rest t A B)⟩, ⟨row9949 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10822 h.agree (rest t A B)⟩⟩, ⟨⟨row10823 h.agree (rest t A B), row10908 h.agree (rest t A B)⟩, ⟨row10909 h.agree (rest t A B), row10920 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10921 h.agree (rest t A B), row11046 h.agree (rest t A B)⟩, ⟨row11047 h.agree (rest t A B), row11048 h.agree (rest t A B)⟩⟩, ⟨⟨row11049 h.agree (rest t A B), row11132 h.agree (rest t A B)⟩, ⟨row11133 h.agree (rest t A B), row11209 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11214 h.agree (rest t A B), row11215 h.agree (rest t A B)⟩, ⟨row11216 h.agree (rest t A B), row11234 h.agree (rest t A B)⟩⟩, ⟨⟨row11340 h.agree (rest t A B), row11341 h.agree (rest t A B)⟩, ⟨row11362 h.agree (rest t A B), row11476 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11477 h.agree (rest t A B), row11490 h.agree (rest t A B)⟩, ⟨row11491 h.agree (rest t A B), row11492 h.agree (rest t A B)⟩⟩, ⟨⟨row11494 h.agree (rest t A B), row11496 h.agree (rest t A B)⟩, ⟨row11516 h.agree (rest t A B), row11620 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11621 h.agree (rest t A B), row11622 h.agree (rest t A B)⟩, ⟨row11704 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11705 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11707 h.agree (rest t A B), row11789 h.agree (rest t A B)⟩, ⟨row11873 h.agree (rest t A B), row11957 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12099 h.agree (rest t A B), row12227 h.agree (rest t A B)⟩, ⟨row12319 h.agree (rest t A B), row12463 h.agree (rest t A B)⟩⟩, ⟨⟨row12589 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12590 h.agree (rest t A B)⟩, ⟨row12591 h.agree (rest t A B), row12592 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12593 h.agree (rest t A B), row12602 h.agree (rest t A B)⟩, ⟨row12603 h.agree (rest t A B), row12676 h.agree (rest t A B)⟩⟩, ⟨⟨row12677 h.agree (rest t A B), row12680 h.agree (rest t A B)⟩, ⟨row12681 h.agree (rest t A B), row12764 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12765 h.agree (rest t A B), row12766 h.agree (rest t A B)⟩, ⟨row12767 h.agree (rest t A B), row12792 h.agree (rest t A B)⟩⟩, ⟨⟨row12793 h.agree (rest t A B), row12902 h.agree (rest t A B)⟩, ⟨row12903 h.agree (rest t A B), row12904 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12905 h.agree (rest t A B), row12986 h.agree (rest t A B)⟩, ⟨row12987 h.agree (rest t A B), row12996 h.agree (rest t A B)⟩⟩, ⟨⟨row12997 h.agree (rest t A B), row13040 h.agree (rest t A B)⟩, ⟨row13041 h.agree (rest t A B), row13090 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13091 h.agree (rest t A B), row13094 h.agree (rest t A B)⟩, ⟨row13095 h.agree (rest t A B), row13096 h.agree (rest t A B)⟩⟩, ⟨⟨row13097 h.agree (rest t A B), row13098 h.agree (rest t A B)⟩, ⟨row13099 h.agree (rest t A B), row13103 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13202 h.agree (rest t A B), row13203 h.agree (rest t A B)⟩, ⟨row13204 h.agree (rest t A B), row13206 h.agree (rest t A B)⟩⟩, ⟨⟨row13208 h.agree (rest t A B), row13210 h.agree (rest t A B)⟩, ⟨row13211 h.agree (rest t A B), row13214 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13226 h.agree (rest t A B), row13227 h.agree (rest t A B)⟩, ⟨row13350 h.agree (rest t A B), row13351 h.agree (rest t A B)⟩⟩, ⟨⟨row13352 h.agree (rest t A B), row13353 h.agree (rest t A B)⟩, ⟨row13354 h.agree (rest t A B), row13355 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13360 h.agree (rest t A B), row13366 h.agree (rest t A B)⟩, ⟨row13367 h.agree (rest t A B), row13368 h.agree (rest t A B)⟩⟩, ⟨⟨row13370 h.agree (rest t A B), row13371 h.agree (rest t A B)⟩, ⟨row13460 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13461 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row13462 h.agree (rest t A B), row13463 h.agree (rest t A B)⟩, ⟨row13464 h.agree (rest t A B), row13465 h.agree (rest t A B)⟩⟩, ⟨⟨row13474 h.agree (rest t A B), row13475 h.agree (rest t A B)⟩, ⟨row13552 h.agree (rest t A B), row13553 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13554 h.agree (rest t A B), row13555 h.agree (rest t A B)⟩, ⟨row13580 h.agree (rest t A B), row13581 h.agree (rest t A B)⟩⟩, ⟨⟨row13688 h.agree (rest t A B), row13689 h.agree (rest t A B)⟩, ⟨row13690 h.agree (rest t A B), row13691 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row13774 h.agree (rest t A B), row13775 h.agree (rest t A B)⟩, ⟨row13776 h.agree (rest t A B), row13777 h.agree (rest t A B)⟩⟩, ⟨⟨row13858 h.agree (rest t A B), row13859 h.agree (rest t A B)⟩, ⟨row13868 h.agree (rest t A B), row13869 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13962 h.agree (rest t A B), row13963 h.agree (rest t A B)⟩, ⟨row13966 h.agree (rest t A B), row13967 h.agree (rest t A B)⟩⟩, ⟨⟨row13969 h.agree (rest t A B), row13970 h.agree (rest t A B)⟩, ⟨row13971 h.agree (rest t A B), row13983 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14110 h.agree (rest t A B), row14111 h.agree (rest t A B)⟩, ⟨row14114 h.agree (rest t A B), row14115 h.agree (rest t A B)⟩⟩, ⟨⟨row14116 h.agree (rest t A B), row14117 h.agree (rest t A B)⟩, ⟨row14119 h.agree (rest t A B), row14122 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14222 h.agree (rest t A B), row14223 h.agree (rest t A B)⟩, ⟨row14224 h.agree (rest t A B), row14225 h.agree (rest t A B)⟩⟩, ⟨⟨row14226 h.agree (rest t A B), row14237 h.agree (rest t A B)⟩, ⟨row14243 h.agree (rest t A B), row14332 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14333 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16066 h.agree (rest t A B)⟩, ⟨row16136 h.agree (rest t A B), row16138 h.agree (rest t A B)⟩⟩, ⟨⟨row16238 h.agree (rest t A B), row16334 h.agree (rest t A B)⟩, ⟨row16440 h.agree (rest t A B), row16526 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16530 h.agree (rest t A B), row16658 h.agree (rest t A B)⟩, ⟨row16786 h.agree (rest t A B), row16894 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17730 h.agree (rest t A B), row17816 h.agree (rest t A B)⟩, ⟨row17902 h.agree (rest t A B), row18028 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18110 h.agree (rest t A B), row18222 h.agree (rest t A B)⟩, ⟨row18352 h.agree (rest t A B), row18500 h.agree (rest t A B)⟩⟩, ⟨⟨row18596 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19400 h.agree (rest t A B)⟩, ⟨row19401 h.agree (rest t A B), row19480 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19481 h.agree (rest t A B), row19532 h.agree (rest t A B)⟩, ⟨row19533 h.agree (rest t A B), row19662 h.agree (rest t A B)⟩⟩, ⟨⟨row19663 h.agree (rest t A B), row19664 h.agree (rest t A B)⟩, ⟨row19758 h.agree (rest t A B), row19759 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row19890 h.agree (rest t A B), row19891 h.agree (rest t A B)⟩, ⟨row19985 h.agree (rest t A B), row19992 h.agree (rest t A B)⟩⟩, ⟨⟨row20010 h.agree (rest t A B), row20111 h.agree (rest t A B)⟩, ⟨row20126 h.agree (rest t A B), row20128 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20230 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20231 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20232 h.agree (rest t A B), row20233 h.agree (rest t A B)⟩⟩, ⟨⟨row20235 h.agree (rest t A B), row20239 h.agree (rest t A B)⟩, ⟨row20240 h.agree (rest t A B), row20241 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20304 h.agree (rest t A B), row20305 h.agree (rest t A B)⟩, ⟨row20321 h.agree (rest t A B), row20322 h.agree (rest t A B)⟩⟩, ⟨⟨row20323 h.agree (rest t A B), row20380 h.agree (rest t A B)⟩, ⟨row20381 h.agree (rest t A B), row20470 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20472 h.agree (rest t A B), row20473 h.agree (rest t A B)⟩, ⟨row20594 h.agree (rest t A B), row20595 h.agree (rest t A B)⟩⟩, ⟨⟨row20686 h.agree (rest t A B), row20687 h.agree (rest t A B)⟩, ⟨row20808 h.agree (rest t A B), row20809 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20814 h.agree (rest t A B), row20816 h.agree (rest t A B)⟩, ⟨row20817 h.agree (rest t A B), row20818 h.agree (rest t A B)⟩⟩, ⟨⟨row20819 h.agree (rest t A B), row20916 h.agree (rest t A B)⟩, ⟨row20917 h.agree (rest t A B), row20928 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20931 h.agree (rest t A B), row20932 h.agree (rest t A B)⟩, ⟨row20934 h.agree (rest t A B), row20935 h.agree (rest t A B)⟩⟩, ⟨⟨row20938 h.agree (rest t A B), row21048 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row21049 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21050 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21052 h.agree (rest t A B), row21053 h.agree (rest t A B)⟩, ⟨row21056 h.agree (rest t A B), row21057 h.agree (rest t A B)⟩⟩, ⟨⟨row21122 h.agree (rest t A B), row21123 h.agree (rest t A B)⟩, ⟨row21138 h.agree (rest t A B), row21139 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21140 h.agree (rest t A B), row21141 h.agree (rest t A B)⟩, ⟨row21198 h.agree (rest t A B), row21199 h.agree (rest t A B)⟩⟩, ⟨⟨row21288 h.agree (rest t A B), row21289 h.agree (rest t A B)⟩, ⟨row21412 h.agree (rest t A B), row21413 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row21502 h.agree (rest t A B), row21503 h.agree (rest t A B)⟩, ⟨row21504 h.agree (rest t A B), row21505 h.agree (rest t A B)⟩⟩, ⟨⟨row21626 h.agree (rest t A B), row21627 h.agree (rest t A B)⟩, ⟨row21632 h.agree (rest t A B), row21635 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21636 h.agree (rest t A B), row21637 h.agree (rest t A B)⟩, ⟨row21732 h.agree (rest t A B), row21733 h.agree (rest t A B)⟩⟩, ⟨⟨row21735 h.agree (rest t A B), row21746 h.agree (rest t A B)⟩, ⟨row21748 h.agree (rest t A B), row21751 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21754 h.agree (rest t A B), row21866 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row21867 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21872 h.agree (rest t A B)⟩⟩, ⟨⟨row21884 h.agree (rest t A B), row21885 h.agree (rest t A B)⟩, ⟨row21964 h.agree (rest t A B), row21965 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22016 h.agree (rest t A B), row22017 h.agree (rest t A B)⟩, ⟨row22146 h.agree (rest t A B), row22147 h.agree (rest t A B)⟩⟩, ⟨⟨row22242 h.agree (rest t A B), row22243 h.agree (rest t A B)⟩, ⟨row22372 h.agree (rest t A B), row22375 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22478 h.agree (rest t A B), row22491 h.agree (rest t A B)⟩, ⟨row22595 h.agree (rest t A B), row22614 h.agree (rest t A B)⟩⟩, ⟨⟨row22714 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22715 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22718 h.agree (rest t A B), row22719 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22734 h.agree (rest t A B), row22737 h.agree (rest t A B)⟩, ⟨row22740 h.agree (rest t A B), row22818 h.agree (rest t A B)⟩⟩, ⟨⟨row22819 h.agree (rest t A B), row22823 h.agree (rest t A B)⟩, ⟨row22826 h.agree (rest t A B), row22830 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22831 h.agree (rest t A B), row22926 h.agree (rest t A B)⟩, ⟨row22928 h.agree (rest t A B), row22929 h.agree (rest t A B)⟩⟩, ⟨⟨row23016 h.agree (rest t A B), row23017 h.agree (rest t A B)⟩, ⟨row23018 h.agree (rest t A B), row23019 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23146 h.agree (rest t A B), row23147 h.agree (rest t A B)⟩, ⟨row23148 h.agree (rest t A B), row23149 h.agree (rest t A B)⟩⟩, ⟨⟨row23236 h.agree (rest t A B), row23237 h.agree (rest t A B)⟩, ⟨row23238 h.agree (rest t A B), row23239 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row23366 h.agree (rest t A B), row23367 h.agree (rest t A B)⟩, ⟨row23446 h.agree (rest t A B), row23447 h.agree (rest t A B)⟩⟩, ⟨⟨row23452 h.agree (rest t A B), row23455 h.agree (rest t A B)⟩, ⟨row23456 h.agree (rest t A B), row23554 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row23555 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c26836 h⟩, ⟨c26837 h, c26838⟩⟩, ⟨⟨c26839, c26842⟩, ⟨c26843, c26847⟩⟩⟩⟩, ⟨⟨⟨⟨c26849, c26851⟩, ⟨c26852 h, c26853⟩⟩, ⟨⟨c26855, c26859⟩, ⟨c26862, c26864⟩⟩⟩, ⟨⟨⟨c26866, c26867 h⟩, ⟨c26868 h, c26869⟩⟩, ⟨⟨c26870, c26874⟩, ⟨c26878, c26880⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26882, c26883 h⟩, ⟨c26886, c26890⟩⟩, ⟨⟨c26893, c26895⟩, ⟨c26897, c26898 h⟩⟩⟩, ⟨⟨⟨c26899 h, c26900⟩, ⟨c26901, c26905⟩⟩, ⟨⟨c26909, c26910 h⟩, ⟨c26911, c26912 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26913, c26914 h⟩, ⟨c26915, c26917⟩⟩, ⟨⟨c26921, c26924⟩, ⟨c26926, c26928⟩⟩⟩, ⟨⟨⟨c26929 h, c26930 h⟩, ⟨c26931, c26932⟩⟩, ⟨⟨c26935, c26936⟩, ⟨c26940, c26941 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26942, c26943 h⟩, ⟨c26944, c26945 h⟩⟩, ⟨⟨c26946, c26948⟩, ⟨c26952, c26955⟩⟩⟩, ⟨⟨⟨c26956 h, c26957⟩, ⟨c26958 h, c26959⟩⟩, ⟨⟨c26968 h, c26970 h⟩, ⟨c26972 h, c26974 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26976 h, c26977 h⟩, ⟨c26978 h, c26979 h⟩⟩, ⟨⟨c26980, c27009⟩, ⟨c27017, c27024 h⟩⟩⟩, ⟨⟨⟨c27074, c27075⟩, ⟨c27077, c27079⟩⟩, ⟨⟨c27082 h, c27083 h⟩, ⟨c27084 h, c27085⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c27086, c27088⟩, ⟨c27090, c27093 h⟩⟩, ⟨⟨c27094 h, c27095 h⟩, ⟨c27190, c27191⟩⟩⟩, ⟨⟨⟨c27193, c27195⟩, ⟨c27198 h, c27199 h⟩⟩, ⟨⟨c27200 h, c27201⟩, ⟨c27202, c27204⟩⟩⟩⟩, ⟨⟨c27206, c27209 h⟩, ⟨c27210 h, c27211 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble102188
