import Section6Pilot.Attach106280
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch25
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106280
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106280 Attach106280 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 699 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 700 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3
  | 701 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5
  | 702 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 705 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 706 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3
  | 707 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5
  | 708 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 709 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4
  | 710 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6
  | 711 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 712 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3
  | 713 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6
  | 714 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 715 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4
  | 716 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5
  | 717 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 718 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3
  | 719 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6
  | 720 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 721 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4
  | 722 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5
  | 723 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,1⟩
  | 726 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,0⟩
  | 727 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,0⟩ 1
  | 728 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,0⟩ 4
  | 729 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,1⟩
  | 732 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,2,0⟩
  | 733 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 1
  | 734 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 4
  | 735 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,2,1⟩
  | 736 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 0
  | 737 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 4
  | 738 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,4,0⟩
  | 739 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 1
  | 740 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 2
  | 741 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,2,1⟩
  | 744 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,4,0⟩
  | 745 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 1
  | 746 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 2
  | 747 => endFull t A B {0,1,2} {3,5,6} 4 3
  | 754 => ordFull t A {0,1,2} {3,5,6} 4 5
  | 755 => ordFull t A {0,1,2} {3,5,6} 4 6
  | 756 => endFull t B A {0,1,2} {3,5,6} 4 3
  | 763 => ordFull t B {0,1,2} {3,5,6} 4 5
  | 764 => ordFull t B {0,1,2} {3,5,6} 4 6
  | 765 => ordFull t A {3,5,6} {0,1,2} 4 0
  | 766 => ordFull t A {3,5,6} {0,1,2} 4 1
  | 767 => endFull t A B {3,5,6} {0,1,2} 4 2
  | 768 => endC1 t B {3,5,6} {0,1,2} 4 2
  | 769 => endC2 t A B {3,5,6} {0,1,2} 4 2 3
  | 770 => endC2 t A B {3,5,6} {0,1,2} 4 2 5
  | 771 => endC2 t A B {3,5,6} {0,1,2} 4 2 6
  | 772 => False
  | 773 => endC3b t A B {3,5,6} {0,1,2} 4 2
  | 774 => ordFull t B {3,5,6} {0,1,2} 4 0
  | 775 => ordFull t B {3,5,6} {0,1,2} 4 1
  | 776 => endFull t B A {3,5,6} {0,1,2} 4 2
  | 777 => endC1 t A {3,5,6} {0,1,2} 4 2
  | 778 => endC2 t B A {3,5,6} {0,1,2} 4 2 3
  | 779 => endC2 t B A {3,5,6} {0,1,2} 4 2 5
  | 780 => endC2 t B A {3,5,6} {0,1,2} 4 2 6
  | 781 => False
  | 782 => endC3b t B A {3,5,6} {0,1,2} 4 2
  | 783 => endFull t A B {0,1,2} {4,5,6} 3 4
  | 790 => ordFull t A {0,1,2} {4,5,6} 3 5
  | 791 => ordFull t A {0,1,2} {4,5,6} 3 6
  | 792 => endFull t B A {0,1,2} {4,5,6} 3 4
  | 799 => ordFull t B {0,1,2} {4,5,6} 3 5
  | 800 => ordFull t B {0,1,2} {4,5,6} 3 6
  | 801 => ordFull t A {4,5,6} {0,1,2} 3 1
  | 802 => ordFull t B {4,5,6} {0,1,2} 3 1
  | 803 => ordFull t A {0,1,4} {3,5,6} 2 6
  | 804 => ordFull t B {0,1,4} {3,5,6} 2 6
  | 805 => ordFull t A {3,5,6} {0,1,4} 2 0
  | 806 => ordFull t A {3,5,6} {0,1,4} 2 1
  | 807 => endFull t A B {3,5,6} {0,1,4} 2 4
  | 808 => endC1 t B {3,5,6} {0,1,4} 2 4
  | 809 => endC2 t A B {3,5,6} {0,1,4} 2 4 3
  | 810 => endC2 t A B {3,5,6} {0,1,4} 2 4 5
  | 811 => endC2 t A B {3,5,6} {0,1,4} 2 4 6
  | 812 => False
  | 813 => endC3b t A B {3,5,6} {0,1,4} 2 4
  | 814 => ordFull t B {3,5,6} {0,1,4} 2 0
  | 815 => ordFull t B {3,5,6} {0,1,4} 2 1
  | 816 => endFull t B A {3,5,6} {0,1,4} 2 4
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach106280.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach106280.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach106280.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach106280.val Selector.valuation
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
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 700 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 700 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 706 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 706 (by decide)]
  rfl

private theorem aux707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 707 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 707 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 712 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 712 (by decide)]
  rfl

private theorem aux713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 713 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 713 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 718 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 718 (by decide)]
  rfl

private theorem aux719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 719 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 719 (by decide)]
  rfl

private theorem aux720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 720 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 720 (by decide)]
  rfl

private theorem aux721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 721 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 721 (by decide)]
  rfl

private theorem aux722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 722 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 722 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,1⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,0⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 727 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,0⟩ 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 727 (by decide)]
  rfl

private theorem aux728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 728 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,0⟩ 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 728 (by decide)]
  rfl

private theorem aux729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 729 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,1⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 729 (by decide)]
  rfl

private theorem aux732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 732 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,2,0⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 732 (by decide)]
  rfl

private theorem aux733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 733 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 733 (by decide)]
  rfl

private theorem aux734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 734 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 734 (by decide)]
  rfl

private theorem aux735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 735 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,2,1⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 735 (by decide)]
  rfl

private theorem aux736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 736 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 0 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 736 (by decide)]
  rfl

private theorem aux737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 737 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 737 (by decide)]
  rfl

private theorem aux738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 738 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,4,0⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 738 (by decide)]
  rfl

private theorem aux739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 739 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 739 (by decide)]
  rfl

private theorem aux740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 740 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 2 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 740 (by decide)]
  rfl

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,2,1⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,4,0⟩ := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 2 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ endFull t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ ordFull t A {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ ordFull t A {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ endFull t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ ordFull t B {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ ordFull t B {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ ordFull t A {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

private theorem aux766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 766 ↔ ordFull t A {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 766 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ endFull t A B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 768 ↔ endC1 t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 768 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ endC2 t A B {3,5,6} {0,1,2} 4 2 3 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ endC2 t A B {3,5,6} {0,1,2} 4 2 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ endC2 t A B {3,5,6} {0,1,2} 4 2 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ False := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ endC3b t A B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ ordFull t B {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ ordFull t B {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ endFull t B A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ endC1 t A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ endC2 t B A {3,5,6} {0,1,2} 4 2 3 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ endC2 t B A {3,5,6} {0,1,2} 4 2 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ endC2 t B A {3,5,6} {0,1,2} 4 2 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ False := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ endC3b t B A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ endFull t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

private theorem aux790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 790 ↔ ordFull t A {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 790 (by decide)]
  rfl

private theorem aux791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 791 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 791 (by decide)]
  rfl

private theorem aux792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 792 ↔ endFull t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 792 (by decide)]
  rfl

private theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ ordFull t B {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

private theorem aux800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 800 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 800 (by decide)]
  rfl

private theorem aux801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 801 ↔ ordFull t A {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 801 (by decide)]
  rfl

private theorem aux802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 802 ↔ ordFull t B {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 802 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ ordFull t A {0,1,4} {3,5,6} 2 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 804 ↔ ordFull t B {0,1,4} {3,5,6} 2 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 804 (by decide)]
  rfl

private theorem aux805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 805 ↔ ordFull t A {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 805 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ ordFull t A {3,5,6} {0,1,4} 2 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ endFull t A B {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

private theorem aux808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 808 ↔ endC1 t B {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 808 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ endC2 t A B {3,5,6} {0,1,4} 2 4 3 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 810 ↔ endC2 t A B {3,5,6} {0,1,4} 2 4 5 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 810 (by decide)]
  rfl

private theorem aux811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 811 ↔ endC2 t A B {3,5,6} {0,1,4} 2 4 6 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 811 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ False := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 813 ↔ endC3b t A B {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 813 (by decide)]
  rfl

private theorem aux814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 814 ↔ ordFull t B {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 814 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ ordFull t B {3,5,6} {0,1,4} 2 1 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 816 ↔ endFull t B A {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach106280.val Selector.valuation
  rw [Membership.selector 816 (by decide)]
  rfl

private theorem c177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 15 → ¬ v t A B 87 → ¬ v t A B 27 → ¬ v t A B 80 → ¬ v t A B 17 → ¬ v t A B 113 → ¬ v t A B 116 → False := by
  intro hp
  have hm : ps[14] ∈ family G t A := (Membership.left 14 (by decide)).mp hp
  have hsub : ∀ s ∈ ([19, 72] : List Nat), Joint.decode s ∈ ps[14] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[14] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([19, 72] : List Nat), s ∈ raw[14] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 14 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[14].card = raw[14].length := by
    have hok := matched.2 14 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([19, 72] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[14].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := ps.length) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [19, 72] hsub hbud [87, 27, 80, 17, 113, 116]
    (by decide +kernel) (by decide +kernel)

private theorem c361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 60 → ¬ v t A B 96 → ¬ v t A B 64 → ¬ v t A B 61 → ¬ v t A B 63 → ¬ v t A B 106 → ¬ v t A B 161 → False := by
  intro hp
  have hm : ps[59] ∈ family G t A := (Membership.left 59 (by decide)).mp hp
  have hsub : ∀ s ∈ ([6, 112] : List Nat), Joint.decode s ∈ ps[59] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[59] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([6, 112] : List Nat), s ∈ raw[59] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 59 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[59].card = raw[59].length := by
    have hok := matched.2 59 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([6, 112] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[59].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := ps.length) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [6, 112] hsub hbud [96, 64, 61, 63, 106, 161]
    (by decide +kernel) (by decide +kernel)

private theorem c26503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 699 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux699.mpr h3)

private theorem c26505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux700.mp p).1)

private theorem c26515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 700 → ¬ v t A B 102 → ¬ v t A B 105 → ¬ v t A B 108 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 72) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [102, 105, 108] (by decide +kernel) (aux700.mp p).2

private theorem c26516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux701.mp p).1)

private theorem c26517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 701 → ¬ v t A B 102 → ¬ v t A B 106 → ¬ v t A B 110 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [102, 106, 110] (by decide +kernel) (aux701.mp p).2

private theorem c26518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 700 → ¬ v t A B 701 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux699.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux700.mpr hp)
  · exact n1 (aux701.mpr hq)

private theorem c26519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 702 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux702.mpr h3)

private theorem c26520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 103 → ¬ v t A B 109 → ¬ v t A B 104 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 103 → ¬ v t A B 109 → ¬ v t A B 102 → ¬ v t A B 705 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux705.mpr h3)

private theorem c26536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux706.mp p).1)

private theorem c26546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 706 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 7 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 72) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 4, 7] (by decide +kernel) (aux706.mp p).2

private theorem c26547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux707.mp p).1)

private theorem c26549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 706 → ¬ v t A B 707 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux705.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux706.mpr hp)
  · exact n1 (aux707.mpr hq)

private theorem c26550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 103 → ¬ v t A B 104 → ¬ v t A B 106 → ¬ v t A B 708 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux708.mpr h3)

private theorem c26551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux709.mp p).1)

private theorem c26562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux710.mp p).1)

private theorem c26564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 709 → ¬ v t A B 710 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux708.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux709.mpr hp)
  · exact n1 (aux710.mpr hq)

private theorem c26565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 711 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux711.mpr h3)

private theorem c26567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat false 61 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux712.mp p).1)

private theorem c26577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 712 → ¬ v t A B 102 → ¬ v t A B 103 → ¬ v t A B 104 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [102, 103, 104] (by decide +kernel) (aux712.mp p).2

private theorem c26578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux713.mp p).1)

private theorem c26579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 713 → ¬ v t A B 102 → ¬ v t A B 106 → ¬ v t A B 110 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [102, 106, 110] (by decide +kernel) (aux713.mp p).2

private theorem c26580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 712 → ¬ v t A B 713 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux711.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux712.mpr hp)
  · exact n1 (aux713.mpr hq)

private theorem c26581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 714 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux714.mpr h3)

private theorem c26582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat false 60 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux715.mp p).1)

private theorem c26593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux716.mp p).1)

private theorem c26595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 715 → ¬ v t A B 716 → ¬ v t A B 106 → False := by
  intro p n0 n1 nb
  rcases (aux714.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux715.mpr hp)
  · exact n1 (aux716.mpr hq)

private theorem c26596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 105 → ¬ v t A B 107 → ¬ v t A B 108 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 105 → ¬ v t A B 107 → ¬ v t A B 102 → ¬ v t A B 717 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux717.mpr h3)

private theorem c26598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 163 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 160 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux718.mp p).1)

private theorem c26608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 718 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 2, 3] (by decide +kernel) (aux718.mp p).2

private theorem c26609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 719 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux719.mp p).1)

private theorem c26610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 719 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux719.mp p).2

private theorem c26611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 718 → ¬ v t A B 719 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux717.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux718.mpr hp)
  · exact n1 (aux719.mpr hq)

private theorem c26612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 105 → ¬ v t A B 108 → ¬ v t A B 106 → ¬ v t A B 720 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux720.mpr h3)

private theorem c26613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 162 → False := by
  intro p deny
  exact deny ((litPat true 60 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 160 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux721.mp p).1)

private theorem c26623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 721 → ¬ v t A B 2 → ¬ v t A B 5 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 80) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [2, 5, 8] (by decide +kernel) (aux721.mp p).2

private theorem c26624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 722 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux722.mp p).1)

private theorem c26625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 722 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux722.mp p).2

private theorem c26626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 721 → ¬ v t A B 722 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux720.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux721.mpr hp)
  · exact n1 (aux722.mpr hq)

private theorem c26627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 11 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((litPat false 10 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 112 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((litPat true 10 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 31 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((litPat false 30 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 132 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((litPat true 30 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 36 → ¬ v t A B 84 → ¬ v t A B 41 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,4⟩) h (by decide) (by decide)
    ((litPat false 35 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 83 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 40 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 36 → ¬ v t A B 84 → ¬ v t A B 1 → ¬ v t A B 723 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 35 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 83 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨2,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux723.mpr h3)

private theorem c26637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.paint ⟨2,0,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨2,0,4,1⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c26639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,4,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨2,0,4,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c26651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 36 → ¬ v t A B 41 → ¬ v t A B 12 → ¬ v t A B 726 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 35 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 40 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux726.mpr h3)

private theorem c26652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.paint ⟨4,1,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat false 87 [0, 1, 2, 3, 1, 4, 4] (TradeIndex.paint ⟨4,1,2,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c26654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat false 86 [0, 1, 2, 3, 1, 4, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c26658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨4,1,2,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 0, 2, 1, 2, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 727 → ¬ v t A B 102 → ¬ v t A B 113 → ¬ v t A B 120 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 104 3) (fun q => TradeIndex.armTest ⟨4,1,2,0⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [102, 113, 120] (by decide +kernel) (aux727.mp p).2

private theorem c26664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 728 → ¬ v t A B 113 → ¬ v t A B 152 → ¬ v t A B 178 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 104 17) (fun q => TradeIndex.armTest ⟨4,1,2,0⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [113, 152, 178] (by decide +kernel) (aux728.mp p).2

private theorem c26665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 727 → ¬ v t A B 728 → ¬ v t A B 113 → False := by
  intro p n0 n1 nb
  rcases (aux726.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux728.mpr hp)
  · exact n0 (aux727.mpr hq)

private theorem c26666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 137 → ¬ v t A B 185 → ¬ v t A B 142 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide)
    ((litPat true 35 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 83 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 40 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 137 → ¬ v t A B 185 → ¬ v t A B 102 → ¬ v t A B 729 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 35 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 83 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨2,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux729.mpr h3)

private theorem c26668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 40 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.paint ⟨2,0,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨2,0,4,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c26675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 0, 2, 1, 2, 3] (TradeIndex.paint ⟨2,0,4,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 137 → ¬ v t A B 142 → ¬ v t A B 113 → ¬ v t A B 732 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 35 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 40 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux732.mpr h3)

private theorem c26684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 189 → False := by
  intro p deny
  exact deny ((litPat true 87 [0, 1, 2, 3, 1, 4, 4] (TradeIndex.paint ⟨4,1,2,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c26685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 188 → False := by
  intro p deny
  exact deny ((litPat true 86 [0, 1, 2, 3, 1, 4, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c26689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨4,1,2,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 0, 2, 1, 2, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 733 → ¬ v t A B 178 → False := by
  intro p deny
  exact deny ((litPat true 76 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.armFace ⟨4,1,2,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux733.mp p).1)

private theorem c26694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 734 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨4,1,2,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux734.mp p).1)

private theorem c26696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 733 → ¬ v t A B 734 → ¬ v t A B 12 → False := by
  intro p n0 n1 nb
  rcases (aux732.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux734.mpr hp)
  · exact n0 (aux733.mpr hq)

private theorem c26697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 51 → ¬ v t A B 56 → ¬ v t A B 77 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,2⟩) h (by decide) (by decide)
    ((litPat false 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 55 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 76 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 51 → ¬ v t A B 56 → ¬ v t A B 12 → ¬ v t A B 735 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,2,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 55 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux735.mpr h3)

private theorem c26699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.paint ⟨4,0,2,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat false 79 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨4,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.paint ⟨4,0,2,1⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨4,0,2,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.armFace ⟨4,0,2,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux736.mp p).1)

private theorem c26710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨4,0,2,1⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux737.mp p).1)

private theorem c26712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 736 → ¬ v t A B 737 → ¬ v t A B 113 → False := by
  intro p n0 n1 nb
  rcases (aux735.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux737.mpr hp)
  · exact n0 (aux736.mpr hq)

private theorem c26713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 51 → ¬ v t A B 77 → ¬ v t A B 1 → ¬ v t A B 738 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 76 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨2,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux738.mpr h3)

private theorem c26714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.paint ⟨2,1,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨2,1,4,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c26716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat false 61 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨2,1,4,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨2,1,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c26719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 1, 2, 0, 3, 3] (TradeIndex.paint ⟨2,1,4,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c26721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨2,1,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,1,4,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux739.mp p).1)

private theorem c26725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,1,4,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux740.mp p).1)

private theorem c26727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 739 → ¬ v t A B 740 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux738.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux740.mpr hp)
  · exact n0 (aux739.mpr hq)

private theorem c26728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 152 → ¬ v t A B 157 → ¬ v t A B 178 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide)
    ((litPat true 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 55 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 76 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 152 → ¬ v t A B 157 → ¬ v t A B 113 → ¬ v t A B 741 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,2,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 55 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux741.mpr h3)

private theorem c26730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 178 → False := by
  intro p deny
  exact deny ((litPat true 76 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.paint ⟨4,0,2,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 181 → False := by
  intro p deny
  exact deny ((litPat true 79 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨4,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.paint ⟨4,0,2,1⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 154 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨4,0,2,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨4,0,2,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 152 → ¬ v t A B 178 → ¬ v t A B 102 → ¬ v t A B 744 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 76 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨2,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux744.mpr h3)

private theorem c26745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.paint ⟨2,1,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 165 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨2,1,4,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c26747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 163 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨2,1,4,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨2,1,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c26749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.paint ⟨2,1,4,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 1, 2, 0, 3, 3] (TradeIndex.paint ⟨2,1,4,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c26751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 154 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨2,1,4,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨2,1,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 40 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,1,4,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux745.mp p).1)

private theorem c26756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,1,4,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux746.mp p).1)

private theorem c26758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 745 → ¬ v t A B 746 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux744.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux746.mpr hp)
  · exact n0 (aux745.mpr hq)

private theorem c26759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c26760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 102 → ¬ v t A B 108 → ¬ v t A B 104 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c26761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 1 → ¬ v t A B 56 → ¬ v t A B 41 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 55 40 {3,5,6} {0,1,2} 4 2 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 2, 2] rfl (by decide +kernel))

private theorem c26762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 102 → ¬ v t A B 157 → ¬ v t A B 142 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 55 40 {3,5,6} {0,1,2} 4 2 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 2, 2] rfl (by decide +kernel))

private theorem c26766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 113 → ¬ v t A B 185 → ¬ v t A B 178 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 11 83 76 {3,5,6} {0,1,4} 2 4 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 3, 3] rfl (by decide +kernel))

private theorem c26767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux747.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → v t A B 4 → ¬ v t A B 91 → False := by
  intro p hd deny
  have htr : triple t A {0,1,2} (({3,5,6} : Finset V).erase 5) {4,5} := by
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide,
        show ({4,5} : Finset V) = {4,5} by decide]
    exact (litTriple false 3 (by decide) [0, 0, 0, 1, 2, 2, 1] rfl {0,1,2} {3,6} {4,5} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 90 (by decide) [0, 1, 2, 3, 4, 3, 3] rfl {3,5,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux754.mp p).2.2 htr))

private theorem c26803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux755.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {0,1,2} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 1 → ¬ v t A B 747 → ¬ v t A B 754 → ¬ v t A B 755 → ¬ v t A B 9 → False := by
  intro p na747 na754 na755 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106280 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na747 (aux747.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na754 (aux754.mpr hand)
    · exact na755 (aux755.mpr hand)

private theorem c26814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := (aux756.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 55 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := (aux764.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {0,1,2} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 55 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 102 → ¬ v t A B 756 → ¬ v t A B 763 → ¬ v t A B 764 → ¬ v t A B 110 → False := by
  intro p na756 na763 na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106280 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na756 (aux756.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na763 (aux763.mpr hand)
    · exact na764 (aux764.mpr hand)

private theorem c26860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 102 → ¬ v t A B 756 → ¬ v t A B 763 → ¬ v t A B 764 → ¬ v t A B 104 → False := by
  intro p na756 na763 na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {0,1,2} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106280 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na756 (aux756.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na763 (aux763.mpr hand)
    · exact na764 (aux764.mpr hand)

private theorem c26862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux765.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux765.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux765.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux766.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux766.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux766.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux767.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := aux768.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = {0,1,4} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 769 → ¬ v t A B 113 → ¬ v t A B 117 → False := by
  intro p
  have hw := (aux769.mp p).2.2
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = Joint.decode 19 by decide,
      show ({3,5,6} : Finset V).erase 3 = Joint.decode 96 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 96 4)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [113, 117] (by decide +kernel) hw

private theorem c26883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux770.mp p).2.1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 771 → ¬ v t A B 112 → ¬ v t A B 113 → ¬ v t A B 114 → False := by
  intro p
  have hw := (aux771.mp p).2.2
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = Joint.decode 19 by decide,
      show ({3,5,6} : Finset V).erase 6 = Joint.decode 40 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 40 4)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [112, 113, 114] (by decide +kernel) hw

private theorem c26891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 7 → False := by
  intro p; exact (aux772.mp p).elim

private theorem c26898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux773.mp p).1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 768 → ¬ v t A B 769 → ¬ v t A B 770 → ¬ v t A B 771 → ¬ v t A B 772 → ¬ v t A B 773 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux767.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux768.mpr h1)
  · have hcases : ∀ d ∈ ({3,5,6} : Finset V), d = 3 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux769.mpr h2)
    · exact n2b (aux770.mpr h2)
    · exact n2c (aux771.mpr h2)
  · exact n3b (aux773.mpr h3)

private theorem c26905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 1 → ¬ v t A B 765 → ¬ v t A B 766 → ¬ v t A B 767 → ¬ v t A B 56 → False := by
  intro p na765 na766 na767 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 55 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na767 (aux767.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na765 (aux765.mpr hand)
    · exact na766 (aux766.mpr hand)

private theorem c26906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 1 → ¬ v t A B 765 → ¬ v t A B 766 → ¬ v t A B 767 → ¬ v t A B 41 → False := by
  intro p na765 na766 na767 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na767 (aux767.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na765 (aux765.mpr hand)
    · exact na766 (aux766.mpr hand)

private theorem c26907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 1 → ¬ v t A B 765 → ¬ v t A B 766 → ¬ v t A B 767 → ¬ v t A B 19 → False := by
  intro p na765 na766 na767 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na767 (aux767.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na765 (aux765.mpr hand)
    · exact na766 (aux766.mpr hand)

private theorem c26908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := (aux774.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 55 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux774.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux774.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux774.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := (aux775.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux775.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux775.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux775.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := (aux776.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := aux777.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = {0,1,4} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 778 → ¬ v t A B 12 → ¬ v t A B 16 → False := by
  intro p
  have hw := (aux778.mp p).2.2
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = Joint.decode 19 by decide,
      show ({3,5,6} : Finset V).erase 3 = Joint.decode 96 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 19 96 4)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [12, 16] (by decide +kernel) hw

private theorem c26930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := (aux779.mp p).2.1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 780 → ¬ v t A B 11 → ¬ v t A B 12 → ¬ v t A B 13 → False := by
  intro p
  have hw := (aux780.mp p).2.2
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = Joint.decode 19 by decide,
      show ({3,5,6} : Finset V).erase 6 = Joint.decode 40 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 19 40 4)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 12, 13] (by decide +kernel) hw

private theorem c26938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 108 → False := by
  intro p; exact (aux781.mp p).elim

private theorem c26945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux782.mp p).1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 777 → ¬ v t A B 778 → ¬ v t A B 779 → ¬ v t A B 780 → ¬ v t A B 781 → ¬ v t A B 782 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux776.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux777.mpr h1)
  · have hcases : ∀ d ∈ ({3,5,6} : Finset V), d = 3 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux778.mpr h2)
    · exact n2b (aux779.mpr h2)
    · exact n2c (aux780.mpr h2)
  · exact n3b (aux782.mpr h3)

private theorem c26952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 102 → ¬ v t A B 774 → ¬ v t A B 775 → ¬ v t A B 776 → ¬ v t A B 157 → False := by
  intro p na774 na775 na776 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 55 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na776 (aux776.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na774 (aux774.mpr hand)
    · exact na775 (aux775.mpr hand)

private theorem c26953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 102 → ¬ v t A B 774 → ¬ v t A B 775 → ¬ v t A B 776 → ¬ v t A B 142 → False := by
  intro p na774 na775 na776 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na776 (aux776.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na774 (aux774.mpr hand)
    · exact na775 (aux775.mpr hand)

private theorem c26954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 102 → ¬ v t A B 774 → ¬ v t A B 775 → ¬ v t A B 776 → ¬ v t A B 120 → False := by
  intro p na774 na775 na776 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na776 (aux776.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na774 (aux774.mpr hand)
    · exact na775 (aux775.mpr hand)

private theorem c26955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux783.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 790 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux790.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux791.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 5 → ¬ v t A B 783 → ¬ v t A B 790 → ¬ v t A B 791 → ¬ v t A B 9 → False := by
  intro p na783 na790 na791 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106280 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106280 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na783 (aux783.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106280 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na790 (aux790.mpr hand)
    · exact na791 (aux791.mpr hand)

private theorem c27002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 792 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := (aux792.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 59 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux800.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 59 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := ((aux800.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 106 → ¬ v t A B 792 → ¬ v t A B 799 → ¬ v t A B 800 → ¬ v t A B 110 → False := by
  intro p na792 na799 na800 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106280 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106280 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na792 (aux792.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106280 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na799 (aux799.mpr hand)
    · exact na800 (aux800.mpr hand)

private theorem c27049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := (aux801.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux801.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux801.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux801.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 5 → ¬ v t A B 801 → ¬ v t A B 60 → False := by
  intro p na801 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 59 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na801 (aux801.mpr hand)

private theorem c27058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 5 → ¬ v t A B 801 → ¬ v t A B 45 → False := by
  intro p na801 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na801 (aux801.mpr hand)

private theorem c27059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 5 → ¬ v t A B 801 → ¬ v t A B 24 → False := by
  intro p na801 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na801 (aux801.mpr hand)

private theorem c27060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := (aux802.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux802.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := ((aux802.mp p).2.1 4 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide,
      show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 48 (by decide) [0, 1, 0, 2, 3, 4, 4] rfl {5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 109 → False := by
  intro p deny
  have mem := ((aux802.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 107 → False := by
  intro p deny
  have mem := ((aux802.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 106 → ¬ v t A B 802 → ¬ v t A B 161 → False := by
  intro p na802 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 59 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na802 (aux802.mpr hand)

private theorem c27069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 106 → ¬ v t A B 802 → ¬ v t A B 146 → False := by
  intro p na802 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na802 (aux802.mpr hand)

private theorem c27070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 106 → ¬ v t A B 802 → ¬ v t A B 125 → False := by
  intro p na802 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106280 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106280 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na802 (aux802.mpr hand)

private theorem c27071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux803.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := ((aux803.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 83 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux803.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 76 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux803.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux803.mp p).2.1 4 (by decide)).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide,
      show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 2, 4] rfl {0,1} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 12 → ¬ v t A B 803 → ¬ v t A B 16 → False := by
  intro p na803 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106280 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na803 (aux803.mpr hand)

private theorem c27080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 12 → ¬ v t A B 803 → ¬ v t A B 15 → False := by
  intro p na803 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {0,1,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106280 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na803 (aux803.mpr hand)

private theorem c27081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 12 → ¬ v t A B 803 → ¬ v t A B 13 → False := by
  intro p na803 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106280 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na803 (aux803.mpr hand)

private theorem c27082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 114 → False := by
  intro p deny
  have mem := (aux804.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 185 → False := by
  intro p deny
  have mem := ((aux804.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 178 → False := by
  intro p deny
  have mem := ((aux804.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 76 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := ((aux804.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := ((aux804.mp p).2.1 4 (by decide)).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide,
      show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 2, 4] rfl {0,1} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 113 → ¬ v t A B 804 → ¬ v t A B 117 → False := by
  intro p na804 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106280 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na804 (aux804.mpr hand)

private theorem c27091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 113 → ¬ v t A B 804 → ¬ v t A B 116 → False := by
  intro p na804 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {0,1,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106280 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na804 (aux804.mpr hand)

private theorem c27092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 113 → ¬ v t A B 804 → ¬ v t A B 114 → False := by
  intro p na804 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106280 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106280 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na804 (aux804.mpr hand)

private theorem c27096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux805.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 102 → False := by
  intro p deny
  have mem := aux808.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({0,1,4} : Finset V).erase 4) = {0,1,2} by decide] at mem
  exact deny ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 809 → ¬ v t A B 102 → ¬ v t A B 106 → ¬ v t A B 110 → False := by
  intro p
  have hw := (aux809.mp p).2.2
  rw [show insert (2 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 7 by decide,
      show ({3,5,6} : Finset V).erase 3 = Joint.decode 96 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 7 96 16)
    (fun q => Joint.decode 7 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 7).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [102, 106, 110] (by decide +kernel) hw

private theorem c27115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := (aux810.mp p).2.1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 811 → ¬ v t A B 102 → ¬ v t A B 103 → ¬ v t A B 104 → False := by
  intro p
  have hw := (aux811.mp p).2.2
  rw [show insert (2 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 7 by decide,
      show ({3,5,6} : Finset V).erase 6 = Joint.decode 40 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 7 40 16)
    (fun q => Joint.decode 7 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 7).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [102, 103, 104] (by decide +kernel) hw

private theorem c27123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 15 → False := by
  intro p; exact (aux812.mp p).elim

private theorem c27130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux813.mp p).1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 808 → ¬ v t A B 809 → ¬ v t A B 810 → ¬ v t A B 811 → ¬ v t A B 812 → ¬ v t A B 813 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux807.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux808.mpr h1)
  · have hcases : ∀ d ∈ ({3,5,6} : Finset V), d = 3 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux809.mpr h2)
    · exact n2b (aux810.mpr h2)
    · exact n2c (aux811.mpr h2)
  · exact n3b (aux813.mpr h3)

private theorem c27137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 12 → ¬ v t A B 805 → ¬ v t A B 806 → ¬ v t A B 807 → ¬ v t A B 84 → False := by
  intro p na805 na806 na807 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 83 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106280 2 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 106280 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na807 (aux807.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106280 2 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na805 (aux805.mpr hand)
    · exact na806 (aux806.mpr hand)

private theorem c27138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 12 → ¬ v t A B 805 → ¬ v t A B 806 → ¬ v t A B 807 → ¬ v t A B 77 → False := by
  intro p na805 na806 na807 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 76 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106280 2 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 106280 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na807 (aux807.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106280 2 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na805 (aux805.mpr hand)
    · exact na806 (aux806.mpr hand)

private theorem c27141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := ((aux814.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux814.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := ((aux815.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux815.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 816 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := (aux816.mp p).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c27185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 113 → ¬ v t A B 814 → ¬ v t A B 815 → ¬ v t A B 816 → ¬ v t A B 178 → False := by
  intro p na814 na815 na816 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 76 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106280 2 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 106280 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na816 (aux816.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106280 2 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na814 (aux814.mpr hand)
    · exact na815 (aux815.mpr hand)

private theorem c27186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106280) : v t A B 113 → ¬ v t A B 814 → ¬ v t A B 815 → ¬ v t A B 816 → ¬ v t A B 120 → False := by
  intro p na814 na815 na816 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106280 2 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 106280 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na816 (aux816.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106280 2 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na814 (aux814.mpr hand)
    · exact na815 (aux815.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106280 i j = true) : False := by
  have agree : Realizes G t 106280 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106280 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R106280.unsat (v t A B) (show R106280.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 13 (by decide)⟩⟩, ⟨⟨no 14 (by decide), no 15 (by decide)⟩, ⟨no 16 (by decide), no 18 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨no 22 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 26 (by decide), no 27 (by decide)⟩, ⟨no 35 (by decide), no 36 (by decide)⟩⟩⟩, ⟨⟨⟨no 37 (by decide), no 38 (by decide)⟩, ⟨no 40 (by decide), no 41 (by decide)⟩⟩, ⟨⟨no 42 (by decide), no 43 (by decide)⟩, ⟨no 44 (by decide), no 46 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 48 (by decide), no 50 (by decide)⟩, ⟨no 51 (by decide), no 52 (by decide)⟩⟩, ⟨⟨no 53 (by decide), no 55 (by decide)⟩, ⟨no 56 (by decide), no 57 (by decide)⟩⟩⟩, ⟨⟨⟨no 58 (by decide), no 59 (by decide)⟩, ⟨no 60 (by decide), no 61 (by decide)⟩⟩, ⟨⟨no 62 (by decide), no 63 (by decide)⟩, ⟨no 69 (by decide), no 76 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 79 (by decide), no 83 (by decide)⟩, ⟨no 86 (by decide), no 87 (by decide)⟩⟩, ⟨⟨no 90 (by decide), no 95 (by decide)⟩, ⟨c177 h, c361 h⟩⟩⟩, ⟨⟨⟨row487 h.agree (rest t A B), row488 h.agree (rest t A B)⟩, ⟨row491 h.agree (rest t A B), row492 h.agree (rest t A B)⟩⟩, ⟨⟨row497 h.agree (rest t A B), row500 h.agree (rest t A B)⟩, ⟨row505 h.agree (rest t A B), row577 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row578 h.agree (rest t A B), row589 h.agree (rest t A B)⟩, ⟨row657 h.agree (rest t A B), row658 h.agree (rest t A B)⟩⟩, ⟨⟨row659 h.agree (rest t A B), row660 h.agree (rest t A B)⟩, ⟨row745 h.agree (rest t A B), row746 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row747 h.agree (rest t A B), row748 h.agree (rest t A B)⟩, ⟨row752 h.agree (rest t A B), row847 h.agree (rest t A B)⟩⟩, ⟨⟨row848 h.agree (rest t A B), row850 h.agree (rest t A B)⟩, ⟨row854 h.agree (rest t A B), row857 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row863 h.agree (rest t A B), row864 h.agree (rest t A B)⟩, ⟨row868 h.agree (rest t A B), row872 h.agree (rest t A B)⟩⟩, ⟨⟨row873 h.agree (rest t A B), row874 h.agree (rest t A B)⟩, ⟨row883 h.agree (rest t A B), row999 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1000 h.agree (rest t A B), row1023 h.agree (rest t A B)⟩, ⟨row1135 h.agree (rest t A B), row1136 h.agree (rest t A B)⟩⟩, ⟨⟨row1138 h.agree (rest t A B), row1139 h.agree (rest t A B)⟩, ⟨row1140 h.agree (rest t A B), row1141 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1142 h.agree (rest t A B), row1149 h.agree (rest t A B)⟩, ⟨row1150 h.agree (rest t A B), row1223 h.agree (rest t A B)⟩⟩, ⟨⟨row1224 h.agree (rest t A B), row1237 h.agree (rest t A B)⟩, ⟨row1321 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1322 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1323 h.agree (rest t A B), row1337 h.agree (rest t A B)⟩, ⟨row1340 h.agree (rest t A B), row1346 h.agree (rest t A B)⟩⟩, ⟨⟨row1347 h.agree (rest t A B), row1348 h.agree (rest t A B)⟩, ⟨row1431 h.agree (rest t A B), row1432 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1441 h.agree (rest t A B), row1521 h.agree (rest t A B)⟩, ⟨row1522 h.agree (rest t A B), row1523 h.agree (rest t A B)⟩⟩, ⟨⟨row1524 h.agree (rest t A B), row1525 h.agree (rest t A B)⟩, ⟨row1526 h.agree (rest t A B), row1528 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1623 h.agree (rest t A B), row1624 h.agree (rest t A B)⟩, ⟨row1729 h.agree (rest t A B), row1731 h.agree (rest t A B)⟩⟩, ⟨⟨row1732 h.agree (rest t A B), row1748 h.agree (rest t A B)⟩, ⟨row1757 h.agree (rest t A B), row1758 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1855 h.agree (rest t A B), row1856 h.agree (rest t A B)⟩, ⟨row1857 h.agree (rest t A B), row1858 h.agree (rest t A B)⟩⟩, ⟨⟨row1969 h.agree (rest t A B), row1970 h.agree (rest t A B)⟩, ⟨row1972 h.agree (rest t A B), row1975 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1976 h.agree (rest t A B), row2051 h.agree (rest t A B)⟩, ⟨row2052 h.agree (rest t A B), row2117 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2118 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2121 h.agree (rest t A B)⟩, ⟨row2122 h.agree (rest t A B), row2125 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2126 h.agree (rest t A B), row2141 h.agree (rest t A B)⟩, ⟨row2142 h.agree (rest t A B), row2207 h.agree (rest t A B)⟩⟩, ⟨⟨row2208 h.agree (rest t A B), row2209 h.agree (rest t A B)⟩, ⟨row2210 h.agree (rest t A B), row2293 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2294 h.agree (rest t A B), row2305 h.agree (rest t A B)⟩, ⟨row2306 h.agree (rest t A B), row2307 h.agree (rest t A B)⟩⟩, ⟨⟨row2308 h.agree (rest t A B), row2309 h.agree (rest t A B)⟩, ⟨row2310 h.agree (rest t A B), row2320 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2321 h.agree (rest t A B), row2415 h.agree (rest t A B)⟩, ⟨row2416 h.agree (rest t A B), row2421 h.agree (rest t A B)⟩⟩, ⟨⟨row2422 h.agree (rest t A B), row2431 h.agree (rest t A B)⟩, ⟨row2471 h.agree (rest t A B), row2553 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2554 h.agree (rest t A B), row2557 h.agree (rest t A B)⟩, ⟨row2558 h.agree (rest t A B), row2563 h.agree (rest t A B)⟩⟩, ⟨⟨row2568 h.agree (rest t A B), row2647 h.agree (rest t A B)⟩, ⟨row2648 h.agree (rest t A B), row2649 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2650 h.agree (rest t A B), row2741 h.agree (rest t A B)⟩, ⟨row2743 h.agree (rest t A B), row2744 h.agree (rest t A B)⟩⟩, ⟨⟨row2746 h.agree (rest t A B), row2749 h.agree (rest t A B)⟩, ⟨row2750 h.agree (rest t A B), row2755 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2766 h.agree (rest t A B), row2769 h.agree (rest t A B)⟩, ⟨row2841 h.agree (rest t A B), row2842 h.agree (rest t A B)⟩⟩, ⟨⟨row2843 h.agree (rest t A B), row2844 h.agree (rest t A B)⟩, ⟨row2945 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2946 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2947 h.agree (rest t A B), row2948 h.agree (rest t A B)⟩, ⟨row2950 h.agree (rest t A B), row2964 h.agree (rest t A B)⟩⟩, ⟨⟨row3043 h.agree (rest t A B), row3044 h.agree (rest t A B)⟩, ⟨row3046 h.agree (rest t A B), row3068 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3143 h.agree (rest t A B), row3144 h.agree (rest t A B)⟩, ⟨row3160 h.agree (rest t A B), row3224 h.agree (rest t A B)⟩⟩, ⟨⟨row3239 h.agree (rest t A B), row3242 h.agree (rest t A B)⟩, ⟨row3276 h.agree (rest t A B), row3348 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3350 h.agree (rest t A B), row3352 h.agree (rest t A B)⟩, ⟨row3354 h.agree (rest t A B), row3368 h.agree (rest t A B)⟩⟩, ⟨⟨row3374 h.agree (rest t A B), row3395 h.agree (rest t A B)⟩, ⟨row3396 h.agree (rest t A B), row3512 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3517 h.agree (rest t A B), row3518 h.agree (rest t A B)⟩, ⟨row3558 h.agree (rest t A B), row3646 h.agree (rest t A B)⟩⟩, ⟨⟨row3648 h.agree (rest t A B), row3652 h.agree (rest t A B)⟩, ⟨row3667 h.agree (rest t A B), row3747 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3748 h.agree (rest t A B), row3750 h.agree (rest t A B)⟩, ⟨row3768 h.agree (rest t A B), row3835 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3836 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3841 h.agree (rest t A B)⟩, ⟨row3842 h.agree (rest t A B), row3915 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3916 h.agree (rest t A B), row3918 h.agree (rest t A B)⟩, ⟨row4027 h.agree (rest t A B), row4028 h.agree (rest t A B)⟩⟩, ⟨⟨row4029 h.agree (rest t A B), row4030 h.agree (rest t A B)⟩, ⟨row4099 h.agree (rest t A B), row4100 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4231 h.agree (rest t A B), row4232 h.agree (rest t A B)⟩, ⟨row4235 h.agree (rest t A B), row4239 h.agree (rest t A B)⟩⟩, ⟨⟨row4240 h.agree (rest t A B), row4333 h.agree (rest t A B)⟩, ⟨row4334 h.agree (rest t A B), row4425 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4428 h.agree (rest t A B), row4431 h.agree (rest t A B)⟩, ⟨row4443 h.agree (rest t A B), row4451 h.agree (rest t A B)⟩⟩, ⟨⟨row4453 h.agree (rest t A B), row4454 h.agree (rest t A B)⟩, ⟨row4583 h.agree (rest t A B), row4584 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row4590 h.agree (rest t A B), row4721 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4722 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4723 h.agree (rest t A B)⟩⟩, ⟨⟨row4724 h.agree (rest t A B), row4727 h.agree (rest t A B)⟩, ⟨row4729 h.agree (rest t A B), row4730 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4731 h.agree (rest t A B), row4803 h.agree (rest t A B)⟩, ⟨row4804 h.agree (rest t A B), row4809 h.agree (rest t A B)⟩⟩, ⟨⟨row4817 h.agree (rest t A B), row4818 h.agree (rest t A B)⟩, ⟨row4827 h.agree (rest t A B), row4828 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4913 h.agree (rest t A B), row4914 h.agree (rest t A B)⟩, ⟨row4919 h.agree (rest t A B), row4920 h.agree (rest t A B)⟩⟩, ⟨⟨row4921 h.agree (rest t A B), row4922 h.agree (rest t A B)⟩, ⟨row4927 h.agree (rest t A B), row4943 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4965 h.agree (rest t A B), row5027 h.agree (rest t A B)⟩, ⟨row5028 h.agree (rest t A B), row5029 h.agree (rest t A B)⟩⟩, ⟨⟨row5030 h.agree (rest t A B), row5053 h.agree (rest t A B)⟩, ⟨row5055 h.agree (rest t A B), row5056 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5059 h.agree (rest t A B), row5073 h.agree (rest t A B)⟩, ⟨row5075 h.agree (rest t A B), row5129 h.agree (rest t A B)⟩⟩, ⟨⟨row5130 h.agree (rest t A B), row5133 h.agree (rest t A B)⟩, ⟨row5137 h.agree (rest t A B), row5138 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5140 h.agree (rest t A B), row5141 h.agree (rest t A B)⟩, ⟨row5142 h.agree (rest t A B), row5233 h.agree (rest t A B)⟩⟩, ⟨⟨row5234 h.agree (rest t A B), row5235 h.agree (rest t A B)⟩, ⟨row5236 h.agree (rest t A B), row5257 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5258 h.agree (rest t A B), row5261 h.agree (rest t A B)⟩, ⟨row5335 h.agree (rest t A B), row5336 h.agree (rest t A B)⟩⟩, ⟨⟨row5338 h.agree (rest t A B), row5342 h.agree (rest t A B)⟩, ⟨row5343 h.agree (rest t A B), row5351 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5359 h.agree (rest t A B), row5360 h.agree (rest t A B)⟩, ⟨row5362 h.agree (rest t A B), row5371 h.agree (rest t A B)⟩⟩, ⟨⟨row5375 h.agree (rest t A B), row5383 h.agree (rest t A B)⟩, ⟨row5513 h.agree (rest t A B), row5514 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5516 h.agree (rest t A B), row5517 h.agree (rest t A B)⟩, ⟨row5518 h.agree (rest t A B), row5519 h.agree (rest t A B)⟩⟩, ⟨⟨row5520 h.agree (rest t A B), row5535 h.agree (rest t A B)⟩, ⟨row5557 h.agree (rest t A B), row5558 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5615 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5616 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5617 h.agree (rest t A B), row5618 h.agree (rest t A B)⟩⟩, ⟨⟨row5625 h.agree (rest t A B), row5626 h.agree (rest t A B)⟩, ⟨row5628 h.agree (rest t A B), row5703 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5705 h.agree (rest t A B), row5706 h.agree (rest t A B)⟩, ⟨row5711 h.agree (rest t A B), row5712 h.agree (rest t A B)⟩⟩, ⟨⟨row5716 h.agree (rest t A B), row5835 h.agree (rest t A B)⟩, ⟨row5836 h.agree (rest t A B), row5837 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5838 h.agree (rest t A B), row5839 h.agree (rest t A B)⟩, ⟨row5840 h.agree (rest t A B), row5849 h.agree (rest t A B)⟩⟩, ⟨⟨row5850 h.agree (rest t A B), row5925 h.agree (rest t A B)⟩, ⟨row5926 h.agree (rest t A B), row5933 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5934 h.agree (rest t A B), row5939 h.agree (rest t A B)⟩, ⟨row5940 h.agree (rest t A B), row5957 h.agree (rest t A B)⟩⟩, ⟨⟨row6009 h.agree (rest t A B), row6010 h.agree (rest t A B)⟩, ⟨row6017 h.agree (rest t A B), row6021 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6022 h.agree (rest t A B), row6027 h.agree (rest t A B)⟩, ⟨row6121 h.agree (rest t A B), row6122 h.agree (rest t A B)⟩⟩, ⟨⟨row6123 h.agree (rest t A B), row6124 h.agree (rest t A B)⟩, ⟨row6171 h.agree (rest t A B), row6172 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6237 h.agree (rest t A B), row6240 h.agree (rest t A B)⟩, ⟨row6243 h.agree (rest t A B), row6244 h.agree (rest t A B)⟩⟩, ⟨⟨row6246 h.agree (rest t A B), row6247 h.agree (rest t A B)⟩, ⟨row6248 h.agree (rest t A B), row6252 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6263 h.agree (rest t A B), row6264 h.agree (rest t A B)⟩, ⟨row6266 h.agree (rest t A B), row6273 h.agree (rest t A B)⟩⟩, ⟨⟨row6283 h.agree (rest t A B), row6284 h.agree (rest t A B)⟩, ⟨row6393 h.agree (rest t A B), row6394 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6396 h.agree (rest t A B), row6397 h.agree (rest t A B)⟩, ⟨row6398 h.agree (rest t A B), row6399 h.agree (rest t A B)⟩⟩, ⟨⟨row6400 h.agree (rest t A B), row6408 h.agree (rest t A B)⟩, ⟨row6411 h.agree (rest t A B), row6412 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6487 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6488 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6495 h.agree (rest t A B), row6496 h.agree (rest t A B)⟩⟩, ⟨⟨row6516 h.agree (rest t A B), row6573 h.agree (rest t A B)⟩, ⟨row6574 h.agree (rest t A B), row6579 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6580 h.agree (rest t A B), row6699 h.agree (rest t A B)⟩, ⟨row6700 h.agree (rest t A B), row6701 h.agree (rest t A B)⟩⟩, ⟨⟨row6722 h.agree (rest t A B), row6767 h.agree (rest t A B)⟩, ⟨row6768 h.agree (rest t A B), row6771 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6867 h.agree (rest t A B), row6868 h.agree (rest t A B)⟩, ⟨row6869 h.agree (rest t A B), row6880 h.agree (rest t A B)⟩⟩, ⟨⟨row6883 h.agree (rest t A B), row6884 h.agree (rest t A B)⟩, ⟨row6894 h.agree (rest t A B), row6989 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6990 h.agree (rest t A B), row6996 h.agree (rest t A B)⟩, ⟨row7107 h.agree (rest t A B), row7108 h.agree (rest t A B)⟩⟩, ⟨⟨row7110 h.agree (rest t A B), row7115 h.agree (rest t A B)⟩, ⟨row7116 h.agree (rest t A B), row7121 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7122 h.agree (rest t A B), row7123 h.agree (rest t A B)⟩, ⟨row7132 h.agree (rest t A B), row7235 h.agree (rest t A B)⟩⟩, ⟨⟨row7236 h.agree (rest t A B), row7237 h.agree (rest t A B)⟩, ⟨row7238 h.agree (rest t A B), row7339 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row7340 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7341 h.agree (rest t A B)⟩, ⟨row7342 h.agree (rest t A B), row7347 h.agree (rest t A B)⟩⟩, ⟨⟨row7348 h.agree (rest t A B), row7362 h.agree (rest t A B)⟩, ⟨row7429 h.agree (rest t A B), row7430 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7431 h.agree (rest t A B), row7443 h.agree (rest t A B)⟩, ⟨row7444 h.agree (rest t A B), row7465 h.agree (rest t A B)⟩⟩, ⟨⟨row7485 h.agree (rest t A B), row7486 h.agree (rest t A B)⟩, ⟨row7555 h.agree (rest t A B), row7556 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7557 h.agree (rest t A B), row7566 h.agree (rest t A B)⟩, ⟨row7655 h.agree (rest t A B), row7656 h.agree (rest t A B)⟩⟩, ⟨⟨row7660 h.agree (rest t A B), row7697 h.agree (rest t A B)⟩, ⟨row7698 h.agree (rest t A B), row7745 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7746 h.agree (rest t A B), row7747 h.agree (rest t A B)⟩, ⟨row7748 h.agree (rest t A B), row7749 h.agree (rest t A B)⟩⟩, ⟨⟨row7751 h.agree (rest t A B), row7753 h.agree (rest t A B)⟩, ⟨row7758 h.agree (rest t A B), row7761 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7762 h.agree (rest t A B), row7769 h.agree (rest t A B)⟩, ⟨row7865 h.agree (rest t A B), row7866 h.agree (rest t A B)⟩⟩, ⟨⟨row7867 h.agree (rest t A B), row7869 h.agree (rest t A B)⟩, ⟨row7871 h.agree (rest t A B), row7872 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7877 h.agree (rest t A B), row7977 h.agree (rest t A B)⟩, ⟨row7978 h.agree (rest t A B), row7980 h.agree (rest t A B)⟩⟩, ⟨⟨row7985 h.agree (rest t A B), row7991 h.agree (rest t A B)⟩, ⟨row7992 h.agree (rest t A B), row7995 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8005 h.agree (rest t A B), row8131 h.agree (rest t A B)⟩, ⟨row8132 h.agree (rest t A B), row8137 h.agree (rest t A B)⟩⟩, ⟨⟨row8138 h.agree (rest t A B), row8155 h.agree (rest t A B)⟩, ⟨row8156 h.agree (rest t A B), row8162 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8227 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8228 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8230 h.agree (rest t A B), row8231 h.agree (rest t A B)⟩⟩, ⟨⟨row8232 h.agree (rest t A B), row8235 h.agree (rest t A B)⟩, ⟨row8236 h.agree (rest t A B), row8299 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8300 h.agree (rest t A B), row8307 h.agree (rest t A B)⟩, ⟨row8308 h.agree (rest t A B), row8309 h.agree (rest t A B)⟩⟩, ⟨⟨row8310 h.agree (rest t A B), row8320 h.agree (rest t A B)⟩, ⟨row8347 h.agree (rest t A B), row8348 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8407 h.agree (rest t A B), row8408 h.agree (rest t A B)⟩, ⟨row8417 h.agree (rest t A B), row8418 h.agree (rest t A B)⟩⟩, ⟨⟨row8495 h.agree (rest t A B), row8496 h.agree (rest t A B)⟩, ⟨row8501 h.agree (rest t A B), row8502 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row8518 h.agree (rest t A B), row8599 h.agree (rest t A B)⟩, ⟨row8600 h.agree (rest t A B), row8601 h.agree (rest t A B)⟩⟩, ⟨⟨row8602 h.agree (rest t A B), row8607 h.agree (rest t A B)⟩, ⟨row8612 h.agree (rest t A B), row8622 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8697 h.agree (rest t A B), row8698 h.agree (rest t A B)⟩, ⟨row8701 h.agree (rest t A B), row8703 h.agree (rest t A B)⟩⟩, ⟨⟨row8704 h.agree (rest t A B), row8709 h.agree (rest t A B)⟩, ⟨row8799 h.agree (rest t A B), row8800 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8802 h.agree (rest t A B), row8807 h.agree (rest t A B)⟩, ⟨row8813 h.agree (rest t A B), row8814 h.agree (rest t A B)⟩⟩, ⟨⟨row8943 h.agree (rest t A B), row8949 h.agree (rest t A B)⟩, ⟨row8950 h.agree (rest t A B), row8970 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8980 h.agree (rest t A B), row9045 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9046 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9049 h.agree (rest t A B)⟩⟩, ⟨⟨row9050 h.agree (rest t A B), row9055 h.agree (rest t A B)⟩, ⟨row9056 h.agree (rest t A B), row9137 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9145 h.agree (rest t A B), row9146 h.agree (rest t A B)⟩, ⟨row9261 h.agree (rest t A B), row9262 h.agree (rest t A B)⟩⟩, ⟨⟨row9265 h.agree (rest t A B), row9266 h.agree (rest t A B)⟩, ⟨row9361 h.agree (rest t A B), row9362 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9363 h.agree (rest t A B), row9453 h.agree (rest t A B)⟩, ⟨row9454 h.agree (rest t A B), row9457 h.agree (rest t A B)⟩⟩, ⟨⟨row9458 h.agree (rest t A B), row9474 h.agree (rest t A B)⟩, ⟨row9498 h.agree (rest t A B), row9547 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9548 h.agree (rest t A B), row9549 h.agree (rest t A B)⟩, ⟨row9553 h.agree (rest t A B), row9559 h.agree (rest t A B)⟩⟩, ⟨⟨row9560 h.agree (rest t A B), row9561 h.agree (rest t A B)⟩, ⟨row9562 h.agree (rest t A B), row9563 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9564 h.agree (rest t A B), row9575 h.agree (rest t A B)⟩, ⟨row9576 h.agree (rest t A B), row9701 h.agree (rest t A B)⟩⟩, ⟨⟨row9702 h.agree (rest t A B), row9703 h.agree (rest t A B)⟩, ⟨row9705 h.agree (rest t A B), row9706 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9709 h.agree (rest t A B), row9711 h.agree (rest t A B)⟩, ⟨row9712 h.agree (rest t A B), row9813 h.agree (rest t A B)⟩⟩, ⟨⟨row9814 h.agree (rest t A B), row9815 h.agree (rest t A B)⟩, ⟨row9817 h.agree (rest t A B), row9818 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9821 h.agree (rest t A B), row9827 h.agree (rest t A B)⟩, ⟨row9828 h.agree (rest t A B), row9829 h.agree (rest t A B)⟩⟩, ⟨⟨row9841 h.agree (rest t A B), row9842 h.agree (rest t A B)⟩, ⟨row9933 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9934 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row9941 h.agree (rest t A B), row9942 h.agree (rest t A B)⟩, ⟨row9943 h.agree (rest t A B), row9944 h.agree (rest t A B)⟩⟩, ⟨⟨row10025 h.agree (rest t A B), row10029 h.agree (rest t A B)⟩, ⟨row10030 h.agree (rest t A B), row10037 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10038 h.agree (rest t A B), row10115 h.agree (rest t A B)⟩, ⟨row10116 h.agree (rest t A B), row10119 h.agree (rest t A B)⟩⟩, ⟨⟨row10120 h.agree (rest t A B), row10239 h.agree (rest t A B)⟩, ⟨row10240 h.agree (rest t A B), row10241 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10242 h.agree (rest t A B), row10321 h.agree (rest t A B)⟩, ⟨row10322 h.agree (rest t A B), row10325 h.agree (rest t A B)⟩⟩, ⟨⟨row10326 h.agree (rest t A B), row10421 h.agree (rest t A B)⟩, ⟨row10422 h.agree (rest t A B), row10423 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10433 h.agree (rest t A B), row10434 h.agree (rest t A B)⟩, ⟨row10435 h.agree (rest t A B), row10436 h.agree (rest t A B)⟩⟩, ⟨⟨row10449 h.agree (rest t A B), row10547 h.agree (rest t A B)⟩, ⟨row10548 h.agree (rest t A B), row10557 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10558 h.agree (rest t A B), row10561 h.agree (rest t A B)⟩, ⟨row10675 h.agree (rest t A B), row10677 h.agree (rest t A B)⟩⟩, ⟨⟨row10678 h.agree (rest t A B), row10679 h.agree (rest t A B)⟩, ⟨row10680 h.agree (rest t A B), row10689 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10690 h.agree (rest t A B), row10699 h.agree (rest t A B)⟩, ⟨row10701 h.agree (rest t A B), row10787 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row10788 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10793 h.agree (rest t A B)⟩, ⟨row10794 h.agree (rest t A B), row10891 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row10892 h.agree (rest t A B), row11003 h.agree (rest t A B)⟩, ⟨row11004 h.agree (rest t A B), row11066 h.agree (rest t A B)⟩⟩, ⟨⟨row11072 h.agree (rest t A B), row11081 h.agree (rest t A B)⟩, ⟨row11082 h.agree (rest t A B), row11162 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11190 h.agree (rest t A B), row11211 h.agree (rest t A B)⟩, ⟨row11212 h.agree (rest t A B), row11314 h.agree (rest t A B)⟩⟩, ⟨⟨row11317 h.agree (rest t A B), row11318 h.agree (rest t A B)⟩, ⟨row11416 h.agree (rest t A B), row11422 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11437 h.agree (rest t A B), row11438 h.agree (rest t A B)⟩, ⟨row11531 h.agree (rest t A B), row11532 h.agree (rest t A B)⟩⟩, ⟨⟨row11629 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11630 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11631 h.agree (rest t A B), row11632 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11695 h.agree (rest t A B), row11696 h.agree (rest t A B)⟩, ⟨row11697 h.agree (rest t A B), row11698 h.agree (rest t A B)⟩⟩, ⟨⟨row11709 h.agree (rest t A B), row11710 h.agree (rest t A B)⟩, ⟨row11786 h.agree (rest t A B), row11787 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11788 h.agree (rest t A B), row11790 h.agree (rest t A B)⟩, ⟨row11863 h.agree (rest t A B), row11864 h.agree (rest t A B)⟩⟩, ⟨⟨row11881 h.agree (rest t A B), row11882 h.agree (rest t A B)⟩, ⟨row11991 h.agree (rest t A B), row11992 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11997 h.agree (rest t A B), row11998 h.agree (rest t A B)⟩, ⟨row12012 h.agree (rest t A B), row12095 h.agree (rest t A B)⟩⟩, ⟨⟨row12096 h.agree (rest t A B), row12191 h.agree (rest t A B)⟩, ⟨row12193 h.agree (rest t A B), row12194 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12197 h.agree (rest t A B), row12213 h.agree (rest t A B)⟩, ⟨row12214 h.agree (rest t A B), row12220 h.agree (rest t A B)⟩⟩, ⟨⟨row12339 h.agree (rest t A B), row12340 h.agree (rest t A B)⟩, ⟨row12341 h.agree (rest t A B), row12342 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12346 h.agree (rest t A B), row12449 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12450 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12451 h.agree (rest t A B)⟩⟩, ⟨⟨row12452 h.agree (rest t A B), row12453 h.agree (rest t A B)⟩, ⟨row12455 h.agree (rest t A B), row12456 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12531 h.agree (rest t A B), row12532 h.agree (rest t A B)⟩, ⟨row12533 h.agree (rest t A B), row12534 h.agree (rest t A B)⟩⟩, ⟨⟨row12537 h.agree (rest t A B), row12538 h.agree (rest t A B)⟩, ⟨row12543 h.agree (rest t A B), row12544 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12624 h.agree (rest t A B), row12625 h.agree (rest t A B)⟩, ⟨row12626 h.agree (rest t A B), row12627 h.agree (rest t A B)⟩⟩, ⟨⟨row12628 h.agree (rest t A B), row12757 h.agree (rest t A B)⟩, ⟨row12758 h.agree (rest t A B), row12763 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12764 h.agree (rest t A B), row12775 h.agree (rest t A B)⟩, ⟨row12776 h.agree (rest t A B), row12794 h.agree (rest t A B)⟩⟩, ⟨⟨row12843 h.agree (rest t A B), row12844 h.agree (rest t A B)⟩, ⟨row12845 h.agree (rest t A B), row12847 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12848 h.agree (rest t A B), row12849 h.agree (rest t A B)⟩, ⟨row12850 h.agree (rest t A B), row12851 h.agree (rest t A B)⟩⟩, ⟨⟨row12853 h.agree (rest t A B), row12854 h.agree (rest t A B)⟩, ⟨row12855 h.agree (rest t A B), row12885 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12939 h.agree (rest t A B), row12940 h.agree (rest t A B)⟩, ⟨row12941 h.agree (rest t A B), row12942 h.agree (rest t A B)⟩⟩, ⟨⟨row12965 h.agree (rest t A B), row12969 h.agree (rest t A B)⟩, ⟨row12970 h.agree (rest t A B), row12990 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13055 h.agree (rest t A B), row13057 h.agree (rest t A B)⟩, ⟨row13058 h.agree (rest t A B), row13061 h.agree (rest t A B)⟩⟩, ⟨⟨row13062 h.agree (rest t A B), row13065 h.agree (rest t A B)⟩, ⟨row13066 h.agree (rest t A B), row13067 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13073 h.agree (rest t A B), row13077 h.agree (rest t A B)⟩, ⟨row13078 h.agree (rest t A B), row13083 h.agree (rest t A B)⟩⟩, ⟨⟨row13084 h.agree (rest t A B), row13093 h.agree (rest t A B)⟩, ⟨row13211 h.agree (rest t A B), row13212 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13215 h.agree (rest t A B), row13216 h.agree (rest t A B)⟩, ⟨row13217 h.agree (rest t A B), row13218 h.agree (rest t A B)⟩⟩, ⟨⟨row13225 h.agree (rest t A B), row13284 h.agree (rest t A B)⟩, ⟨row13321 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13322 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row13323 h.agree (rest t A B), row13324 h.agree (rest t A B)⟩, ⟨row13329 h.agree (rest t A B), row13330 h.agree (rest t A B)⟩⟩, ⟨⟨row13405 h.agree (rest t A B), row13407 h.agree (rest t A B)⟩, ⟨row13408 h.agree (rest t A B), row13411 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13412 h.agree (rest t A B), row13507 h.agree (rest t A B)⟩, ⟨row13508 h.agree (rest t A B), row13509 h.agree (rest t A B)⟩⟩, ⟨⟨row13510 h.agree (rest t A B), row13511 h.agree (rest t A B)⟩, ⟨row13512 h.agree (rest t A B), row13609 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13610 h.agree (rest t A B), row13611 h.agree (rest t A B)⟩, ⟨row13612 h.agree (rest t A B), row13690 h.agree (rest t A B)⟩⟩, ⟨⟨row13691 h.agree (rest t A B), row13696 h.agree (rest t A B)⟩, ⟨row13699 h.agree (rest t A B), row13701 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13707 h.agree (rest t A B), row13708 h.agree (rest t A B)⟩, ⟨row13789 h.agree (rest t A B), row13790 h.agree (rest t A B)⟩⟩, ⟨⟨row13791 h.agree (rest t A B), row13792 h.agree (rest t A B)⟩, ⟨row13930 h.agree (rest t A B), row13937 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13941 h.agree (rest t A B), row13950 h.agree (rest t A B)⟩, ⟨row13956 h.agree (rest t A B), row13964 h.agree (rest t A B)⟩⟩, ⟨⟨row13973 h.agree (rest t A B), row14068 h.agree (rest t A B)⟩, ⟨row14071 h.agree (rest t A B), row14072 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14074 h.agree (rest t A B), row14081 h.agree (rest t A B)⟩, ⟨row14085 h.agree (rest t A B), row14165 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14166 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14168 h.agree (rest t A B)⟩, ⟨row14169 h.agree (rest t A B), row14170 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14176 h.agree (rest t A B), row14178 h.agree (rest t A B)⟩, ⟨row14238 h.agree (rest t A B), row14243 h.agree (rest t A B)⟩⟩, ⟨⟨row14244 h.agree (rest t A B), row14341 h.agree (rest t A B)⟩, ⟨row14342 h.agree (rest t A B), row14343 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14344 h.agree (rest t A B), row14358 h.agree (rest t A B)⟩, ⟨row14411 h.agree (rest t A B), row14412 h.agree (rest t A B)⟩⟩, ⟨⟨row14513 h.agree (rest t A B), row14530 h.agree (rest t A B)⟩, ⟨row14540 h.agree (rest t A B), row14564 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14637 h.agree (rest t A B), row14638 h.agree (rest t A B)⟩, ⟨row14642 h.agree (rest t A B), row14743 h.agree (rest t A B)⟩⟩, ⟨⟨row14746 h.agree (rest t A B), row14804 h.agree (rest t A B)⟩, ⟨row14861 h.agree (rest t A B), row14862 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14863 h.agree (rest t A B), row14864 h.agree (rest t A B)⟩, ⟨row14949 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14950 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14955 h.agree (rest t A B), row14956 h.agree (rest t A B)⟩, ⟨row14957 h.agree (rest t A B), row14958 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15045 h.agree (rest t A B), row15046 h.agree (rest t A B)⟩, ⟨row15047 h.agree (rest t A B), row15048 h.agree (rest t A B)⟩⟩, ⟨⟨row15131 h.agree (rest t A B), row15132 h.agree (rest t A B)⟩, ⟨row15139 h.agree (rest t A B), row15140 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15255 h.agree (rest t A B), row15256 h.agree (rest t A B)⟩, ⟨row15257 h.agree (rest t A B), row15258 h.agree (rest t A B)⟩⟩, ⟨⟨row15265 h.agree (rest t A B), row15335 h.agree (rest t A B)⟩, ⟨row15337 h.agree (rest t A B), row15345 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15350 h.agree (rest t A B), row15351 h.agree (rest t A B)⟩, ⟨row15352 h.agree (rest t A B), row15359 h.agree (rest t A B)⟩⟩, ⟨⟨row15360 h.agree (rest t A B), row15447 h.agree (rest t A B)⟩, ⟨row15448 h.agree (rest t A B), row15451 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15452 h.agree (rest t A B), row15453 h.agree (rest t A B)⟩, ⟨row15454 h.agree (rest t A B), row15575 h.agree (rest t A B)⟩⟩, ⟨⟨row15578 h.agree (rest t A B), row15580 h.agree (rest t A B)⟩, ⟨row15585 h.agree (rest t A B), row15593 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15603 h.agree (rest t A B), row15604 h.agree (rest t A B)⟩, ⟨row15701 h.agree (rest t A B), row15702 h.agree (rest t A B)⟩⟩, ⟨⟨row15707 h.agree (rest t A B), row15708 h.agree (rest t A B)⟩, ⟨row15803 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15804 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row15805 h.agree (rest t A B), row15806 h.agree (rest t A B)⟩, ⟨row15807 h.agree (rest t A B), row15808 h.agree (rest t A B)⟩⟩, ⟨⟨row15875 h.agree (rest t A B), row15876 h.agree (rest t A B)⟩, ⟨row15877 h.agree (rest t A B), row15878 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row15879 h.agree (rest t A B), row15880 h.agree (rest t A B)⟩, ⟨row15963 h.agree (rest t A B), row15964 h.agree (rest t A B)⟩⟩, ⟨⟨row15965 h.agree (rest t A B), row15971 h.agree (rest t A B)⟩, ⟨row15972 h.agree (rest t A B), row16013 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16061 h.agree (rest t A B), row16062 h.agree (rest t A B)⟩, ⟨row16065 h.agree (rest t A B), row16066 h.agree (rest t A B)⟩⟩, ⟨⟨row16075 h.agree (rest t A B), row16145 h.agree (rest t A B)⟩, ⟨row16147 h.agree (rest t A B), row16148 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16155 h.agree (rest t A B), row16156 h.agree (rest t A B)⟩, ⟨row16159 h.agree (rest t A B), row16160 h.agree (rest t A B)⟩⟩, ⟨⟨row16161 h.agree (rest t A B), row16162 h.agree (rest t A B)⟩, ⟨row16171 h.agree (rest t A B), row16237 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16238 h.agree (rest t A B), row16240 h.agree (rest t A B)⟩, ⟨row16242 h.agree (rest t A B), row16243 h.agree (rest t A B)⟩⟩, ⟨⟨row16244 h.agree (rest t A B), row16249 h.agree (rest t A B)⟩, ⟨row16251 h.agree (rest t A B), row16351 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16352 h.agree (rest t A B), row16353 h.agree (rest t A B)⟩, ⟨row16354 h.agree (rest t A B), row16356 h.agree (rest t A B)⟩⟩, ⟨⟨row16359 h.agree (rest t A B), row16360 h.agree (rest t A B)⟩, ⟨row16361 h.agree (rest t A B), row16362 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16369 h.agree (rest t A B), row16370 h.agree (rest t A B)⟩, ⟨row16377 h.agree (rest t A B), row16471 h.agree (rest t A B)⟩⟩, ⟨⟨row16472 h.agree (rest t A B), row16477 h.agree (rest t A B)⟩, ⟨row16478 h.agree (rest t A B), row16579 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row16580 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16581 h.agree (rest t A B)⟩, ⟨row16582 h.agree (rest t A B), row16583 h.agree (rest t A B)⟩⟩, ⟨⟨row16584 h.agree (rest t A B), row16587 h.agree (rest t A B)⟩, ⟨row16594 h.agree (rest t A B), row16655 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16656 h.agree (rest t A B), row16657 h.agree (rest t A B)⟩, ⟨row16658 h.agree (rest t A B), row16673 h.agree (rest t A B)⟩⟩, ⟨⟨row16759 h.agree (rest t A B), row16760 h.agree (rest t A B)⟩, ⟨row16761 h.agree (rest t A B), row16762 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16766 h.agree (rest t A B), row16783 h.agree (rest t A B)⟩, ⟨row16847 h.agree (rest t A B), row16848 h.agree (rest t A B)⟩⟩, ⟨⟨row16849 h.agree (rest t A B), row16850 h.agree (rest t A B)⟩, ⟨row16893 h.agree (rest t A B), row16953 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16954 h.agree (rest t A B), row16957 h.agree (rest t A B)⟩, ⟨row16958 h.agree (rest t A B), row16976 h.agree (rest t A B)⟩⟩, ⟨⟨row16987 h.agree (rest t A B), row17053 h.agree (rest t A B)⟩, ⟨row17054 h.agree (rest t A B), row17055 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17059 h.agree (rest t A B), row17061 h.agree (rest t A B)⟩, ⟨row17063 h.agree (rest t A B), row17064 h.agree (rest t A B)⟩⟩, ⟨⟨row17067 h.agree (rest t A B), row17068 h.agree (rest t A B)⟩, ⟨row17069 h.agree (rest t A B), row17070 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17081 h.agree (rest t A B), row17197 h.agree (rest t A B)⟩, ⟨row17198 h.agree (rest t A B), row17201 h.agree (rest t A B)⟩⟩, ⟨⟨row17203 h.agree (rest t A B), row17204 h.agree (rest t A B)⟩, ⟨row17207 h.agree (rest t A B), row17208 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17299 h.agree (rest t A B), row17300 h.agree (rest t A B)⟩, ⟨row17301 h.agree (rest t A B), row17302 h.agree (rest t A B)⟩⟩, ⟨⟨row17307 h.agree (rest t A B), row17310 h.agree (rest t A B)⟩, ⟨row17311 h.agree (rest t A B), row17312 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17327 h.agree (rest t A B), row17397 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17398 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17399 h.agree (rest t A B)⟩⟩, ⟨⟨row17400 h.agree (rest t A B), row17401 h.agree (rest t A B)⟩, ⟨row17402 h.agree (rest t A B), row17412 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17469 h.agree (rest t A B), row17470 h.agree (rest t A B)⟩, ⟨row17472 h.agree (rest t A B), row17473 h.agree (rest t A B)⟩⟩, ⟨⟨row17474 h.agree (rest t A B), row17557 h.agree (rest t A B)⟩, ⟨row17558 h.agree (rest t A B), row17559 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17560 h.agree (rest t A B), row17565 h.agree (rest t A B)⟩, ⟨row17566 h.agree (rest t A B), row17655 h.agree (rest t A B)⟩⟩, ⟨⟨row17656 h.agree (rest t A B), row17657 h.agree (rest t A B)⟩, ⟨row17658 h.agree (rest t A B), row17741 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row17742 h.agree (rest t A B), row17745 h.agree (rest t A B)⟩, ⟨row17746 h.agree (rest t A B), row17847 h.agree (rest t A B)⟩⟩, ⟨⟨row17848 h.agree (rest t A B), row17849 h.agree (rest t A B)⟩, ⟨row17854 h.agree (rest t A B), row17858 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17861 h.agree (rest t A B), row17862 h.agree (rest t A B)⟩, ⟨row17864 h.agree (rest t A B), row17875 h.agree (rest t A B)⟩⟩, ⟨⟨row17967 h.agree (rest t A B), row17968 h.agree (rest t A B)⟩, ⟨row17974 h.agree (rest t A B), row17977 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17978 h.agree (rest t A B), row18081 h.agree (rest t A B)⟩, ⟨row18083 h.agree (rest t A B), row18084 h.agree (rest t A B)⟩⟩, ⟨⟨row18085 h.agree (rest t A B), row18086 h.agree (rest t A B)⟩, ⟨row18092 h.agree (rest t A B), row18094 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18173 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18174 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18981 h.agree (rest t A B), row18982 h.agree (rest t A B)⟩⟩, ⟨⟨row19048 h.agree (rest t A B), row19053 h.agree (rest t A B)⟩, ⟨row19064 h.agree (rest t A B), row19129 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19130 h.agree (rest t A B), row19265 h.agree (rest t A B)⟩, ⟨row19266 h.agree (rest t A B), row19357 h.agree (rest t A B)⟩⟩, ⟨⟨row19358 h.agree (rest t A B), row19465 h.agree (rest t A B)⟩, ⟨row19466 h.agree (rest t A B), row19603 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19624 h.agree (rest t A B), row19753 h.agree (rest t A B)⟩, ⟨row19758 h.agree (rest t A B), row19853 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19854 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19857 h.agree (rest t A B)⟩, ⟨row19858 h.agree (rest t A B), row19922 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19925 h.agree (rest t A B), row19926 h.agree (rest t A B)⟩, ⟨row20000 h.agree (rest t A B), row20001 h.agree (rest t A B)⟩⟩, ⟨⟨row20002 h.agree (rest t A B), row20042 h.agree (rest t A B)⟩, ⟨row20107 h.agree (rest t A B), row20108 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20128 h.agree (rest t A B), row20204 h.agree (rest t A B)⟩, ⟨row20206 h.agree (rest t A B), row20207 h.agree (rest t A B)⟩⟩, ⟨⟨row20208 h.agree (rest t A B), row20221 h.agree (rest t A B)⟩, ⟨row20222 h.agree (rest t A B), row20296 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row20313 h.agree (rest t A B), row20314 h.agree (rest t A B)⟩, ⟨row20424 h.agree (rest t A B), row20428 h.agree (rest t A B)⟩⟩, ⟨⟨row20447 h.agree (rest t A B), row20449 h.agree (rest t A B)⟩, ⟨row20450 h.agree (rest t A B), row20473 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20570 h.agree (rest t A B), row20572 h.agree (rest t A B)⟩, ⟨row20575 h.agree (rest t A B), row20576 h.agree (rest t A B)⟩⟩, ⟨⟨row20593 h.agree (rest t A B), row20673 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20674 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20675 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20676 h.agree (rest t A B), row20687 h.agree (rest t A B)⟩, ⟨row20759 h.agree (rest t A B), row20760 h.agree (rest t A B)⟩⟩, ⟨⟨row20775 h.agree (rest t A B), row20841 h.agree (rest t A B)⟩, ⟨row20842 h.agree (rest t A B), row20931 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20932 h.agree (rest t A B), row20933 h.agree (rest t A B)⟩, ⟨row20934 h.agree (rest t A B), row20935 h.agree (rest t A B)⟩⟩, ⟨⟨row20936 h.agree (rest t A B), row21071 h.agree (rest t A B)⟩, ⟨row21072 h.agree (rest t A B), row21103 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21179 h.agree (rest t A B), row21180 h.agree (rest t A B)⟩, ⟨row21183 h.agree (rest t A B), row21184 h.agree (rest t A B)⟩⟩, ⟨⟨row21185 h.agree (rest t A B), row21186 h.agree (rest t A B)⟩, ⟨row21299 h.agree (rest t A B), row21304 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21305 h.agree (rest t A B), row21399 h.agree (rest t A B)⟩, ⟨row21401 h.agree (rest t A B), row21402 h.agree (rest t A B)⟩⟩, ⟨⟨row21405 h.agree (rest t A B), row21418 h.agree (rest t A B)⟩, ⟨row21421 h.agree (rest t A B), row21422 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21425 h.agree (rest t A B), row21427 h.agree (rest t A B)⟩, ⟨row21428 h.agree (rest t A B), row21563 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21564 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21565 h.agree (rest t A B)⟩, ⟨row21567 h.agree (rest t A B), row21568 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21655 h.agree (rest t A B), row21656 h.agree (rest t A B)⟩, ⟨row21717 h.agree (rest t A B), row21718 h.agree (rest t A B)⟩⟩, ⟨⟨row21817 h.agree (rest t A B), row21819 h.agree (rest t A B)⟩, ⟨row21820 h.agree (rest t A B), row21822 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row21925 h.agree (rest t A B), row21926 h.agree (rest t A B)⟩, ⟨row22048 h.agree (rest t A B), row22051 h.agree (rest t A B)⟩⟩, ⟨⟨row22052 h.agree (rest t A B), row22053 h.agree (rest t A B)⟩, ⟨row22054 h.agree (rest t A B), row22141 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22142 h.agree (rest t A B), row22147 h.agree (rest t A B)⟩, ⟨row22148 h.agree (rest t A B), row22150 h.agree (rest t A B)⟩⟩, ⟨⟨row22255 h.agree (rest t A B), row22257 h.agree (rest t A B)⟩, ⟨row22258 h.agree (rest t A B), row22261 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22276 h.agree (rest t A B), row22277 h.agree (rest t A B)⟩, ⟨row22278 h.agree (rest t A B), row22284 h.agree (rest t A B)⟩⟩, ⟨⟨row22405 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22406 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22407 h.agree (rest t A B), row22409 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22410 h.agree (rest t A B), row22411 h.agree (rest t A B)⟩, ⟨row22413 h.agree (rest t A B), row22414 h.agree (rest t A B)⟩⟩, ⟨⟨row22499 h.agree (rest t A B), row22500 h.agree (rest t A B)⟩, ⟨row22501 h.agree (rest t A B), row22502 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22526 h.agree (rest t A B), row22589 h.agree (rest t A B)⟩, ⟨row22590 h.agree (rest t A B), row22627 h.agree (rest t A B)⟩⟩, ⟨⟨row22628 h.agree (rest t A B), row22693 h.agree (rest t A B)⟩, ⟨row22694 h.agree (rest t A B), row22709 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22829 h.agree (rest t A B), row22830 h.agree (rest t A B)⟩, ⟨row22837 h.agree (rest t A B), row22905 h.agree (rest t A B)⟩⟩, ⟨⟨row22906 h.agree (rest t A B), row22907 h.agree (rest t A B)⟩, ⟨row22908 h.agree (rest t A B), row22910 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23005 h.agree (rest t A B), row23006 h.agree (rest t A B)⟩, ⟨row23014 h.agree (rest t A B), row23015 h.agree (rest t A B)⟩⟩, ⟨⟨row23017 h.agree (rest t A B), row23018 h.agree (rest t A B)⟩, ⟨row23093 h.agree (rest t A B), row23099 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23101 h.agree (rest t A B), row23102 h.agree (rest t A B)⟩, ⟨row23103 h.agree (rest t A B), row23117 h.agree (rest t A B)⟩⟩, ⟨⟨row23122 h.agree (rest t A B), row23241 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23242 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23243 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row23244 h.agree (rest t A B), row23249 h.agree (rest t A B)⟩, ⟨row23250 h.agree (rest t A B), row23327 h.agree (rest t A B)⟩⟩, ⟨⟨row23328 h.agree (rest t A B), row23346 h.agree (rest t A B)⟩, ⟨row23348 h.agree (rest t A B), row23395 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23396 h.agree (rest t A B), row23397 h.agree (rest t A B)⟩, ⟨row23398 h.agree (rest t A B), row23499 h.agree (rest t A B)⟩⟩, ⟨⟨row23500 h.agree (rest t A B), row23502 h.agree (rest t A B)⟩, ⟨row23619 h.agree (rest t A B), row23620 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23623 h.agree (rest t A B), row23624 h.agree (rest t A B)⟩, ⟨row23743 h.agree (rest t A B), row23744 h.agree (rest t A B)⟩⟩, ⟨⟨row23745 h.agree (rest t A B), row23746 h.agree (rest t A B)⟩, ⟨row23843 h.agree (rest t A B), row23844 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23845 h.agree (rest t A B), row23855 h.agree (rest t A B)⟩, ⟨row23860 h.agree (rest t A B), row23872 h.agree (rest t A B)⟩⟩, ⟨⟨row23971 h.agree (rest t A B), row23972 h.agree (rest t A B)⟩, ⟨row23973 h.agree (rest t A B), row23974 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row23984 h.agree (rest t A B), row23985 h.agree (rest t A B)⟩, ⟨row23988 h.agree (rest t A B), row24000 h.agree (rest t A B)⟩⟩, ⟨⟨row24093 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24094 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24095 h.agree (rest t A B), row24096 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24097 h.agree (rest t A B), row24098 h.agree (rest t A B)⟩, ⟨row24107 h.agree (rest t A B), row24108 h.agree (rest t A B)⟩⟩, ⟨⟨row24112 h.agree (rest t A B), row24165 h.agree (rest t A B)⟩, ⟨row24166 h.agree (rest t A B), row24169 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24170 h.agree (rest t A B), row24235 h.agree (rest t A B)⟩, ⟨row24236 h.agree (rest t A B), row24237 h.agree (rest t A B)⟩⟩, ⟨⟨row24238 h.agree (rest t A B), row24323 h.agree (rest t A B)⟩, ⟨row24324 h.agree (rest t A B), row24326 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24432 h.agree (rest t A B), row24435 h.agree (rest t A B)⟩, ⟨row24436 h.agree (rest t A B), row24533 h.agree (rest t A B)⟩⟩, ⟨⟨row24534 h.agree (rest t A B), row24536 h.agree (rest t A B)⟩, ⟨row24635 h.agree (rest t A B), row24636 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row24637 h.agree (rest t A B), row24638 h.agree (rest t A B)⟩, ⟨row24639 h.agree (rest t A B), row24645 h.agree (rest t A B)⟩⟩, ⟨⟨row24652 h.agree (rest t A B), row24661 h.agree (rest t A B)⟩, ⟨row24753 h.agree (rest t A B), row24754 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24756 h.agree (rest t A B), row24762 h.agree (rest t A B)⟩, ⟨row24763 h.agree (rest t A B), row24766 h.agree (rest t A B)⟩⟩, ⟨⟨row24877 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24878 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24879 h.agree (rest t A B), row24880 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24885 h.agree (rest t A B), row24886 h.agree (rest t A B)⟩, ⟨row24905 h.agree (rest t A B), row24906 h.agree (rest t A B)⟩⟩, ⟨⟨row24967 h.agree (rest t A B), row24968 h.agree (rest t A B)⟩, ⟨row24969 h.agree (rest t A B), row24971 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24973 h.agree (rest t A B), row24974 h.agree (rest t A B)⟩, ⟨row24979 h.agree (rest t A B), row25061 h.agree (rest t A B)⟩⟩, ⟨⟨row25062 h.agree (rest t A B), row25063 h.agree (rest t A B)⟩, ⟨row25064 h.agree (rest t A B), row25167 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25168 h.agree (rest t A B), row25171 h.agree (rest t A B)⟩, ⟨row25172 h.agree (rest t A B), row25174 h.agree (rest t A B)⟩⟩, ⟨⟨row25221 h.agree (rest t A B), row25303 h.agree (rest t A B)⟩, ⟨row25304 h.agree (rest t A B), row25305 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25306 h.agree (rest t A B), row25389 h.agree (rest t A B)⟩, ⟨row25390 h.agree (rest t A B), row25392 h.agree (rest t A B)⟩⟩, ⟨⟨row25393 h.agree (rest t A B), row25394 h.agree (rest t A B)⟩, ⟨row25483 h.agree (rest t A B), row25484 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25485 h.agree (rest t A B), row25487 h.agree (rest t A B)⟩, ⟨row25488 h.agree (rest t A B), row25491 h.agree (rest t A B)⟩⟩, ⟨⟨row25493 h.agree (rest t A B), row25495 h.agree (rest t A B)⟩, ⟨row25497 h.agree (rest t A B), row25499 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25500 h.agree (rest t A B), row25583 h.agree (rest t A B)⟩, ⟨row25584 h.agree (rest t A B), row25585 h.agree (rest t A B)⟩⟩, ⟨⟨row25586 h.agree (rest t A B), row25587 h.agree (rest t A B)⟩, ⟨row25591 h.agree (rest t A B), row25592 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row25593 h.agree (rest t A B), row25597 h.agree (rest t A B)⟩, ⟨row25705 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25706 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row25707 h.agree (rest t A B), row25708 h.agree (rest t A B)⟩, ⟨row25709 h.agree (rest t A B), row25710 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25712 h.agree (rest t A B), row25717 h.agree (rest t A B)⟩, ⟨row25720 h.agree (rest t A B), row25721 h.agree (rest t A B)⟩⟩, ⟨⟨row25722 h.agree (rest t A B), row25724 h.agree (rest t A B)⟩, ⟨row25811 h.agree (rest t A B), row25812 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25813 h.agree (rest t A B), row25817 h.agree (rest t A B)⟩, ⟨row25818 h.agree (rest t A B), row25821 h.agree (rest t A B)⟩⟩, ⟨⟨row25823 h.agree (rest t A B), row25824 h.agree (rest t A B)⟩, ⟨row25826 h.agree (rest t A B), row25827 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25828 h.agree (rest t A B), row25937 h.agree (rest t A B)⟩, ⟨row25938 h.agree (rest t A B), row25940 h.agree (rest t A B)⟩⟩, ⟨⟨row26006 h.agree (rest t A B), row26009 h.agree (rest t A B)⟩, ⟨row26010 h.agree (rest t A B), row26011 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26012 h.agree (rest t A B), row26119 h.agree (rest t A B)⟩, ⟨row26120 h.agree (rest t A B), row26121 h.agree (rest t A B)⟩⟩, ⟨⟨row26122 h.agree (rest t A B), row26209 h.agree (rest t A B)⟩, ⟨row26210 h.agree (rest t A B), row26211 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26212 h.agree (rest t A B), row26213 h.agree (rest t A B)⟩, ⟨row26214 h.agree (rest t A B), row26324 h.agree (rest t A B)⟩⟩, ⟨⟨row26325 h.agree (rest t A B), row26326 h.agree (rest t A B)⟩, ⟨row26329 h.agree (rest t A B), row26330 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26405 h.agree (rest t A B), row26406 h.agree (rest t A B)⟩, ⟨row26409 h.agree (rest t A B), row26410 h.agree (rest t A B)⟩⟩, ⟨⟨row26412 h.agree (rest t A B), row26416 h.agree (rest t A B)⟩, ⟨row26501 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26502 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨c26503 h, c26504 h⟩, ⟨c26505, c26506⟩⟩, ⟨⟨c26507, c26508⟩, ⟨c26510, c26511⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c26514, c26515 h⟩, ⟨c26516, c26517 h⟩⟩, ⟨⟨c26518, c26519 h⟩, ⟨c26520, c26521⟩⟩⟩, ⟨⟨⟨c26523, c26525⟩, ⟨c26527, c26534 h⟩⟩, ⟨⟨c26535 h, c26536⟩, ⟨c26537, c26538⟩⟩⟩⟩, ⟨⟨⟨⟨c26539, c26541⟩, ⟨c26542, c26545⟩⟩, ⟨⟨c26546 h, c26547⟩, ⟨c26549, c26550 h⟩⟩⟩, ⟨⟨⟨c26551, c26552⟩, ⟨c26554, c26556⟩⟩, ⟨⟨c26557, c26558⟩, ⟨c26560, c26562⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26564, c26565 h⟩, ⟨c26566 h, c26567⟩⟩, ⟨⟨c26568, c26570⟩, ⟨c26574, c26576⟩⟩⟩, ⟨⟨⟨c26577 h, c26578⟩, ⟨c26579 h, c26580⟩⟩, ⟨⟨c26581 h, c26582⟩, ⟨c26583, c26587⟩⟩⟩⟩, ⟨⟨⟨⟨c26591, c26593⟩, ⟨c26595, c26596 h⟩⟩, ⟨⟨c26597 h, c26598⟩, ⟨c26599, c26600⟩⟩⟩, ⟨⟨⟨c26601, c26602⟩, ⟨c26603, c26604⟩⟩, ⟨⟨c26605, c26607⟩, ⟨c26608 h, c26609⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26610 h, c26611⟩, ⟨c26612 h, c26613⟩⟩, ⟨⟨c26614, c26617⟩, ⟨c26618, c26622⟩⟩⟩, ⟨⟨⟨c26623 h, c26624⟩, ⟨c26625 h, c26626⟩⟩, ⟨⟨c26627 h, c26629 h⟩, ⟨c26631 h, c26633 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26635 h, c26636 h⟩, ⟨c26637, c26638⟩⟩, ⟨⟨c26639, c26640⟩, ⟨c26651 h, c26652⟩⟩⟩, ⟨⟨⟨c26653, c26654⟩, ⟨c26657, c26658⟩⟩, ⟨⟨c26659, c26662 h⟩, ⟨c26664 h, c26665⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26666 h, c26667 h⟩, ⟨c26668, c26671⟩⟩, ⟨⟨c26675, c26682 h⟩, ⟨c26684, c26685⟩⟩⟩, ⟨⟨⟨c26688, c26689⟩, ⟨c26690, c26692⟩⟩, ⟨⟨c26694, c26696⟩, ⟨c26697 h, c26698 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26699, c26701⟩, ⟨c26703, c26705⟩⟩, ⟨⟨c26708, c26710⟩, ⟨c26712, c26713 h⟩⟩⟩, ⟨⟨⟨c26714, c26715⟩, ⟨c26716, c26717⟩⟩, ⟨⟨c26719, c26721⟩, ⟨c26723, c26725⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c26727, c26728 h⟩, ⟨c26729 h, c26730⟩⟩, ⟨⟨c26732, c26734⟩, ⟨c26736, c26737⟩⟩⟩, ⟨⟨⟨c26744 h, c26745⟩, ⟨c26746, c26747⟩⟩, ⟨⟨c26748, c26749⟩, ⟨c26750, c26751⟩⟩⟩⟩, ⟨⟨⟨⟨c26752, c26754⟩, ⟨c26756, c26758⟩⟩, ⟨⟨c26759 h, c26760 h⟩, ⟨c26761 h, c26762 h⟩⟩⟩, ⟨⟨⟨c26766 h, c26767⟩, ⟨c26796, c26798⟩⟩, ⟨⟨c26800, c26802⟩, ⟨c26803, c26804⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26806, c26808⟩, ⟨c26811 h, c26814⟩⟩, ⟨⟨c26843, c26845⟩, ⟨c26847, c26850⟩⟩⟩, ⟨⟨⟨c26851, c26853⟩, ⟨c26855, c26858 h⟩⟩, ⟨⟨c26860 h, c26862⟩, ⟨c26864, c26866⟩⟩⟩⟩, ⟨⟨⟨⟨c26870, c26872⟩, ⟨c26874, c26877⟩⟩, ⟨⟨c26878, c26881 h⟩, ⟨c26883, c26887 h⟩⟩⟩, ⟨⟨⟨c26891, c26898⟩, ⟨c26904, c26905 h⟩⟩, ⟨⟨c26906 h, c26907 h⟩, ⟨c26908, c26909⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26911, c26913⟩, ⟨c26916, c26917⟩⟩, ⟨⟨c26919, c26921⟩, ⟨c26924, c26925⟩⟩⟩, ⟨⟨⟨c26928 h, c26930⟩, ⟨c26934 h, c26938⟩⟩, ⟨⟨c26945, c26951⟩, ⟨c26952 h, c26953 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26954 h, c26955⟩, ⟨c26988, c26996⟩⟩, ⟨⟨c26999 h, c27002⟩, ⟨c27031, c27035⟩⟩⟩, ⟨⟨⟨c27039, c27043⟩, ⟨c27046 h, c27049⟩⟩, ⟨⟨c27050, c27052⟩, ⟨c27054, c27057 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c27058 h, c27059 h⟩, ⟨c27060, c27061⟩⟩, ⟨⟨c27062, c27063⟩, ⟨c27065, c27068 h⟩⟩⟩, ⟨⟨⟨c27069 h, c27070 h⟩, ⟨c27071, c27072⟩⟩, ⟨⟨c27074, c27076⟩, ⟨c27077, c27079 h⟩⟩⟩⟩, ⟨⟨⟨⟨c27080 h, c27081 h⟩, ⟨c27082, c27083⟩⟩, ⟨⟨c27085, c27087⟩, ⟨c27088, c27090 h⟩⟩⟩, ⟨⟨⟨c27091 h, c27092 h⟩, ⟨c27096, c27104⟩⟩, ⟨⟨c27110, c27113 h⟩, ⟨c27115, c27119 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c27123, c27130⟩, ⟨c27136, c27137 h⟩⟩, ⟨⟨c27138 h, c27141⟩, ⟨c27143, c27149⟩⟩⟩, ⟨⟨c27151, c27156⟩, ⟨c27185 h, c27186 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106280
