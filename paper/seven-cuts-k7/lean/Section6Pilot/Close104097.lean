import Section6Pilot.Attach104097
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch19
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104097
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104097 Attach104097 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 739 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩
  | 740 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 1
  | 741 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 3
  | 742 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩
  | 743 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,5,1,3⟩ 5
  | 744 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,5,1,3⟩ 6
  | 745 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩
  | 746 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1
  | 747 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3
  | 748 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩
  | 749 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 5
  | 750 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 6
  | 751 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,4⟩
  | 754 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,0,2⟩
  | 756 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 6
  | 757 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩
  | 758 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 0
  | 759 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 2
  | 760 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,0,2⟩
  | 763 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩
  | 764 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1
  | 765 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5
  | 766 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩
  | 769 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩
  | 770 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1
  | 771 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5
  | 772 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩
  | 773 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,1,5⟩ 3
  | 774 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,1,5⟩ 6
  | 775 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩
  | 776 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,4,6,2⟩ 0
  | 777 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,4,6,2⟩ 4
  | 778 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,4⟩
  | 779 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,4⟩ 2
  | 780 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,4⟩ 6
  | 781 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,4,6,2⟩
  | 782 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 0
  | 783 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 4
  | 784 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩
  | 785 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,4⟩ 2
  | 786 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,4⟩ 6
  | 787 => endFull t A B {0,2,4} {1,3,5} 6 1
  | 794 => ordFull t A {0,2,4} {1,3,5} 6 3
  | 795 => ordFull t A {0,2,4} {1,3,5} 6 5
  | 796 => endFull t B A {0,2,4} {1,3,5} 6 1
  | 797 => endC1 t A {0,2,4} {1,3,5} 6 1
  | 798 => endC2 t B A {0,2,4} {1,3,5} 6 1 0
  | 799 => endC2 t B A {0,2,4} {1,3,5} 6 1 2
  | 800 => endC2 t B A {0,2,4} {1,3,5} 6 1 4
  | 801 => False
  | 802 => endC3b t B A {0,2,4} {1,3,5} 6 1
  | 803 => ordFull t B {0,2,4} {1,3,5} 6 3
  | 804 => ordFull t B {0,2,4} {1,3,5} 6 5
  | 805 => endFull t A B {1,3,5} {0,2,4} 6 0
  | 806 => endC1 t B {1,3,5} {0,2,4} 6 0
  | 807 => endC2 t A B {1,3,5} {0,2,4} 6 0 1
  | 808 => endC2 t A B {1,3,5} {0,2,4} 6 0 3
  | 809 => endC2 t A B {1,3,5} {0,2,4} 6 0 5
  | 810 => False
  | 811 => endC3b t A B {1,3,5} {0,2,4} 6 0
  | 812 => ordFull t A {1,3,5} {0,2,4} 6 2
  | 813 => ordFull t A {1,3,5} {0,2,4} 6 4
  | 814 => endFull t B A {1,3,5} {0,2,4} 6 0
  | 821 => ordFull t B {1,3,5} {0,2,4} 6 2
  | 822 => ordFull t B {1,3,5} {0,2,4} 6 4
  | 823 => ordFull t A {0,2,4} {3,5,6} 1 3
  | 824 => ordFull t A {0,2,4} {3,5,6} 1 5
  | 825 => endFull t A B {0,2,4} {3,5,6} 1 6
  | 832 => ordFull t B {0,2,4} {3,5,6} 1 3
  | 833 => ordFull t B {0,2,4} {3,5,6} 1 5
  | 834 => endFull t B A {0,2,4} {3,5,6} 1 6
  | 841 => ordFull t A {3,5,6} {0,2,4} 1 2
  | 842 => ordFull t B {3,5,6} {0,2,4} 1 2
  | 843 => ordFull t A {1,3,5} {2,4,6} 0 2
  | 844 => ordFull t A {1,3,5} {2,4,6} 0 4
  | 845 => endFull t A B {1,3,5} {2,4,6} 0 6
  | 846 => endC1 t B {1,3,5} {2,4,6} 0 6
  | 847 => endC2 t A B {1,3,5} {2,4,6} 0 6 1
  | 848 => endC2 t A B {1,3,5} {2,4,6} 0 6 3
  | 849 => endC2 t A B {1,3,5} {2,4,6} 0 6 5
  | 850 => False
  | 851 => endC3b t A B {1,3,5} {2,4,6} 0 6
  | 861 => ordFull t A {2,4,6} {1,3,5} 0 3
  | 862 => ordFull t B {2,4,6} {1,3,5} 0 3
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104097.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104097.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104097.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104097.val Selector.valuation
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

private theorem aux739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 739 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 739 (by decide)]
  rfl

private theorem aux740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 740 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 740 (by decide)]
  rfl

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,5,1,3⟩ 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,5,1,3⟩ 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 748 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 748 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,4⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,0,2⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 0 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 2 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,0,2⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

private theorem aux766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 766 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 766 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,1,5⟩ 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,1,5⟩ 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,4,6,2⟩ 0 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,4,6,2⟩ 4 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,4⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,4⟩ 2 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,4⟩ 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,4,6,2⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 0 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 4 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

private theorem aux784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 784 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩ := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 784 (by decide)]
  rfl

private theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,4⟩ 2 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

private theorem aux786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 786 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,4⟩ 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 786 (by decide)]
  rfl

private theorem aux787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 787 ↔ endFull t A B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 787 (by decide)]
  rfl

private theorem aux794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 794 ↔ ordFull t A {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 794 (by decide)]
  rfl

private theorem aux795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 795 ↔ ordFull t A {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 795 (by decide)]
  rfl

private theorem aux796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 796 ↔ endFull t B A {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 796 (by decide)]
  rfl

private theorem aux797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 797 ↔ endC1 t A {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 797 (by decide)]
  rfl

private theorem aux798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 798 ↔ endC2 t B A {0,2,4} {1,3,5} 6 1 0 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 798 (by decide)]
  rfl

private theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ endC2 t B A {0,2,4} {1,3,5} 6 1 2 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

private theorem aux800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 800 ↔ endC2 t B A {0,2,4} {1,3,5} 6 1 4 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 800 (by decide)]
  rfl

private theorem aux801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 801 ↔ False := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 801 (by decide)]
  rfl

private theorem aux802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 802 ↔ endC3b t B A {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 802 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ ordFull t B {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 804 ↔ ordFull t B {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 804 (by decide)]
  rfl

private theorem aux805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 805 ↔ endFull t A B {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 805 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ endC1 t B {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ endC2 t A B {1,3,5} {0,2,4} 6 0 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

private theorem aux808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 808 ↔ endC2 t A B {1,3,5} {0,2,4} 6 0 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 808 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ endC2 t A B {1,3,5} {0,2,4} 6 0 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 810 ↔ False := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 810 (by decide)]
  rfl

private theorem aux811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 811 ↔ endC3b t A B {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 811 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ ordFull t A {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 813 ↔ ordFull t A {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 813 (by decide)]
  rfl

private theorem aux814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 814 ↔ endFull t B A {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 814 (by decide)]
  rfl

private theorem aux821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 821 ↔ ordFull t B {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 821 (by decide)]
  rfl

private theorem aux822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 822 ↔ ordFull t B {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 822 (by decide)]
  rfl

private theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ ordFull t A {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ ordFull t A {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 825 ↔ endFull t A B {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 825 (by decide)]
  rfl

private theorem aux832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 832 ↔ ordFull t B {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 832 (by decide)]
  rfl

private theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ ordFull t B {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

private theorem aux834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 834 ↔ endFull t B A {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 834 (by decide)]
  rfl

private theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ ordFull t A {3,5,6} {0,2,4} 1 2 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

private theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ ordFull t B {3,5,6} {0,2,4} 1 2 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

private theorem aux843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 843 ↔ ordFull t A {1,3,5} {2,4,6} 0 2 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 843 (by decide)]
  rfl

private theorem aux844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 844 ↔ ordFull t A {1,3,5} {2,4,6} 0 4 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 844 (by decide)]
  rfl

private theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ endFull t A B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

private theorem aux846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 846 ↔ endC1 t B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 846 (by decide)]
  rfl

private theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ endC2 t A B {1,3,5} {2,4,6} 0 6 1 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

private theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ endC2 t A B {1,3,5} {2,4,6} 0 6 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

private theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ endC2 t A B {1,3,5} {2,4,6} 0 6 5 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

private theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ False := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

private theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ endC3b t A B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

private theorem aux861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 861 ↔ ordFull t A {2,4,6} {1,3,5} 0 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 861 (by decide)]
  rfl

private theorem aux862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 862 ↔ ordFull t B {2,4,6} {1,3,5} 0 3 := by
  unfold v Attach104097.val Selector.valuation
  rw [Membership.selector 862 (by decide)]
  rfl

private theorem c31575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 2 → ¬ v t A B 16 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 2 → ¬ v t A B 16 → ¬ v t A B 1 → ¬ v t A B 739 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux739.mpr h3)

private theorem c31577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 70 → False := by
  intro p deny
  exact deny ((litPat false 69 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c31580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat false 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 74 → False := by
  intro p deny
  exact deny ((litPat false 73 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c31586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux740.mp p).1)

private theorem c31587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 740 → ¬ v t A B 122 → ¬ v t A B 132 → ¬ v t A B 133 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 34) (fun q => TradeIndex.armTest ⟨1,3,6,5⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [122, 132, 133] (by decide +kernel) (aux740.mp p).2

private theorem c31588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux741.mp p).1)

private theorem c31589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 741 → ¬ v t A B 122 → ¬ v t A B 134 → ¬ v t A B 135 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 40) (fun q => TradeIndex.armTest ⟨1,3,6,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [122, 134, 135] (by decide +kernel) (aux741.mp p).2

private theorem c31590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 740 → ¬ v t A B 741 → ¬ v t A B 122 → False := by
  intro p n0 n1 nb
  rcases (aux739.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux740.mpr hp)
  · exact n1 (aux741.mpr hq)

private theorem c31591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 13 → ¬ v t A B 742 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux742.mpr h3)

private theorem c31592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c31599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c31601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 15 → False := by
  intro p deny
  exact deny ((litPat false 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨6,5,1,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux743.mp p).1)

private theorem c31602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 743 → ¬ v t A B 122 → ¬ v t A B 134 → ¬ v t A B 135 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 40) (fun q => TradeIndex.armTest ⟨6,5,1,3⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [122, 134, 135] (by decide +kernel) (aux743.mp p).2

private theorem c31603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨6,5,1,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux744.mp p).1)

private theorem c31604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 744 → ¬ v t A B 132 → ¬ v t A B 134 → ¬ v t A B 136 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 72) (fun q => TradeIndex.armTest ⟨6,5,1,3⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [132, 134, 136] (by decide +kernel) (aux744.mp p).2

private theorem c31605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 743 → ¬ v t A B 744 → ¬ v t A B 134 → False := by
  intro p n0 n1 nb
  rcases (aux742.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux744.mpr hp)
  · exact n0 (aux743.mpr hq)

private theorem c31606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 123 → ¬ v t A B 137 → ¬ v t A B 124 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 123 → ¬ v t A B 137 → ¬ v t A B 122 → ¬ v t A B 745 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux745.mpr h3)

private theorem c31608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux745.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 131 → False := by
  intro p deny
  exact deny ((litPat true 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux745.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux746.mp p).1)

private theorem c31619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux747.mp p).1)

private theorem c31621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 746 → ¬ v t A B 747 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux745.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux746.mpr hp)
  · exact n1 (aux747.mpr hq)

private theorem c31622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 123 → ¬ v t A B 124 → ¬ v t A B 134 → ¬ v t A B 748 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux748.mpr h3)

private theorem c31626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 150 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux748.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux748.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c31632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨6,5,1,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux749.mp p).1)

private theorem c31633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 749 → ¬ v t A B 1 → ¬ v t A B 13 → ¬ v t A B 14 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 40) (fun q => TradeIndex.armTest ⟨6,5,1,3⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 13, 14] (by decide +kernel) (aux749.mp p).2

private theorem c31634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨6,5,1,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux750.mp p).1)

private theorem c31635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 750 → ¬ v t A B 11 → ¬ v t A B 13 → ¬ v t A B 15 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 72) (fun q => TradeIndex.armTest ⟨6,5,1,3⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [11, 13, 15] (by decide +kernel) (aux750.mp p).2

private theorem c31636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 749 → ¬ v t A B 750 → ¬ v t A B 13 → False := by
  intro p n0 n1 nb
  rcases (aux748.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux750.mpr hp)
  · exact n0 (aux749.mpr hq)

private theorem c31637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 4 → ¬ v t A B 77 → ¬ v t A B 5 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 76 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 4 → ¬ v t A B 77 → ¬ v t A B 1 → ¬ v t A B 751 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 76 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux751.mpr h3)

private theorem c31640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux751.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux751.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat false 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux751.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c31644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux751.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux751.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c31653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 4 → ¬ v t A B 5 → ¬ v t A B 71 → ¬ v t A B 754 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,0,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face ⟨6,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 70 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux754.mpr h3)

private theorem c31657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat false 82 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux754.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c31658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨6,4,0,2⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux754.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux754.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat false 71 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨6,4,0,2⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux756.mp p).1)

private theorem c31668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 125 → ¬ v t A B 198 → ¬ v t A B 126 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 76 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 125 → ¬ v t A B 198 → ¬ v t A B 122 → ¬ v t A B 757 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 76 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux757.mpr h3)

private theorem c31670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨0,2,6,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 131 → False := by
  intro p deny
  exact deny ((litPat true 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c31674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨0,2,6,4⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c31679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 193 → False := by
  intro p deny
  exact deny ((litPat true 71 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux758.mp p).1)

private theorem c31680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 758 → ¬ v t A B 1 → ¬ v t A B 66 → ¬ v t A B 67 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 42 17) (fun q => TradeIndex.armTest ⟨0,2,6,4⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 66, 67] (by decide +kernel) (aux758.mp p).2

private theorem c31681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 188 → False := by
  intro p deny
  exact deny ((litPat true 66 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux759.mp p).1)

private theorem c31682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 759 → ¬ v t A B 1 → ¬ v t A B 71 → ¬ v t A B 72 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 42 20) (fun q => TradeIndex.armTest ⟨0,2,6,4⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 71, 72] (by decide +kernel) (aux759.mp p).2

private theorem c31683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 758 → ¬ v t A B 759 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux757.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux758.mpr hp)
  · exact n1 (aux759.mpr hq)

private theorem c31684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 125 → ¬ v t A B 126 → ¬ v t A B 192 → ¬ v t A B 760 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,0,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face ⟨6,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 70 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux760.mpr h3)

private theorem c31688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 204 → False := by
  intro p deny
  exact deny ((litPat true 82 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux760.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c31691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux760.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c31692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux760.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 11 → ¬ v t A B 15 → ¬ v t A B 12 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 11 → ¬ v t A B 15 → ¬ v t A B 1 → ¬ v t A B 763 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux763.mpr h3)

private theorem c31709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux763.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat false 87 [0, 1, 2, 3, 0, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux763.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c31712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux763.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat false 86 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux763.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c31718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux764.mp p).1)

private theorem c31719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 764 → ¬ v t A B 122 → ¬ v t A B 123 → ¬ v t A B 124 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 10) (fun q => TradeIndex.armTest ⟨1,5,6,3⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [122, 123, 124] (by decide +kernel) (aux764.mp p).2

private theorem c31720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux765.mp p).1)

private theorem c31721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 765 → ¬ v t A B 122 → ¬ v t A B 134 → ¬ v t A B 135 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 40) (fun q => TradeIndex.armTest ⟨1,5,6,3⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [122, 134, 135] (by decide +kernel) (aux765.mp p).2

private theorem c31722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 764 → ¬ v t A B 765 → ¬ v t A B 122 → False := by
  intro p n0 n1 nb
  rcases (aux763.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux764.mpr hp)
  · exact n1 (aux765.mpr hq)

private theorem c31723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 11 → ¬ v t A B 12 → ¬ v t A B 13 → ¬ v t A B 766 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux766.mpr h3)

private theorem c31724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 15 → False := by
  intro p deny
  exact deny ((litPat false 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.paint ⟨6,3,1,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux766.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat false 102 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux766.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 11 → False := by
  intro p deny
  exact deny ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.paint ⟨6,3,1,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux766.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat false 96 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux766.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat false 17 [0, 1, 0, 2, 3, 1, 2] (TradeIndex.paint ⟨6,3,1,5⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux766.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c31738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 132 → ¬ v t A B 136 → ¬ v t A B 133 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 132 → ¬ v t A B 136 → ¬ v t A B 122 → ¬ v t A B 769 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux769.mpr h3)

private theorem c31740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux769.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 219 → False := by
  intro p deny
  exact deny ((litPat true 97 [0, 1, 2, 3, 2, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux769.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux769.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.paint ⟨1,5,6,3⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux769.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 17 [0, 1, 0, 2, 3, 1, 2] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux769.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c31749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux770.mp p).1)

private theorem c31751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux771.mp p).1)

private theorem c31753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 770 → ¬ v t A B 771 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux769.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux770.mpr hp)
  · exact n1 (aux771.mpr hq)

private theorem c31754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 132 → ¬ v t A B 133 → ¬ v t A B 134 → ¬ v t A B 772 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux772.mpr h3)

private theorem c31755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.paint ⟨6,3,1,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux772.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 224 → False := by
  intro p deny
  exact deny ((litPat true 102 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux772.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.paint ⟨6,3,1,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux772.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 218 → False := by
  intro p deny
  exact deny ((litPat true 96 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux772.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux773.mp p).1)

private theorem c31766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux774.mp p).1)

private theorem c31768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 773 → ¬ v t A B 774 → ¬ v t A B 13 → False := by
  intro p n0 n1 nb
  rcases (aux772.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux774.mpr hp)
  · exact n0 (aux773.mpr hq)

private theorem c31777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 36 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat false 89 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((litPat false 35 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 157 → ¬ v t A B 211 → False := by
  intro p deny
  exact deny ((litPat true 89 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((litPat true 35 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 51 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat false 95 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,5⟩) h (by decide) (by decide) ((litPat false 50 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 172 → ¬ v t A B 217 → False := by
  intro p deny
  exact deny ((litPat true 95 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,5⟩) h.flip (by decide) (by decide) ((litPat true 50 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 66 → ¬ v t A B 76 → ¬ v t A B 67 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide)
    ((litPat false 65 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 75 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 66 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 66 → ¬ v t A B 76 → ¬ v t A B 1 → ¬ v t A B 775 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,4,6,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 65 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 75 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux775.mpr h3)

private theorem c31787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.paint ⟨0,4,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux775.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat false 90 [0, 1, 2, 3, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux775.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 70 → False := by
  intro p deny
  exact deny ((litPat false 69 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux775.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c31794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨0,4,6,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux775.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat false 71 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,4,6,2⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux776.mp p).1)

private theorem c31798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 5 → False := by
  intro p deny
  exact deny ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,4,6,2⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux777.mp p).1)

private theorem c31800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 776 → ¬ v t A B 777 → ¬ v t A B 122 → False := by
  intro p n0 n1 nb
  rcases (aux775.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux776.mpr hp)
  · exact n1 (aux777.mpr hq)

private theorem c31801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 66 → ¬ v t A B 67 → ¬ v t A B 71 → ¬ v t A B 778 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 65 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 66 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face ⟨6,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 70 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux778.mpr h3)

private theorem c31803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat false 109 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux778.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat false 88 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux778.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 3, 0, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux778.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c31809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux778.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.armFace ⟨6,2,0,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux779.mp p).1)

private theorem c31812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 779 → ¬ v t A B 122 → ¬ v t A B 192 → ¬ v t A B 193 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 42 20) (fun q => TradeIndex.armTest ⟨6,2,0,4⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [122, 192, 193] (by decide +kernel) (aux779.mp p).2

private theorem c31813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat false 71 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨6,2,0,4⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux780.mp p).1)

private theorem c31814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 780 → ¬ v t A B 125 → ¬ v t A B 192 → ¬ v t A B 198 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 42 80) (fun q => TradeIndex.armTest ⟨6,2,0,4⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [125, 192, 198] (by decide +kernel) (aux780.mp p).2

private theorem c31815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 779 → ¬ v t A B 780 → ¬ v t A B 192 → False := by
  intro p n0 n1 nb
  rcases (aux778.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 70 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux780.mpr hp)
  · exact n0 (aux779.mpr hq)

private theorem c31816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 187 → ¬ v t A B 197 → ¬ v t A B 188 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 65 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 75 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 66 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 187 → ¬ v t A B 197 → ¬ v t A B 122 → ¬ v t A B 781 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,4,6,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 65 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 75 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux781.mpr h3)

private theorem c31821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 191 → False := by
  intro p deny
  exact deny ((litPat true 69 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux781.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c31822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 187 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.paint ⟨0,4,6,2⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux781.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 782 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 5 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 42 5) (fun q => TradeIndex.armTest ⟨0,4,6,2⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 4, 5] (by decide +kernel) (aux782.mp p).2

private theorem c31830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 783 → ¬ v t A B 1 → ¬ v t A B 71 → ¬ v t A B 72 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 42 20) (fun q => TradeIndex.armTest ⟨0,4,6,2⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 71, 72] (by decide +kernel) (aux783.mp p).2

private theorem c31831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 782 → ¬ v t A B 783 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux781.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux782.mpr hp)
  · exact n1 (aux783.mpr hq)

private theorem c31832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 187 → ¬ v t A B 188 → ¬ v t A B 192 → ¬ v t A B 784 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 65 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 66 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face ⟨6,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 70 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux784.mpr h3)

private theorem c31834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 231 → False := by
  intro p deny
  exact deny ((litPat true 109 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux784.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 210 → False := by
  intro p deny
  exact deny ((litPat true 88 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux784.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 198 → False := by
  intro p deny
  exact deny ((litPat true 76 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.armFace ⟨6,2,0,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux785.mp p).1)

private theorem c31844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 193 → False := by
  intro p deny
  exact deny ((litPat true 71 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨6,2,0,4⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux786.mp p).1)

private theorem c31846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 785 → ¬ v t A B 786 → ¬ v t A B 71 → False := by
  intro p n0 n1 nb
  rcases (aux784.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 70 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux786.mpr hp)
  · exact n0 (aux785.mpr hq)

private theorem c31847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 1 → ¬ v t A B 12 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 11 2 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c31848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 122 → ¬ v t A B 133 → ¬ v t A B 124 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 11 2 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c31849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 1 → ¬ v t A B 67 → ¬ v t A B 5 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 66 4 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c31850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 122 → ¬ v t A B 188 → ¬ v t A B 126 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 66 4 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c31851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 13 → ¬ v t A B 16 → ¬ v t A B 15 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 12 15 14 {0,2,4} {3,5,6} 1 6 3 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 2] rfl (by decide +kernel))

private theorem c31853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 71 → ¬ v t A B 77 → ¬ v t A B 76 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 70 76 75 {1,3,5} {2,4,6} 0 6 2 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 2, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 2] rfl (by decide +kernel))

private theorem c31855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 787 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := (aux787.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := ((aux794.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 67 → False := by
  intro p deny
  have mem := ((aux794.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 66 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux794.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := ((aux795.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 67 → False := by
  intro p deny
  have mem := ((aux795.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 66 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux795.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 1 → ¬ v t A B 787 → ¬ v t A B 794 → ¬ v t A B 795 → ¬ v t A B 14 → False := by
  intro p na787 na794 na795 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na787 (aux787.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na794 (aux794.mpr hand)
    · exact na795 (aux795.mpr hand)

private theorem c31900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 1 → ¬ v t A B 787 → ¬ v t A B 794 → ¬ v t A B 795 → ¬ v t A B 12 → False := by
  intro p na787 na794 na795 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na787 (aux787.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na794 (aux794.mpr hand)
    · exact na795 (aux795.mpr hand)

private theorem c31901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 1 → ¬ v t A B 787 → ¬ v t A B 794 → ¬ v t A B 795 → ¬ v t A B 3 → False := by
  intro p na787 na794 na795 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na787 (aux787.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na794 (aux794.mpr hand)
    · exact na795 (aux795.mpr hand)

private theorem c31902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 135 → False := by
  intro p deny
  have mem := (aux796.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := aux797.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 222 → False := by
  intro p deny
  have mem := (aux798.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 100 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 798 → ¬ v t A B 13 → ¬ v t A B 100 → False := by
  intro p
  have hw := (aux798.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [13, 100] (by decide +kernel) hw

private theorem c31908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := (aux799.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 800 → ¬ v t A B 13 → ¬ v t A B 21 → False := by
  intro p
  have hw := (aux800.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 4 = Joint.decode 5 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 5 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [13, 21] (by decide +kernel) hw

private theorem c31916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 188 → False := by
  intro p; exact (aux801.mp p).elim

private theorem c31923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := ((aux802.mp p).1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 797 → ¬ v t A B 798 → ¬ v t A B 799 → ¬ v t A B 800 → ¬ v t A B 801 → ¬ v t A B 802 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux796.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux797.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux798.mpr h2)
    · exact n2b (aux799.mpr h2)
    · exact n2c (aux800.mpr h2)
  · exact n3b (aux802.mpr h3)

private theorem c31930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := (aux803.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 193 → False := by
  intro p deny
  have mem := ((aux803.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := ((aux803.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux803.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := ((aux804.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux804.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 122 → ¬ v t A B 796 → ¬ v t A B 803 → ¬ v t A B 804 → ¬ v t A B 135 → False := by
  intro p na796 na803 na804 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na796 (aux796.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na803 (aux803.mpr hand)
    · exact na804 (aux804.mpr hand)

private theorem c31947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 122 → ¬ v t A B 796 → ¬ v t A B 803 → ¬ v t A B 804 → ¬ v t A B 133 → False := by
  intro p na796 na803 na804 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na796 (aux796.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na803 (aux803.mpr hand)
    · exact na804 (aux804.mpr hand)

private theorem c31949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := (aux805.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 192 → False := by
  intro p deny
  have mem := aux806.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = {2,4,6} by decide] at mem
  exact deny ((litBoth true 70 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 807 → ¬ v t A B 192 → ¬ v t A B 220 → False := by
  intro p
  have hw := (aux807.mp p).2.2
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = Joint.decode 84 by decide,
      show ({1,3,5} : Finset V).erase 1 = Joint.decode 40 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 84 40 1)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [192, 220] (by decide +kernel) hw

private theorem c31955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := (aux808.mp p).2.1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 809 → ¬ v t A B 192 → ¬ v t A B 194 → False := by
  intro p
  have hw := (aux809.mp p).2.2
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = Joint.decode 84 by decide,
      show ({1,3,5} : Finset V).erase 5 = Joint.decode 10 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 84 10 1)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [192, 194] (by decide +kernel) hw

private theorem c31963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 12 → False := by
  intro p; exact (aux810.mp p).elim

private theorem c31970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 811 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux811.mp p).1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 806 → ¬ v t A B 807 → ¬ v t A B 808 → ¬ v t A B 809 → ¬ v t A B 810 → ¬ v t A B 811 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux805.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux806.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,5} : Finset V), d = 1 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux807.mpr h2)
    · exact n2b (aux808.mpr h2)
    · exact n2c (aux809.mpr h2)
  · exact n3b (aux811.mpr h3)

private theorem c31978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := ((aux812.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux812.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := (aux813.mp p).1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {1,3,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := ((aux813.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux813.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 1 → ¬ v t A B 805 → ¬ v t A B 812 → ¬ v t A B 813 → ¬ v t A B 72 → False := by
  intro p na805 na812 na813 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104097 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na805 (aux805.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na812 (aux812.mpr hand)
    · exact na813 (aux813.mpr hand)

private theorem c31995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 1 → ¬ v t A B 805 → ¬ v t A B 812 → ¬ v t A B 813 → ¬ v t A B 5 → False := by
  intro p na805 na812 na813 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {1,3,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104097 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na805 (aux805.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na812 (aux812.mpr hand)
    · exact na813 (aux813.mpr hand)

private theorem c31996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 193 → False := by
  intro p deny
  have mem := (aux814.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := (aux821.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 135 → False := by
  intro p deny
  have mem := ((aux821.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux821.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := ((aux821.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 822 → ¬ v t A B 135 → False := by
  intro p deny
  have mem := ((aux822.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 822 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux822.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 822 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := ((aux822.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 122 → ¬ v t A B 814 → ¬ v t A B 821 → ¬ v t A B 822 → ¬ v t A B 193 → False := by
  intro p na814 na821 na822 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104097 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na814 (aux814.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na821 (aux821.mpr hand)
    · exact na822 (aux822.mpr hand)

private theorem c32044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 100 → False := by
  intro p deny
  have mem := ((aux823.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 99 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux823.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → v t A B 2 → ¬ v t A B 111 → False := by
  intro p hd deny
  have htr : triple t A {0,2,4} (({3,5,6} : Finset V).erase 3) {1,3} := by
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide,
        show ({1,3} : Finset V) = {1,3} by decide]
    exact (litTriple false 1 (by decide) [0, 1, 0, 1, 0, 2, 2] rfl {0,2,4} {5,6} {1,3} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 110 (by decide) [0, 1, 2, 3, 4, 3, 3] rfl {3,5,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux823.mp p).2.2 htr))

private theorem c32051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := (aux824.mp p).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 100 → False := by
  intro p deny
  have mem := ((aux824.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 99 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux824.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 825 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := (aux825.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 13 → ¬ v t A B 823 → ¬ v t A B 824 → ¬ v t A B 825 → ¬ v t A B 15 → False := by
  intro p na823 na824 na825 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth false 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104097 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104097 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na825 (aux825.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104097 1 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na823 (aux823.mpr hand)
    · exact na824 (aux824.mpr hand)

private theorem c32089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 13 → ¬ v t A B 823 → ¬ v t A B 824 → ¬ v t A B 825 → ¬ v t A B 14 → False := by
  intro p na823 na824 na825 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104097 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104097 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na825 (aux825.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104097 1 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na823 (aux823.mpr hand)
    · exact na824 (aux824.mpr hand)

private theorem c32091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := ((aux832.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 99 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := ((aux832.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := ((aux833.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 99 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := ((aux833.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 834 → ¬ v t A B 135 → False := by
  intro p deny
  have mem := (aux834.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 134 → ¬ v t A B 832 → ¬ v t A B 833 → ¬ v t A B 834 → ¬ v t A B 135 → False := by
  intro p na832 na833 na834 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104097 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104097 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na834 (aux834.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104097 1 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na832 (aux832.mpr hand)
    · exact na833 (aux833.mpr hand)

private theorem c32137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 90 → False := by
  intro p deny
  have mem := (aux841.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 89 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := ((aux841.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 15 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux841.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := ((aux841.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 13 → ¬ v t A B 841 → ¬ v t A B 100 → False := by
  intro p na841 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 99 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104097 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na841 (aux841.mpr hand)

private theorem c32146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 13 → ¬ v t A B 841 → ¬ v t A B 90 → False := by
  intro p na841 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 89 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104097 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na841 (aux841.mpr hand)

private theorem c32147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 13 → ¬ v t A B 841 → ¬ v t A B 21 → False := by
  intro p na841 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104097 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na841 (aux841.mpr hand)

private theorem c32148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := (aux842.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 89 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 137 → False := by
  intro p deny
  have mem := ((aux842.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := ((aux842.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 135 → False := by
  intro p deny
  have mem := ((aux842.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 212 → False := by
  intro p deny
  have mem := ((aux842.mp p).2.1 6 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide,
      show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 90 (by decide) [0, 1, 2, 3, 0, 3, 4] rfl {3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 134 → ¬ v t A B 842 → ¬ v t A B 221 → False := by
  intro p na842 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 99 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104097 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na842 (aux842.mpr hand)

private theorem c32157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 134 → ¬ v t A B 842 → ¬ v t A B 211 → False := by
  intro p na842 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 89 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104097 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na842 (aux842.mpr hand)

private theorem c32158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 134 → ¬ v t A B 842 → ¬ v t A B 142 → False := by
  intro p na842 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104097 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104097 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na842 (aux842.mpr hand)

private theorem c32160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 99 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 98 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 99 → False := by
  intro p deny
  have mem := ((aux844.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 98 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux844.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := (aux845.mp p).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := aux846.mp p
  unfold endC1 at mem
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = {0,2,4} by decide] at mem
  exact deny ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 99 → False := by
  intro p deny
  have mem := (aux847.mp p).2.1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 98 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 848 → ¬ v t A B 122 → ¬ v t A B 132 → ¬ v t A B 133 → False := by
  intro p
  have hw := (aux848.mp p).2.2
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = Joint.decode 21 by decide,
      show ({1,3,5} : Finset V).erase 3 = Joint.decode 34 by decide,
      show ({6} : Finset V) = Joint.decode 64 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 21 34 64)
    (fun q => Joint.decode 21 ∈ q ∧ (∃ s ∈ q, Joint.decode 34 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 21).Nonempty ∧ (s ∩ Joint.decode 64).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [122, 132, 133] (by decide +kernel) hw

private theorem c32185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 849 → ¬ v t A B 122 → ¬ v t A B 123 → ¬ v t A B 124 → False := by
  intro p
  have hw := (aux849.mp p).2.2
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = Joint.decode 21 by decide,
      show ({1,3,5} : Finset V).erase 5 = Joint.decode 10 by decide,
      show ({6} : Finset V) = Joint.decode 64 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 21 10 64)
    (fun q => Joint.decode 21 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 21).Nonempty ∧ (s ∩ Joint.decode 64).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [122, 123, 124] (by decide +kernel) hw

private theorem c32191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 73 → False := by
  intro p; exact (aux850.mp p).elim

private theorem c32198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux851.mp p).1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 846 → ¬ v t A B 847 → ¬ v t A B 848 → ¬ v t A B 849 → ¬ v t A B 850 → ¬ v t A B 851 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux845.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux846.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,5} : Finset V), d = 1 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux847.mpr h2)
    · exact n2b (aux848.mpr h2)
    · exact n2c (aux849.mpr h2)
  · exact n3b (aux851.mpr h3)

private theorem c32205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 71 → ¬ v t A B 843 → ¬ v t A B 844 → ¬ v t A B 845 → ¬ v t A B 72 → False := by
  intro p na843 na844 na845 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 70 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth false 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104097 0 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104097 0 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na845 (aux845.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104097 0 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na843 (aux843.mpr hand)
    · exact na844 (aux844.mpr hand)

private theorem c32253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 861 → ¬ v t A B 96 → False := by
  intro p deny
  have mem := (aux861.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 95 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 861 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux861.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 76 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 861 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := ((aux861.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 75 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 861 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := ((aux861.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 861 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux861.mp p).2.1 6 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 97 (by decide) [0, 1, 2, 3, 2, 1, 4] rfl {2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 71 → ¬ v t A B 861 → ¬ v t A B 99 → False := by
  intro p na861 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 70 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth false 98 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na861 (aux861.mpr hand)

private theorem c32262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 71 → ¬ v t A B 861 → ¬ v t A B 96 → False := by
  intro p na861 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 70 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth false 95 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na861 (aux861.mpr hand)

private theorem c32263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 71 → ¬ v t A B 861 → ¬ v t A B 73 → False := by
  intro p na861 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 70 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth false 72 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na861 (aux861.mpr hand)

private theorem c32264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 217 → False := by
  intro p deny
  have mem := (aux862.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 95 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := ((aux862.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 76 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 197 → False := by
  intro p deny
  have mem := ((aux862.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 75 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 193 → False := by
  intro p deny
  have mem := ((aux862.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 192 → ¬ v t A B 862 → ¬ v t A B 220 → False := by
  intro p na862 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 70 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth true 98 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na862 (aux862.mpr hand)

private theorem c32273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 192 → ¬ v t A B 862 → ¬ v t A B 217 → False := by
  intro p na862 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 70 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth true 95 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na862 (aux862.mpr hand)

private theorem c32274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104097) : v t A B 192 → ¬ v t A B 862 → ¬ v t A B 194 → False := by
  intro p na862 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 70 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth true 72 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104097 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104097 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na862 (aux862.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104097 i j = true) : False := by
  have agree : Realizes G t 104097 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104097 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104097.unsat (v t A B) (show R104097.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 7 (by decide)⟩, ⟨no 8 (by decide), no 9 (by decide)⟩⟩⟩, ⟨⟨⟨no 10 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 13 (by decide)⟩⟩, ⟨⟨no 14 (by decide), no 15 (by decide)⟩, ⟨no 17 (by decide), no 18 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 22 (by decide)⟩⟩, ⟨⟨no 28 (by decide), no 65 (by decide)⟩, ⟨no 66 (by decide), no 67 (by decide)⟩⟩⟩, ⟨⟨⟨no 68 (by decide), no 69 (by decide)⟩, ⟨no 70 (by decide), no 71 (by decide)⟩⟩, ⟨⟨no 72 (by decide), no 73 (by decide)⟩, ⟨no 74 (by decide), no 75 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 76 (by decide), no 82 (by decide)⟩, ⟨no 85 (by decide), no 86 (by decide)⟩⟩, ⟨⟨no 87 (by decide), no 88 (by decide)⟩, ⟨no 89 (by decide), no 90 (by decide)⟩⟩⟩, ⟨⟨⟨no 95 (by decide), no 96 (by decide)⟩, ⟨no 97 (by decide), no 98 (by decide)⟩⟩, ⟨⟨no 99 (by decide), no 100 (by decide)⟩, ⟨no 102 (by decide), no 109 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 110 (by decide), row593 h.agree (rest t A B)⟩, ⟨row594 h.agree (rest t A B), row608 h.agree (rest t A B)⟩⟩, ⟨⟨row699 h.agree (rest t A B), row700 h.agree (rest t A B)⟩, ⟨row710 h.agree (rest t A B), row807 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row812 h.agree (rest t A B), row830 h.agree (rest t A B)⟩, ⟨row942 h.agree (rest t A B), row943 h.agree (rest t A B)⟩⟩, ⟨⟨row944 h.agree (rest t A B), row1113 h.agree (rest t A B)⟩, ⟨row1118 h.agree (rest t A B), row1124 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1241 h.agree (rest t A B), row1250 h.agree (rest t A B)⟩, ⟨row1268 h.agree (rest t A B), row1403 h.agree (rest t A B)⟩⟩, ⟨⟨row1404 h.agree (rest t A B), row1406 h.agree (rest t A B)⟩, ⟨row1498 h.agree (rest t A B), row1503 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1504 h.agree (rest t A B), row1601 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1602 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1603 h.agree (rest t A B)⟩⟩, ⟨⟨row1604 h.agree (rest t A B), row1605 h.agree (rest t A B)⟩, ⟨row1606 h.agree (rest t A B), row1608 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1617 h.agree (rest t A B), row1645 h.agree (rest t A B)⟩, ⟨row1707 h.agree (rest t A B), row1708 h.agree (rest t A B)⟩⟩, ⟨⟨row1710 h.agree (rest t A B), row1714 h.agree (rest t A B)⟩, ⟨row1715 h.agree (rest t A B), row1718 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1743 h.agree (rest t A B), row1871 h.agree (rest t A B)⟩, ⟨row1872 h.agree (rest t A B), row1873 h.agree (rest t A B)⟩⟩, ⟨⟨row1874 h.agree (rest t A B), row1977 h.agree (rest t A B)⟩, ⟨row1979 h.agree (rest t A B), row1980 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1985 h.agree (rest t A B), row1986 h.agree (rest t A B)⟩, ⟨row2011 h.agree (rest t A B), row2027 h.agree (rest t A B)⟩⟩, ⟨⟨row2031 h.agree (rest t A B), row2133 h.agree (rest t A B)⟩, ⟨row2134 h.agree (rest t A B), row2161 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2162 h.agree (rest t A B), row2203 h.agree (rest t A B)⟩, ⟨row2277 h.agree (rest t A B), row2278 h.agree (rest t A B)⟩⟩, ⟨⟨row2284 h.agree (rest t A B), row2293 h.agree (rest t A B)⟩, ⟨row2405 h.agree (rest t A B), row2406 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2408 h.agree (rest t A B), row2410 h.agree (rest t A B)⟩, ⟨row2416 h.agree (rest t A B), row2417 h.agree (rest t A B)⟩⟩, ⟨⟨row2418 h.agree (rest t A B), row2428 h.agree (rest t A B)⟩, ⟨row2521 h.agree (rest t A B), row2522 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2523 h.agree (rest t A B), row2524 h.agree (rest t A B)⟩, ⟨row2546 h.agree (rest t A B), row2549 h.agree (rest t A B)⟩⟩, ⟨⟨row2550 h.agree (rest t A B), row2629 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2630 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2631 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2632 h.agree (rest t A B), row2633 h.agree (rest t A B)⟩, ⟨row2634 h.agree (rest t A B), row2729 h.agree (rest t A B)⟩⟩, ⟨⟨row2730 h.agree (rest t A B), row2731 h.agree (rest t A B)⟩, ⟨row2732 h.agree (rest t A B), row2743 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2744 h.agree (rest t A B), row2788 h.agree (rest t A B)⟩, ⟨row2883 h.agree (rest t A B), row2884 h.agree (rest t A B)⟩⟩, ⟨⟨row2886 h.agree (rest t A B), row2887 h.agree (rest t A B)⟩, ⟨row2889 h.agree (rest t A B), row2893 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2900 h.agree (rest t A B), row2902 h.agree (rest t A B)⟩, ⟨row2927 h.agree (rest t A B), row2928 h.agree (rest t A B)⟩⟩, ⟨⟨row2988 h.agree (rest t A B), row2990 h.agree (rest t A B)⟩, ⟨row2994 h.agree (rest t A B), row2995 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2996 h.agree (rest t A B), row2998 h.agree (rest t A B)⟩, ⟨row3002 h.agree (rest t A B), row3026 h.agree (rest t A B)⟩⟩, ⟨⟨row3163 h.agree (rest t A B), row3164 h.agree (rest t A B)⟩, ⟨row3168 h.agree (rest t A B), row3178 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3180 h.agree (rest t A B), row3188 h.agree (rest t A B)⟩, ⟨row3321 h.agree (rest t A B), row3322 h.agree (rest t A B)⟩⟩, ⟨⟨row3323 h.agree (rest t A B), row3324 h.agree (rest t A B)⟩, ⟨row3354 h.agree (rest t A B), row3355 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3356 h.agree (rest t A B), row3371 h.agree (rest t A B)⟩, ⟨row3457 h.agree (rest t A B), row3458 h.agree (rest t A B)⟩⟩, ⟨⟨row3477 h.agree (rest t A B), row3478 h.agree (rest t A B)⟩, ⟨row3485 h.agree (rest t A B), row3486 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3503 h.agree (rest t A B), row3504 h.agree (rest t A B)⟩, ⟨row3567 h.agree (rest t A B), row3568 h.agree (rest t A B)⟩⟩, ⟨⟨row3572 h.agree (rest t A B), row3577 h.agree (rest t A B)⟩, ⟨row3578 h.agree (rest t A B), row3583 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3584 h.agree (rest t A B), row3669 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3670 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3671 h.agree (rest t A B)⟩⟩, ⟨⟨row3675 h.agree (rest t A B), row3676 h.agree (rest t A B)⟩, ⟨row3785 h.agree (rest t A B), row3786 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3913 h.agree (rest t A B), row3951 h.agree (rest t A B)⟩, ⟨row3954 h.agree (rest t A B), row4089 h.agree (rest t A B)⟩⟩, ⟨⟨row4091 h.agree (rest t A B), row4092 h.agree (rest t A B)⟩, ⟨row4217 h.agree (rest t A B), row4218 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4321 h.agree (rest t A B), row4335 h.agree (rest t A B)⟩, ⟨row4338 h.agree (rest t A B), row4485 h.agree (rest t A B)⟩⟩, ⟨⟨row4486 h.agree (rest t A B), row4575 h.agree (rest t A B)⟩, ⟨row4576 h.agree (rest t A B), row4649 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row4650 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4651 h.agree (rest t A B)⟩, ⟨row4652 h.agree (rest t A B), row4725 h.agree (rest t A B)⟩⟩, ⟨⟨row4726 h.agree (rest t A B), row4741 h.agree (rest t A B)⟩, ⟨row4742 h.agree (rest t A B), row4829 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4830 h.agree (rest t A B), row4832 h.agree (rest t A B)⟩, ⟨row4840 h.agree (rest t A B), row4847 h.agree (rest t A B)⟩⟩, ⟨⟨row4963 h.agree (rest t A B), row4964 h.agree (rest t A B)⟩, ⟨row4988 h.agree (rest t A B), row5082 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5089 h.agree (rest t A B), row5090 h.agree (rest t A B)⟩, ⟨row5198 h.agree (rest t A B), row5205 h.agree (rest t A B)⟩⟩, ⟨⟨row5206 h.agree (rest t A B), row5218 h.agree (rest t A B)⟩, ⟨row5225 h.agree (rest t A B), row5226 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5365 h.agree (rest t A B), row5366 h.agree (rest t A B)⟩, ⟨row5391 h.agree (rest t A B), row5392 h.agree (rest t A B)⟩⟩, ⟨⟨row5513 h.agree (rest t A B), row5514 h.agree (rest t A B)⟩, ⟨row5599 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5600 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row5601 h.agree (rest t A B), row5602 h.agree (rest t A B)⟩, ⟨row5603 h.agree (rest t A B), row5604 h.agree (rest t A B)⟩⟩, ⟨⟨row5695 h.agree (rest t A B), row5696 h.agree (rest t A B)⟩, ⟨row5699 h.agree (rest t A B), row5701 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5702 h.agree (rest t A B), row5715 h.agree (rest t A B)⟩, ⟨row5797 h.agree (rest t A B), row5798 h.agree (rest t A B)⟩⟩, ⟨⟨row5800 h.agree (rest t A B), row5809 h.agree (rest t A B)⟩, ⟨row5814 h.agree (rest t A B), row5841 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5909 h.agree (rest t A B), row5910 h.agree (rest t A B)⟩, ⟨row5911 h.agree (rest t A B), row5912 h.agree (rest t A B)⟩⟩, ⟨⟨row5941 h.agree (rest t A B), row5942 h.agree (rest t A B)⟩, ⟨row5959 h.agree (rest t A B), row5960 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6045 h.agree (rest t A B), row6046 h.agree (rest t A B)⟩, ⟨row6047 h.agree (rest t A B), row6049 h.agree (rest t A B)⟩⟩, ⟨⟨row6051 h.agree (rest t A B), row6053 h.agree (rest t A B)⟩, ⟨row6054 h.agree (rest t A B), row6069 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6070 h.agree (rest t A B), row6072 h.agree (rest t A B)⟩, ⟨row6144 h.agree (rest t A B), row6196 h.agree (rest t A B)⟩⟩, ⟨⟨row6197 h.agree (rest t A B), row6203 h.agree (rest t A B)⟩, ⟨row6204 h.agree (rest t A B), row6222 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6239 h.agree (rest t A B), row6242 h.agree (rest t A B)⟩, ⟨row6375 h.agree (rest t A B), row6376 h.agree (rest t A B)⟩⟩, ⟨⟨row6391 h.agree (rest t A B), row6392 h.agree (rest t A B)⟩, ⟨row6399 h.agree (rest t A B), row6417 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6418 h.agree (rest t A B), row6496 h.agree (rest t A B)⟩, ⟨row6497 h.agree (rest t A B), row6498 h.agree (rest t A B)⟩⟩, ⟨⟨row6499 h.agree (rest t A B), row6500 h.agree (rest t A B)⟩, ⟨row6543 h.agree (rest t A B), row6544 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6639 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6640 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6641 h.agree (rest t A B), row6642 h.agree (rest t A B)⟩⟩, ⟨⟨row6643 h.agree (rest t A B), row6644 h.agree (rest t A B)⟩, ⟨row6684 h.agree (rest t A B), row6751 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6752 h.agree (rest t A B), row6753 h.agree (rest t A B)⟩, ⟨row6754 h.agree (rest t A B), row6776 h.agree (rest t A B)⟩⟩, ⟨⟨row6778 h.agree (rest t A B), row6860 h.agree (rest t A B)⟩, ⟨row6861 h.agree (rest t A B), row6862 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6951 h.agree (rest t A B), row6952 h.agree (rest t A B)⟩, ⟨row6956 h.agree (rest t A B), row6958 h.agree (rest t A B)⟩⟩, ⟨⟨row7085 h.agree (rest t A B), row7086 h.agree (rest t A B)⟩, ⟨row7090 h.agree (rest t A B), row7230 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7245 h.agree (rest t A B), row7246 h.agree (rest t A B)⟩, ⟨row7393 h.agree (rest t A B), row7394 h.agree (rest t A B)⟩⟩, ⟨⟨row7395 h.agree (rest t A B), row7396 h.agree (rest t A B)⟩, ⟨row7397 h.agree (rest t A B), row7398 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7399 h.agree (rest t A B), row7403 h.agree (rest t A B)⟩, ⟨row7404 h.agree (rest t A B), row7413 h.agree (rest t A B)⟩⟩, ⟨⟨row7414 h.agree (rest t A B), row7415 h.agree (rest t A B)⟩, ⟨row7416 h.agree (rest t A B), row7418 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7506 h.agree (rest t A B), row7511 h.agree (rest t A B)⟩, ⟨row7512 h.agree (rest t A B), row7514 h.agree (rest t A B)⟩⟩, ⟨⟨row7515 h.agree (rest t A B), row7524 h.agree (rest t A B)⟩, ⟨row7532 h.agree (rest t A B), row7667 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row7668 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7669 h.agree (rest t A B)⟩, ⟨row7670 h.agree (rest t A B), row7743 h.agree (rest t A B)⟩⟩, ⟨⟨row7760 h.agree (rest t A B), row7867 h.agree (rest t A B)⟩, ⟨row7871 h.agree (rest t A B), row7873 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7887 h.agree (rest t A B), row7888 h.agree (rest t A B)⟩, ⟨row7981 h.agree (rest t A B), row7982 h.agree (rest t A B)⟩⟩, ⟨⟨row8089 h.agree (rest t A B), row8107 h.agree (rest t A B)⟩, ⟨row8108 h.agree (rest t A B), row8219 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8241 h.agree (rest t A B), row8242 h.agree (rest t A B)⟩, ⟨row8361 h.agree (rest t A B), row8362 h.agree (rest t A B)⟩⟩, ⟨⟨row8364 h.agree (rest t A B), row8369 h.agree (rest t A B)⟩, ⟨row8382 h.agree (rest t A B), row8388 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8531 h.agree (rest t A B), row8532 h.agree (rest t A B)⟩, ⟨row8617 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8618 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row8623 h.agree (rest t A B), row8624 h.agree (rest t A B)⟩, ⟨row8720 h.agree (rest t A B), row8722 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8727 h.agree (rest t A B), row8728 h.agree (rest t A B)⟩, ⟨row8740 h.agree (rest t A B), row8748 h.agree (rest t A B)⟩⟩, ⟨⟨row8891 h.agree (rest t A B), row8892 h.agree (rest t A B)⟩, ⟨row9034 h.agree (rest t A B), row9035 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row9036 h.agree (rest t A B), row9045 h.agree (rest t A B)⟩, ⟨row9155 h.agree (rest t A B), row9156 h.agree (rest t A B)⟩⟩, ⟨⟨row9274 h.agree (rest t A B), row9278 h.agree (rest t A B)⟩, ⟨row9279 h.agree (rest t A B), row9280 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9383 h.agree (rest t A B), row9384 h.agree (rest t A B)⟩, ⟨row9393 h.agree (rest t A B), row9394 h.agree (rest t A B)⟩⟩, ⟨⟨row9523 h.agree (rest t A B), row9524 h.agree (rest t A B)⟩, ⟨row9597 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9598 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row9599 h.agree (rest t A B), row9600 h.agree (rest t A B)⟩, ⟨row9601 h.agree (rest t A B), row9602 h.agree (rest t A B)⟩⟩, ⟨⟨row9691 h.agree (rest t A B), row9692 h.agree (rest t A B)⟩, ⟨row9695 h.agree (rest t A B), row9697 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9698 h.agree (rest t A B), row9837 h.agree (rest t A B)⟩, ⟨row9838 h.agree (rest t A B), row9840 h.agree (rest t A B)⟩⟩, ⟨⟨row9842 h.agree (rest t A B), row9852 h.agree (rest t A B)⟩, ⟨row9878 h.agree (rest t A B), row9947 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9948 h.agree (rest t A B), row9949 h.agree (rest t A B)⟩, ⟨row9950 h.agree (rest t A B), row9965 h.agree (rest t A B)⟩⟩, ⟨⟨row9966 h.agree (rest t A B), row9967 h.agree (rest t A B)⟩, ⟨row9968 h.agree (rest t A B), row10051 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10052 h.agree (rest t A B), row10053 h.agree (rest t A B)⟩, ⟨row10054 h.agree (rest t A B), row10056 h.agree (rest t A B)⟩⟩, ⟨⟨row10060 h.agree (rest t A B), row10065 h.agree (rest t A B)⟩, ⟨row10066 h.agree (rest t A B), row10092 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10158 h.agree (rest t A B), row10160 h.agree (rest t A B)⟩, ⟨row10163 h.agree (rest t A B), row10165 h.agree (rest t A B)⟩⟩, ⟨⟨row10166 h.agree (rest t A B), row10168 h.agree (rest t A B)⟩, ⟨row10170 h.agree (rest t A B), row10174 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10184 h.agree (rest t A B), row10341 h.agree (rest t A B)⟩, ⟨row10342 h.agree (rest t A B), row10353 h.agree (rest t A B)⟩⟩, ⟨⟨row10354 h.agree (rest t A B), row10414 h.agree (rest t A B)⟩, ⟨row10418 h.agree (rest t A B), row10503 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10504 h.agree (rest t A B), row10512 h.agree (rest t A B)⟩, ⟨row10527 h.agree (rest t A B), row10528 h.agree (rest t A B)⟩⟩, ⟨⟨row10653 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10654 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10655 h.agree (rest t A B), row10767 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10887 h.agree (rest t A B), row10989 h.agree (rest t A B)⟩, ⟨row11105 h.agree (rest t A B), row11265 h.agree (rest t A B)⟩⟩, ⟨⟨row11445 h.agree (rest t A B), row11581 h.agree (rest t A B)⟩, ⟨row11681 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11687 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11688 h.agree (rest t A B), row11775 h.agree (rest t A B)⟩, ⟨row11776 h.agree (rest t A B), row11782 h.agree (rest t A B)⟩⟩, ⟨⟨row11791 h.agree (rest t A B), row11905 h.agree (rest t A B)⟩, ⟨row11906 h.agree (rest t A B), row11909 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11910 h.agree (rest t A B), row12060 h.agree (rest t A B)⟩, ⟨row12065 h.agree (rest t A B), row12066 h.agree (rest t A B)⟩⟩, ⟨⟨row12084 h.agree (rest t A B), row12091 h.agree (rest t A B)⟩, ⟨row12218 h.agree (rest t A B), row12219 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12226 h.agree (rest t A B), row12327 h.agree (rest t A B)⟩, ⟨row12328 h.agree (rest t A B), row12433 h.agree (rest t A B)⟩⟩, ⟨⟨row12434 h.agree (rest t A B), row12619 h.agree (rest t A B)⟩, ⟨row12620 h.agree (rest t A B), row12705 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row12706 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12721 h.agree (rest t A B)⟩, ⟨row12801 h.agree (rest t A B), row12931 h.agree (rest t A B)⟩⟩, ⟨⟨row13039 h.agree (rest t A B), row13149 h.agree (rest t A B)⟩, ⟨row13305 h.agree (rest t A B), row13465 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13657 h.agree (rest t A B), row13729 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13731 h.agree (rest t A B), row13732 h.agree (rest t A B)⟩⟩, ⟨⟨row13736 h.agree (rest t A B), row13747 h.agree (rest t A B)⟩, ⟨row13748 h.agree (rest t A B), row13833 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13834 h.agree (rest t A B), row13966 h.agree (rest t A B)⟩, ⟨row13971 h.agree (rest t A B), row13972 h.agree (rest t A B)⟩⟩, ⟨⟨row13991 h.agree (rest t A B), row13992 h.agree (rest t A B)⟩, ⟨row14132 h.agree (rest t A B), row14133 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row14134 h.agree (rest t A B), row14279 h.agree (rest t A B)⟩, ⟨row14280 h.agree (rest t A B), row14382 h.agree (rest t A B)⟩⟩, ⟨⟨row14389 h.agree (rest t A B), row14392 h.agree (rest t A B)⟩, ⟨row14503 h.agree (rest t A B), row14504 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14653 h.agree (rest t A B), row14654 h.agree (rest t A B)⟩, ⟨row14679 h.agree (rest t A B), row14680 h.agree (rest t A B)⟩⟩, ⟨⟨row14757 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14758 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15635 h.agree (rest t A B), row15636 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15637 h.agree (rest t A B), row15638 h.agree (rest t A B)⟩, ⟨row15733 h.agree (rest t A B), row15734 h.agree (rest t A B)⟩⟩, ⟨⟨row15745 h.agree (rest t A B), row15746 h.agree (rest t A B)⟩, ⟨row15747 h.agree (rest t A B), row15754 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15875 h.agree (rest t A B), row15876 h.agree (rest t A B)⟩, ⟨row15877 h.agree (rest t A B), row15878 h.agree (rest t A B)⟩⟩, ⟨⟨row15880 h.agree (rest t A B), row15889 h.agree (rest t A B)⟩, ⟨row15892 h.agree (rest t A B), row15900 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16001 h.agree (rest t A B), row16002 h.agree (rest t A B)⟩, ⟨row16003 h.agree (rest t A B), row16004 h.agree (rest t A B)⟩⟩, ⟨⟨row16023 h.agree (rest t A B), row16095 h.agree (rest t A B)⟩, ⟨row16096 h.agree (rest t A B), row16111 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16112 h.agree (rest t A B), row16209 h.agree (rest t A B)⟩, ⟨row16210 h.agree (rest t A B), row16213 h.agree (rest t A B)⟩⟩, ⟨⟨row16214 h.agree (rest t A B), row16219 h.agree (rest t A B)⟩, ⟨row16220 h.agree (rest t A B), row16224 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16230 h.agree (rest t A B), row16361 h.agree (rest t A B)⟩, ⟨row16362 h.agree (rest t A B), row16366 h.agree (rest t A B)⟩⟩, ⟨⟨row16375 h.agree (rest t A B), row16394 h.agree (rest t A B)⟩, ⟨row16511 h.agree (rest t A B), row16512 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16513 h.agree (rest t A B), row16515 h.agree (rest t A B)⟩, ⟨row16516 h.agree (rest t A B), row16619 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16620 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16621 h.agree (rest t A B)⟩, ⟨row16622 h.agree (rest t A B), row16623 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16624 h.agree (rest t A B), row16645 h.agree (rest t A B)⟩, ⟨row16715 h.agree (rest t A B), row16716 h.agree (rest t A B)⟩⟩, ⟨⟨row16717 h.agree (rest t A B), row16718 h.agree (rest t A B)⟩, ⟨row16719 h.agree (rest t A B), row16720 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16726 h.agree (rest t A B), row16729 h.agree (rest t A B)⟩, ⟨row16741 h.agree (rest t A B), row16742 h.agree (rest t A B)⟩⟩, ⟨⟨row16746 h.agree (rest t A B), row16837 h.agree (rest t A B)⟩, ⟨row16838 h.agree (rest t A B), row16839 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16840 h.agree (rest t A B), row16983 h.agree (rest t A B)⟩, ⟨row16984 h.agree (rest t A B), row16985 h.agree (rest t A B)⟩⟩, ⟨⟨row16986 h.agree (rest t A B), row17081 h.agree (rest t A B)⟩, ⟨row17082 h.agree (rest t A B), row17095 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17096 h.agree (rest t A B), row17195 h.agree (rest t A B)⟩, ⟨row17196 h.agree (rest t A B), row17197 h.agree (rest t A B)⟩⟩, ⟨⟨row17198 h.agree (rest t A B), row17201 h.agree (rest t A B)⟩, ⟨row17206 h.agree (rest t A B), row17209 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17212 h.agree (rest t A B), row17218 h.agree (rest t A B)⟩, ⟨row17231 h.agree (rest t A B), row17345 h.agree (rest t A B)⟩⟩, ⟨⟨row17346 h.agree (rest t A B), row17351 h.agree (rest t A B)⟩, ⟨row17352 h.agree (rest t A B), row17366 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17497 h.agree (rest t A B), row17498 h.agree (rest t A B)⟩, ⟨row17499 h.agree (rest t A B), row17500 h.agree (rest t A B)⟩⟩, ⟨⟨row17605 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17606 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17608 h.agree (rest t A B), row17609 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17610 h.agree (rest t A B), row17612 h.agree (rest t A B)⟩, ⟨row17613 h.agree (rest t A B), row17619 h.agree (rest t A B)⟩⟩, ⟨⟨row17625 h.agree (rest t A B), row17737 h.agree (rest t A B)⟩, ⟨row17738 h.agree (rest t A B), row17740 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17829 h.agree (rest t A B), row17830 h.agree (rest t A B)⟩, ⟨row17832 h.agree (rest t A B), row17933 h.agree (rest t A B)⟩⟩, ⟨⟨row17934 h.agree (rest t A B), row17939 h.agree (rest t A B)⟩, ⟨row17940 h.agree (rest t A B), row17941 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row17959 h.agree (rest t A B), row18042 h.agree (rest t A B)⟩, ⟨row18043 h.agree (rest t A B), row18054 h.agree (rest t A B)⟩⟩, ⟨⟨row18065 h.agree (rest t A B), row18191 h.agree (rest t A B)⟩, ⟨row18192 h.agree (rest t A B), row18194 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18196 h.agree (rest t A B), row18351 h.agree (rest t A B)⟩, ⟨row18352 h.agree (rest t A B), row18372 h.agree (rest t A B)⟩⟩, ⟨⟨row18487 h.agree (rest t A B), row18488 h.agree (rest t A B)⟩, ⟨row18489 h.agree (rest t A B), row18491 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18498 h.agree (rest t A B), row18603 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18604 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18609 h.agree (rest t A B)⟩⟩, ⟨⟨row18610 h.agree (rest t A B), row18611 h.agree (rest t A B)⟩, ⟨row18612 h.agree (rest t A B), row18623 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18629 h.agree (rest t A B), row18630 h.agree (rest t A B)⟩, ⟨row18703 h.agree (rest t A B), row18704 h.agree (rest t A B)⟩⟩, ⟨⟨row18709 h.agree (rest t A B), row18710 h.agree (rest t A B)⟩, ⟨row18799 h.agree (rest t A B), row18800 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18801 h.agree (rest t A B), row18802 h.agree (rest t A B)⟩, ⟨row18856 h.agree (rest t A B), row18945 h.agree (rest t A B)⟩⟩, ⟨⟨row18946 h.agree (rest t A B), row18947 h.agree (rest t A B)⟩, ⟨row18948 h.agree (rest t A B), row18949 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18951 h.agree (rest t A B), row18952 h.agree (rest t A B)⟩, ⟨row18957 h.agree (rest t A B), row18958 h.agree (rest t A B)⟩⟩, ⟨⟨row19065 h.agree (rest t A B), row19066 h.agree (rest t A B)⟩, ⟨row19067 h.agree (rest t A B), row19068 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19070 h.agree (rest t A B), row19071 h.agree (rest t A B)⟩, ⟨row19099 h.agree (rest t A B), row19181 h.agree (rest t A B)⟩⟩, ⟨⟨row19182 h.agree (rest t A B), row19185 h.agree (rest t A B)⟩, ⟨row19186 h.agree (rest t A B), row19309 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19310 h.agree (rest t A B), row19337 h.agree (rest t A B)⟩, ⟨row19338 h.agree (rest t A B), row19340 h.agree (rest t A B)⟩⟩, ⟨⟨row19384 h.agree (rest t A B), row19483 h.agree (rest t A B)⟩, ⟨row19484 h.agree (rest t A B), row19485 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row19486 h.agree (rest t A B), row19489 h.agree (rest t A B)⟩, ⟨row19490 h.agree (rest t A B), row19491 h.agree (rest t A B)⟩⟩, ⟨⟨row19495 h.agree (rest t A B), row19496 h.agree (rest t A B)⟩, ⟨row19500 h.agree (rest t A B), row19519 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19621 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19622 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19627 h.agree (rest t A B), row19628 h.agree (rest t A B)⟩⟩, ⟨⟨row19639 h.agree (rest t A B), row19640 h.agree (rest t A B)⟩, ⟨row19723 h.agree (rest t A B), row19725 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19726 h.agree (rest t A B), row19728 h.agree (rest t A B)⟩, ⟨row19731 h.agree (rest t A B), row19736 h.agree (rest t A B)⟩⟩, ⟨⟨row19737 h.agree (rest t A B), row19739 h.agree (rest t A B)⟩, ⟨row19748 h.agree (rest t A B), row19757 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19843 h.agree (rest t A B), row19844 h.agree (rest t A B)⟩, ⟨row19849 h.agree (rest t A B), row19850 h.agree (rest t A B)⟩⟩, ⟨⟨row19851 h.agree (rest t A B), row19860 h.agree (rest t A B)⟩, ⟨row19979 h.agree (rest t A B), row19980 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19981 h.agree (rest t A B), row19982 h.agree (rest t A B)⟩, ⟨row20081 h.agree (rest t A B), row20082 h.agree (rest t A B)⟩⟩, ⟨⟨row20085 h.agree (rest t A B), row20086 h.agree (rest t A B)⟩, ⟨row20227 h.agree (rest t A B), row20229 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20231 h.agree (rest t A B), row20236 h.agree (rest t A B)⟩, ⟨row20240 h.agree (rest t A B), row20241 h.agree (rest t A B)⟩⟩, ⟨⟨row20254 h.agree (rest t A B), row20255 h.agree (rest t A B)⟩, ⟨row20381 h.agree (rest t A B), row20382 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20383 h.agree (rest t A B), row20384 h.agree (rest t A B)⟩, ⟨row20385 h.agree (rest t A B), row20386 h.agree (rest t A B)⟩⟩, ⟨⟨row20395 h.agree (rest t A B), row20396 h.agree (rest t A B)⟩, ⟨row20398 h.agree (rest t A B), row20406 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20543 h.agree (rest t A B), row20544 h.agree (rest t A B)⟩, ⟨row20551 h.agree (rest t A B), row20552 h.agree (rest t A B)⟩⟩, ⟨⟨row20567 h.agree (rest t A B), row20568 h.agree (rest t A B)⟩, ⟨row20651 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20652 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row20653 h.agree (rest t A B), row20657 h.agree (rest t A B)⟩, ⟨row20658 h.agree (rest t A B), row20663 h.agree (rest t A B)⟩⟩, ⟨⟨row20664 h.agree (rest t A B), row20735 h.agree (rest t A B)⟩, ⟨row20736 h.agree (rest t A B), row20737 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20738 h.agree (rest t A B), row20760 h.agree (rest t A B)⟩, ⟨row20771 h.agree (rest t A B), row20772 h.agree (rest t A B)⟩⟩, ⟨⟨row20841 h.agree (rest t A B), row20842 h.agree (rest t A B)⟩, ⟨row20843 h.agree (rest t A B), row20844 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20845 h.agree (rest t A B), row20854 h.agree (rest t A B)⟩, ⟨row20855 h.agree (rest t A B), row20856 h.agree (rest t A B)⟩⟩, ⟨⟨row20859 h.agree (rest t A B), row20971 h.agree (rest t A B)⟩, ⟨row20972 h.agree (rest t A B), row20973 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20974 h.agree (rest t A B), row20982 h.agree (rest t A B)⟩, ⟨row21103 h.agree (rest t A B), row21104 h.agree (rest t A B)⟩⟩, ⟨⟨row21105 h.agree (rest t A B), row21106 h.agree (rest t A B)⟩, ⟨row21107 h.agree (rest t A B), row21211 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21212 h.agree (rest t A B), row21213 h.agree (rest t A B)⟩, ⟨row21216 h.agree (rest t A B), row21217 h.agree (rest t A B)⟩⟩, ⟨⟨row21218 h.agree (rest t A B), row21221 h.agree (rest t A B)⟩, ⟨row21226 h.agree (rest t A B), row21343 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21344 h.agree (rest t A B), row21345 h.agree (rest t A B)⟩, ⟨row21348 h.agree (rest t A B), row21350 h.agree (rest t A B)⟩⟩, ⟨⟨row21356 h.agree (rest t A B), row21358 h.agree (rest t A B)⟩, ⟨row21359 h.agree (rest t A B), row21521 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21529 h.agree (rest t A B), row21530 h.agree (rest t A B)⟩, ⟨row21544 h.agree (rest t A B), row21549 h.agree (rest t A B)⟩⟩, ⟨⟨row21550 h.agree (rest t A B), row21576 h.agree (rest t A B)⟩, ⟨row21645 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21646 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row21647 h.agree (rest t A B), row21648 h.agree (rest t A B)⟩, ⟨row21649 h.agree (rest t A B), row21655 h.agree (rest t A B)⟩⟩, ⟨⟨row21724 h.agree (rest t A B), row21725 h.agree (rest t A B)⟩, ⟨row21726 h.agree (rest t A B), row21729 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row21735 h.agree (rest t A B), row21745 h.agree (rest t A B)⟩, ⟨row21861 h.agree (rest t A B), row21862 h.agree (rest t A B)⟩⟩, ⟨⟨row21864 h.agree (rest t A B), row21971 h.agree (rest t A B)⟩, ⟨row21972 h.agree (rest t A B), row21973 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22099 h.agree (rest t A B), row22100 h.agree (rest t A B)⟩, ⟨row22101 h.agree (rest t A B), row22177 h.agree (rest t A B)⟩⟩, ⟨⟨row22178 h.agree (rest t A B), row22179 h.agree (rest t A B)⟩, ⟨row22180 h.agree (rest t A B), row22201 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22341 h.agree (rest t A B), row22342 h.agree (rest t A B)⟩, ⟨row22344 h.agree (rest t A B), row22449 h.agree (rest t A B)⟩⟩, ⟨⟨row22450 h.agree (rest t A B), row22457 h.agree (rest t A B)⟩, ⟨row22458 h.agree (rest t A B), row22565 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row22566 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22567 h.agree (rest t A B)⟩, ⟨row22568 h.agree (rest t A B), row22571 h.agree (rest t A B)⟩⟩, ⟨⟨row22572 h.agree (rest t A B), row22578 h.agree (rest t A B)⟩, ⟨row22649 h.agree (rest t A B), row22650 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22661 h.agree (rest t A B), row22662 h.agree (rest t A B)⟩, ⟨row22756 h.agree (rest t A B), row22757 h.agree (rest t A B)⟩⟩, ⟨⟨row22758 h.agree (rest t A B), row22761 h.agree (rest t A B)⟩, ⟨row22762 h.agree (rest t A B), row22766 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22774 h.agree (rest t A B), row22780 h.agree (rest t A B)⟩, ⟨row22885 h.agree (rest t A B), row22886 h.agree (rest t A B)⟩⟩, ⟨⟨row22888 h.agree (rest t A B), row22929 h.agree (rest t A B)⟩, ⟨row23017 h.agree (rest t A B), row23018 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23019 h.agree (rest t A B), row23022 h.agree (rest t A B)⟩, ⟨row23125 h.agree (rest t A B), row23127 h.agree (rest t A B)⟩⟩, ⟨⟨row23128 h.agree (rest t A B), row23134 h.agree (rest t A B)⟩, ⟨row23138 h.agree (rest t A B), row23257 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23258 h.agree (rest t A B), row23259 h.agree (rest t A B)⟩, ⟨row23260 h.agree (rest t A B), row23262 h.agree (rest t A B)⟩⟩, ⟨⟨row23267 h.agree (rest t A B), row23268 h.agree (rest t A B)⟩, ⟨row23274 h.agree (rest t A B), row23439 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row23440 h.agree (rest t A B), row23453 h.agree (rest t A B)⟩, ⟨row23454 h.agree (rest t A B), row23464 h.agree (rest t A B)⟩⟩, ⟨⟨row23559 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23560 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23575 h.agree (rest t A B), row23576 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23577 h.agree (rest t A B), row23578 h.agree (rest t A B)⟩, ⟨row23661 h.agree (rest t A B), row23662 h.agree (rest t A B)⟩⟩, ⟨⟨row23663 h.agree (rest t A B), row23664 h.agree (rest t A B)⟩, ⟨row23665 h.agree (rest t A B), row23672 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23676 h.agree (rest t A B), row23677 h.agree (rest t A B)⟩, ⟨row23781 h.agree (rest t A B), row23782 h.agree (rest t A B)⟩⟩, ⟨⟨row23783 h.agree (rest t A B), row23784 h.agree (rest t A B)⟩, ⟨row23800 h.agree (rest t A B), row23917 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23918 h.agree (rest t A B), row23919 h.agree (rest t A B)⟩, ⟨row23920 h.agree (rest t A B), row24019 h.agree (rest t A B)⟩⟩, ⟨⟨row24020 h.agree (rest t A B), row24021 h.agree (rest t A B)⟩, ⟨row24022 h.agree (rest t A B), row24165 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24166 h.agree (rest t A B), row24167 h.agree (rest t A B)⟩, ⟨row24176 h.agree (rest t A B), row24182 h.agree (rest t A B)⟩⟩, ⟨⟨row24319 h.agree (rest t A B), row24320 h.agree (rest t A B)⟩, ⟨row24325 h.agree (rest t A B), row24327 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24328 h.agree (rest t A B), row24489 h.agree (rest t A B)⟩, ⟨row24490 h.agree (rest t A B), row24505 h.agree (rest t A B)⟩⟩, ⟨⟨row24506 h.agree (rest t A B), row24589 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24590 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24595 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24596 h.agree (rest t A B), row24607 h.agree (rest t A B)⟩, ⟨row24608 h.agree (rest t A B), row24621 h.agree (rest t A B)⟩⟩, ⟨⟨row24691 h.agree (rest t A B), row24692 h.agree (rest t A B)⟩, ⟨row24695 h.agree (rest t A B), row24696 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24785 h.agree (rest t A B), row24786 h.agree (rest t A B)⟩, ⟨row24787 h.agree (rest t A B), row24788 h.agree (rest t A B)⟩⟩, ⟨⟨row24841 h.agree (rest t A B), row24931 h.agree (rest t A B)⟩, ⟨row24932 h.agree (rest t A B), row24933 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row24936 h.agree (rest t A B), row24937 h.agree (rest t A B)⟩, ⟨row24942 h.agree (rest t A B), row25051 h.agree (rest t A B)⟩⟩, ⟨⟨row25053 h.agree (rest t A B), row25054 h.agree (rest t A B)⟩, ⟨row25056 h.agree (rest t A B), row25060 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25167 h.agree (rest t A B), row25168 h.agree (rest t A B)⟩, ⟨row25169 h.agree (rest t A B), row25171 h.agree (rest t A B)⟩⟩, ⟨⟨row25172 h.agree (rest t A B), row25303 h.agree (rest t A B)⟩, ⟨row25304 h.agree (rest t A B), row25307 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25308 h.agree (rest t A B), row25469 h.agree (rest t A B)⟩, ⟨row25470 h.agree (rest t A B), row25480 h.agree (rest t A B)⟩⟩, ⟨⟨row25483 h.agree (rest t A B), row25502 h.agree (rest t A B)⟩, ⟨row25607 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25608 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row25609 h.agree (rest t A B), row25610 h.agree (rest t A B)⟩, ⟨row25613 h.agree (rest t A B), row25614 h.agree (rest t A B)⟩⟩, ⟨⟨row25619 h.agree (rest t A B), row25620 h.agree (rest t A B)⟩, ⟨row25729 h.agree (rest t A B), row25730 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25731 h.agree (rest t A B), row25831 h.agree (rest t A B)⟩, ⟨row25832 h.agree (rest t A B), row25833 h.agree (rest t A B)⟩⟩, ⟨⟨row25935 h.agree (rest t A B), row25936 h.agree (rest t A B)⟩, ⟨row25937 h.agree (rest t A B), row25938 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26043 h.agree (rest t A B), row26044 h.agree (rest t A B)⟩, ⟨row26045 h.agree (rest t A B), row26046 h.agree (rest t A B)⟩⟩, ⟨⟨row26053 h.agree (rest t A B), row26054 h.agree (rest t A B)⟩, ⟨row26060 h.agree (rest t A B), row26193 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26194 h.agree (rest t A B), row26196 h.agree (rest t A B)⟩, ⟨row26353 h.agree (rest t A B), row26354 h.agree (rest t A B)⟩⟩, ⟨⟨row26355 h.agree (rest t A B), row26489 h.agree (rest t A B)⟩, ⟨row26490 h.agree (rest t A B), row26491 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26493 h.agree (rest t A B), row26494 h.agree (rest t A B)⟩, ⟨row26495 h.agree (rest t A B), row26605 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row26606 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26607 h.agree (rest t A B)⟩, ⟨row26608 h.agree (rest t A B), row26610 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row26687 h.agree (rest t A B), row26688 h.agree (rest t A B)⟩, ⟨row26691 h.agree (rest t A B), row26692 h.agree (rest t A B)⟩⟩, ⟨⟨row26799 h.agree (rest t A B), row26800 h.agree (rest t A B)⟩, ⟨row26910 h.agree (rest t A B), row26911 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26930 h.agree (rest t A B), row27055 h.agree (rest t A B)⟩, ⟨row27056 h.agree (rest t A B), row27133 h.agree (rest t A B)⟩⟩, ⟨⟨row27134 h.agree (rest t A B), row27135 h.agree (rest t A B)⟩, ⟨row27136 h.agree (rest t A B), row27269 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27270 h.agree (rest t A B), row27387 h.agree (rest t A B)⟩, ⟨row27388 h.agree (rest t A B), row27394 h.agree (rest t A B)⟩⟩, ⟨⟨row27398 h.agree (rest t A B), row27417 h.agree (rest t A B)⟩, ⟨row27525 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27526 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row27532 h.agree (rest t A B), row27535 h.agree (rest t A B)⟩, ⟨row27536 h.agree (rest t A B), row27629 h.agree (rest t A B)⟩⟩, ⟨⟨row27630 h.agree (rest t A B), row27635 h.agree (rest t A B)⟩, ⟨row27636 h.agree (rest t A B), row27638 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row27642 h.agree (rest t A B), row27728 h.agree (rest t A B)⟩, ⟨row27729 h.agree (rest t A B), row27737 h.agree (rest t A B)⟩⟩, ⟨⟨row27740 h.agree (rest t A B), row27851 h.agree (rest t A B)⟩, ⟨row27852 h.agree (rest t A B), row27853 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27854 h.agree (rest t A B), row27987 h.agree (rest t A B)⟩, ⟨row27988 h.agree (rest t A B), row27990 h.agree (rest t A B)⟩⟩, ⟨⟨row27992 h.agree (rest t A B), row28125 h.agree (rest t A B)⟩, ⟨row28126 h.agree (rest t A B), row28130 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row28133 h.agree (rest t A B), row28134 h.agree (rest t A B)⟩, ⟨row28242 h.agree (rest t A B), row28245 h.agree (rest t A B)⟩⟩, ⟨⟨row28246 h.agree (rest t A B), row28251 h.agree (rest t A B)⟩, ⟨row28254 h.agree (rest t A B), row28399 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28412 h.agree (rest t A B), row28415 h.agree (rest t A B)⟩, ⟨row28416 h.agree (rest t A B), row28573 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row28574 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row28575 h.agree (rest t A B)⟩, ⟨row28584 h.agree (rest t A B), row28586 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row28676 h.agree (rest t A B), row28678 h.agree (rest t A B)⟩, ⟨row28680 h.agree (rest t A B), row28681 h.agree (rest t A B)⟩⟩, ⟨⟨row28682 h.agree (rest t A B), row28688 h.agree (rest t A B)⟩, ⟨row28691 h.agree (rest t A B), row28802 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28803 h.agree (rest t A B), row28804 h.agree (rest t A B)⟩, ⟨row28816 h.agree (rest t A B), row28899 h.agree (rest t A B)⟩⟩, ⟨⟨row28900 h.agree (rest t A B), row28901 h.agree (rest t A B)⟩, ⟨row28902 h.agree (rest t A B), row28954 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29036 h.agree (rest t A B), row29037 h.agree (rest t A B)⟩, ⟨row29174 h.agree (rest t A B), row29175 h.agree (rest t A B)⟩⟩, ⟨⟨row29176 h.agree (rest t A B), row29178 h.agree (rest t A B)⟩, ⟨row29180 h.agree (rest t A B), row29184 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29186 h.agree (rest t A B), row29190 h.agree (rest t A B)⟩, ⟨row29332 h.agree (rest t A B), row29333 h.agree (rest t A B)⟩⟩, ⟨⟨row29334 h.agree (rest t A B), row29336 h.agree (rest t A B)⟩, ⟨row29338 h.agree (rest t A B), row29339 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row29447 h.agree (rest t A B), row29448 h.agree (rest t A B)⟩, ⟨row29460 h.agree (rest t A B), row29463 h.agree (rest t A B)⟩⟩, ⟨⟨row29464 h.agree (rest t A B), row29522 h.agree (rest t A B)⟩, ⟨row29621 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row29622 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row29628 h.agree (rest t A B), row29631 h.agree (rest t A B)⟩, ⟨row29632 h.agree (rest t A B), row29657 h.agree (rest t A B)⟩⟩, ⟨⟨row29721 h.agree (rest t A B), row29722 h.agree (rest t A B)⟩, ⟨row29724 h.agree (rest t A B), row29830 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29831 h.agree (rest t A B), row29832 h.agree (rest t A B)⟩, ⟨row29835 h.agree (rest t A B), row29841 h.agree (rest t A B)⟩⟩, ⟨⟨row29955 h.agree (rest t A B), row29956 h.agree (rest t A B)⟩, ⟨row30095 h.agree (rest t A B), row30096 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30097 h.agree (rest t A B), row30098 h.agree (rest t A B)⟩, ⟨row30183 h.agree (rest t A B), row30184 h.agree (rest t A B)⟩⟩, ⟨⟨row30186 h.agree (rest t A B), row30306 h.agree (rest t A B)⟩, ⟨row30307 h.agree (rest t A B), row30449 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row30450 h.agree (rest t A B), row30597 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row30598 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30599 h.agree (rest t A B)⟩⟩, ⟨⟨row30607 h.agree (rest t A B), row30608 h.agree (rest t A B)⟩, ⟨row30630 h.agree (rest t A B), row30698 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30700 h.agree (rest t A B), row30706 h.agree (rest t A B)⟩, ⟨row30707 h.agree (rest t A B), row30710 h.agree (rest t A B)⟩⟩, ⟨⟨row30712 h.agree (rest t A B), row30716 h.agree (rest t A B)⟩, ⟨row30823 h.agree (rest t A B), row30824 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30931 h.agree (rest t A B), row30932 h.agree (rest t A B)⟩, ⟨row30934 h.agree (rest t A B), row31071 h.agree (rest t A B)⟩⟩, ⟨⟨row31072 h.agree (rest t A B), row31073 h.agree (rest t A B)⟩, ⟨row31084 h.agree (rest t A B), row31160 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31161 h.agree (rest t A B), row31162 h.agree (rest t A B)⟩, ⟨row31169 h.agree (rest t A B), row31170 h.agree (rest t A B)⟩⟩, ⟨⟨row31174 h.agree (rest t A B), row31291 h.agree (rest t A B)⟩, ⟨row31292 h.agree (rest t A B), row31294 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row31422 h.agree (rest t A B), row31425 h.agree (rest t A B)⟩, ⟨row31426 h.agree (rest t A B), row31458 h.agree (rest t A B)⟩⟩, ⟨⟨row31573 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row31574 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c31575 h, c31576 h⟩⟩⟩, ⟨⟨⟨c31577, c31578⟩, ⟨c31579, c31580⟩⟩, ⟨⟨c31582, c31583⟩, ⟨c31586, c31587 h⟩⟩⟩⟩, ⟨⟨⟨⟨c31588, c31589 h⟩, ⟨c31590, c31591 h⟩⟩, ⟨⟨c31592, c31595⟩, ⟨c31598, c31599⟩⟩⟩, ⟨⟨⟨c31601, c31602 h⟩, ⟨c31603, c31604 h⟩⟩, ⟨⟨c31605, c31606 h⟩, ⟨c31607 h, c31608⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31611, c31617⟩, ⟨c31619, c31621⟩⟩, ⟨⟨c31622 h, c31626⟩, ⟨c31630, c31632⟩⟩⟩, ⟨⟨⟨c31633 h, c31634⟩, ⟨c31635 h, c31636⟩⟩, ⟨⟨c31637 h, c31638 h⟩, ⟨c31640, c31641⟩⟩⟩⟩, ⟨⟨⟨⟨c31642, c31644⟩, ⟨c31645, c31653 h⟩⟩, ⟨⟨c31657, c31658⟩, ⟨c31661, c31665⟩⟩⟩, ⟨⟨⟨c31668 h, c31669 h⟩, ⟨c31670, c31671⟩⟩, ⟨⟨c31672, c31673⟩, ⟨c31674, c31675⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31676, c31679⟩, ⟨c31680 h, c31681⟩⟩, ⟨⟨c31682 h, c31683⟩, ⟨c31684 h, c31688⟩⟩⟩, ⟨⟨⟨c31691, c31692⟩, ⟨c31707 h, c31708 h⟩⟩, ⟨⟨c31709, c31711⟩, ⟨c31712, c31715⟩⟩⟩⟩, ⟨⟨⟨⟨c31718, c31719 h⟩, ⟨c31720, c31721 h⟩⟩, ⟨⟨c31722, c31723 h⟩, ⟨c31724, c31725⟩⟩⟩, ⟨⟨⟨c31728, c31729⟩, ⟨c31731, c31738 h⟩⟩, ⟨⟨c31739 h, c31740⟩, ⟨c31741, c31743⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c31744, c31747⟩, ⟨c31749, c31751⟩⟩, ⟨⟨c31753, c31754 h⟩, ⟨c31755, c31756⟩⟩⟩, ⟨⟨⟨c31759, c31760⟩, ⟨c31764, c31766⟩⟩, ⟨⟨c31768, c31777 h⟩, ⟨c31779 h, c31781 h⟩⟩⟩⟩, ⟨⟨⟨⟨c31783 h, c31785 h⟩, ⟨c31786 h, c31787⟩⟩, ⟨⟨c31788, c31790⟩, ⟨c31794, c31796⟩⟩⟩, ⟨⟨⟨c31798, c31800⟩, ⟨c31801 h, c31803⟩⟩, ⟨⟨c31807, c31808⟩, ⟨c31809, c31811⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31812 h, c31813⟩, ⟨c31814 h, c31815⟩⟩, ⟨⟨c31816 h, c31817 h⟩, ⟨c31821, c31822⟩⟩⟩, ⟨⟨⟨c31828 h, c31830 h⟩, ⟨c31831, c31832 h⟩⟩, ⟨⟨c31834, c31838⟩, ⟨c31842, c31844⟩⟩⟩⟩, ⟨⟨⟨⟨c31846, c31847 h⟩, ⟨c31848 h, c31849 h⟩⟩, ⟨⟨c31850 h, c31851 h⟩, ⟨c31853 h, c31855⟩⟩⟩, ⟨⟨⟨c31884, c31886⟩, ⟨c31888, c31892⟩⟩, ⟨⟨c31894, c31896⟩, ⟨c31899 h, c31900 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31901 h, c31902⟩, ⟨c31903, c31904⟩⟩, ⟨⟨c31906 h, c31908⟩, ⟨c31912 h, c31916⟩⟩⟩, ⟨⟨⟨c31923, c31929⟩, ⟨c31930, c31931⟩⟩, ⟨⟨c31933, c31935⟩, ⟨c31941, c31943⟩⟩⟩⟩, ⟨⟨⟨⟨c31946 h, c31947 h⟩, ⟨c31949, c31950⟩⟩, ⟨⟨c31953 h, c31955⟩, ⟨c31959 h, c31963⟩⟩⟩, ⟨⟨⟨c31970, c31976⟩, ⟨c31978, c31980⟩⟩, ⟨⟨c31985, c31986⟩, ⟨c31988, c31993 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31995 h, c31996⟩, ⟨c32024, c32025⟩⟩, ⟨⟨c32027, c32029⟩, ⟨c32033, c32035⟩⟩⟩, ⟨⟨⟨c32037, c32040 h⟩, ⟨c32044, c32048⟩⟩, ⟨⟨c32050, c32051⟩, ⟨c32052, c32056⟩⟩⟩⟩, ⟨⟨⟨⟨c32059, c32088 h⟩, ⟨c32089 h, c32091⟩⟩, ⟨⟨c32095, c32099⟩, ⟨c32103, c32106⟩⟩⟩, ⟨⟨⟨c32136 h, c32137⟩, ⟨c32138, c32140⟩⟩, ⟨⟨c32142, c32145 h⟩, ⟨c32146 h, c32147 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c32148, c32149⟩, ⟨c32151, c32153⟩⟩, ⟨⟨c32154, c32156 h⟩, ⟨c32157 h, c32158 h⟩⟩⟩, ⟨⟨⟨c32160, c32164⟩, ⟨c32168, c32172⟩⟩, ⟨⟨c32175, c32176⟩, ⟨c32178, c32182 h⟩⟩⟩⟩, ⟨⟨⟨⟨c32185 h, c32191⟩, ⟨c32198, c32202⟩⟩, ⟨⟨c32205 h, c32253⟩, ⟨c32254, c32256⟩⟩⟩, ⟨⟨⟨c32258, c32259⟩, ⟨c32261 h, c32262 h⟩⟩, ⟨⟨c32263 h, c32264⟩, ⟨c32265, c32267⟩⟩⟩⟩⟩, ⟨⟨c32269, c32272 h⟩, ⟨c32273 h, c32274 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104097
