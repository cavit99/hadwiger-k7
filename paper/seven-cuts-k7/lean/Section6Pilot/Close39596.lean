import Section6Pilot.Attach39596
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch28
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39596
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39596 Attach39596 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 743 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,5,6⟩
  | 744 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,6⟩ 1
  | 745 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,6⟩ 3
  | 746 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,1,3⟩
  | 747 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,1,3⟩ 5
  | 748 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,1,3⟩ 6
  | 749 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,5,6⟩
  | 750 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,6⟩ 1
  | 751 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,6⟩ 3
  | 752 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,1,3⟩
  | 753 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,1,3⟩ 5
  | 754 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,1,3⟩ 6
  | 755 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,5,4⟩
  | 756 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,5,4⟩ 0
  | 757 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,5,4⟩ 2
  | 758 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,0⟩
  | 759 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 4
  | 760 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 5
  | 761 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,5,4⟩
  | 762 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,5,4⟩ 0
  | 763 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,5,4⟩ 2
  | 764 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,0⟩
  | 767 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,5,3⟩
  | 768 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,6,5,3⟩ 1
  | 769 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,6,5,3⟩ 6
  | 770 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,1,6⟩
  | 771 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 3
  | 772 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 5
  | 773 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,6,5,3⟩
  | 774 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,6,5,3⟩ 1
  | 775 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,6,5,3⟩ 6
  | 776 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,3,1,6⟩
  | 777 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 3
  | 778 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 5
  | 779 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,2,4⟩
  | 780 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 0
  | 781 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 5
  | 782 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,0⟩
  | 783 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,0⟩ 2
  | 784 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,0⟩ 4
  | 785 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,2,4⟩
  | 786 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 0
  | 787 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 5
  | 788 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,0⟩
  | 789 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,0⟩ 2
  | 790 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,0⟩ 4
  | 791 => endFull t A B {0,2,4} {1,3,6} 5 1
  | 792 => endC1 t B {0,2,4} {1,3,6} 5 1
  | 793 => endC2 t A B {0,2,4} {1,3,6} 5 1 0
  | 794 => endC2 t A B {0,2,4} {1,3,6} 5 1 2
  | 795 => endC2 t A B {0,2,4} {1,3,6} 5 1 4
  | 796 => False
  | 797 => endC3b t A B {0,2,4} {1,3,6} 5 1
  | 798 => ordFull t A {0,2,4} {1,3,6} 5 3
  | 799 => ordFull t A {0,2,4} {1,3,6} 5 6
  | 800 => endFull t B A {0,2,4} {1,3,6} 5 1
  | 801 => endC1 t A {0,2,4} {1,3,6} 5 1
  | 802 => endC2 t B A {0,2,4} {1,3,6} 5 1 0
  | 803 => endC2 t B A {0,2,4} {1,3,6} 5 1 2
  | 804 => endC2 t B A {0,2,4} {1,3,6} 5 1 4
  | 805 => False
  | 806 => endC3b t B A {0,2,4} {1,3,6} 5 1
  | 807 => ordFull t B {0,2,4} {1,3,6} 5 3
  | 808 => ordFull t B {0,2,4} {1,3,6} 5 6
  | 809 => ordFull t A {1,3,6} {0,2,4} 5 0
  | 810 => endFull t A B {1,3,6} {0,2,4} 5 2
  | 811 => endC1 t B {1,3,6} {0,2,4} 5 2
  | 812 => endC2 t A B {1,3,6} {0,2,4} 5 2 1
  | 813 => endC2 t A B {1,3,6} {0,2,4} 5 2 3
  | 814 => endC2 t A B {1,3,6} {0,2,4} 5 2 6
  | 815 => False
  | 816 => endC3b t A B {1,3,6} {0,2,4} 5 2
  | 817 => ordFull t A {1,3,6} {0,2,4} 5 4
  | 818 => ordFull t B {1,3,6} {0,2,4} 5 0
  | 819 => endFull t B A {1,3,6} {0,2,4} 5 2
  | 820 => endC1 t A {1,3,6} {0,2,4} 5 2
  | 821 => endC2 t B A {1,3,6} {0,2,4} 5 2 1
  | 822 => endC2 t B A {1,3,6} {0,2,4} 5 2 3
  | 823 => endC2 t B A {1,3,6} {0,2,4} 5 2 6
  | 824 => False
  | 825 => endC3b t B A {1,3,6} {0,2,4} 5 2
  | 826 => ordFull t B {1,3,6} {0,2,4} 5 4
  | 827 => ordFull t A {0,2,4} {3,5,6} 1 3
  | 828 => endFull t A B {0,2,4} {3,5,6} 1 5
  | 835 => ordFull t A {0,2,4} {3,5,6} 1 6
  | 836 => ordFull t B {0,2,4} {3,5,6} 1 3
  | 837 => endFull t B A {0,2,4} {3,5,6} 1 5
  | 838 => endC1 t A {0,2,4} {3,5,6} 1 5
  | 839 => endC2 t B A {0,2,4} {3,5,6} 1 5 0
  | 840 => endC2 t B A {0,2,4} {3,5,6} 1 5 2
  | 841 => endC2 t B A {0,2,4} {3,5,6} 1 5 4
  | 842 => False
  | 843 => endC3b t B A {0,2,4} {3,5,6} 1 5
  | 844 => ordFull t B {0,2,4} {3,5,6} 1 6
  | 845 => ordFull t A {3,5,6} {0,2,4} 1 0
  | 846 => ordFull t B {3,5,6} {0,2,4} 1 0
  | 847 => ordFull t A {0,4,5} {1,3,6} 2 6
  | 848 => ordFull t B {0,4,5} {1,3,6} 2 6
  | 849 => ordFull t A {1,3,6} {0,4,5} 2 0
  | 850 => ordFull t A {1,3,6} {0,4,5} 2 4
  | 851 => endFull t A B {1,3,6} {0,4,5} 2 5
  | 858 => ordFull t B {1,3,6} {0,4,5} 2 0
  | 859 => ordFull t B {1,3,6} {0,4,5} 2 4
  | 860 => endFull t B A {1,3,6} {0,4,5} 2 5
  | 861 => endC1 t A {1,3,6} {0,4,5} 2 5
  | 862 => endC2 t B A {1,3,6} {0,4,5} 2 5 1
  | 863 => endC2 t B A {1,3,6} {0,4,5} 2 5 3
  | 864 => endC2 t B A {1,3,6} {0,4,5} 2 5 6
  | 865 => False
  | 866 => endC3b t B A {1,3,6} {0,4,5} 2 5
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39596.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach39596.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach39596.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach39596.val Selector.valuation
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

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,5,6⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,6⟩ 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,6⟩ 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,1,3⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,1,3⟩ 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 748 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,1,3⟩ 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 748 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,5,6⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,6⟩ 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,6⟩ 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,1,3⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,1,3⟩ 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,1,3⟩ 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,5,4⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,5,4⟩ 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,5,4⟩ 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,0⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,5,4⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,5,4⟩ 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,5,4⟩ 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,0⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,5,3⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 768 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,6,5,3⟩ 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 768 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,6,5,3⟩ 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,1,6⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,6,5,3⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,6,5,3⟩ 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,6,5,3⟩ 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,3,1,6⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,2,4⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,0⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,0⟩ 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

private theorem aux784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 784 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,0⟩ 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 784 (by decide)]
  rfl

private theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,2,4⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

private theorem aux786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 786 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 786 (by decide)]
  rfl

private theorem aux787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 787 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 787 (by decide)]
  rfl

private theorem aux788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 788 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,0⟩ := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 788 (by decide)]
  rfl

private theorem aux789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 789 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,0⟩ 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 789 (by decide)]
  rfl

private theorem aux790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 790 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,0⟩ 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 790 (by decide)]
  rfl

private theorem aux791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 791 ↔ endFull t A B {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 791 (by decide)]
  rfl

private theorem aux792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 792 ↔ endC1 t B {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 792 (by decide)]
  rfl

private theorem aux793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 793 ↔ endC2 t A B {0,2,4} {1,3,6} 5 1 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 793 (by decide)]
  rfl

private theorem aux794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 794 ↔ endC2 t A B {0,2,4} {1,3,6} 5 1 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 794 (by decide)]
  rfl

private theorem aux795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 795 ↔ endC2 t A B {0,2,4} {1,3,6} 5 1 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 795 (by decide)]
  rfl

private theorem aux796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 796 ↔ False := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 796 (by decide)]
  rfl

private theorem aux797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 797 ↔ endC3b t A B {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 797 (by decide)]
  rfl

private theorem aux798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 798 ↔ ordFull t A {0,2,4} {1,3,6} 5 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 798 (by decide)]
  rfl

private theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ ordFull t A {0,2,4} {1,3,6} 5 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

private theorem aux800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 800 ↔ endFull t B A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 800 (by decide)]
  rfl

private theorem aux801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 801 ↔ endC1 t A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 801 (by decide)]
  rfl

private theorem aux802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 802 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 802 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 804 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 804 (by decide)]
  rfl

private theorem aux805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 805 ↔ False := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 805 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ endC3b t B A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ ordFull t B {0,2,4} {1,3,6} 5 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

private theorem aux808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 808 ↔ ordFull t B {0,2,4} {1,3,6} 5 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 808 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ ordFull t A {1,3,6} {0,2,4} 5 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 810 ↔ endFull t A B {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 810 (by decide)]
  rfl

private theorem aux811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 811 ↔ endC1 t B {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 811 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ endC2 t A B {1,3,6} {0,2,4} 5 2 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 813 ↔ endC2 t A B {1,3,6} {0,2,4} 5 2 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 813 (by decide)]
  rfl

private theorem aux814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 814 ↔ endC2 t A B {1,3,6} {0,2,4} 5 2 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 814 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ False := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 816 ↔ endC3b t A B {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 816 (by decide)]
  rfl

private theorem aux817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 817 ↔ ordFull t A {1,3,6} {0,2,4} 5 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 817 (by decide)]
  rfl

private theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ ordFull t B {1,3,6} {0,2,4} 5 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

private theorem aux819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 819 ↔ endFull t B A {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 819 (by decide)]
  rfl

private theorem aux820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 820 ↔ endC1 t A {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 820 (by decide)]
  rfl

private theorem aux821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 821 ↔ endC2 t B A {1,3,6} {0,2,4} 5 2 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 821 (by decide)]
  rfl

private theorem aux822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 822 ↔ endC2 t B A {1,3,6} {0,2,4} 5 2 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 822 (by decide)]
  rfl

private theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ endC2 t B A {1,3,6} {0,2,4} 5 2 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ False := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 825 ↔ endC3b t B A {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 825 (by decide)]
  rfl

private theorem aux826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 826 ↔ ordFull t B {1,3,6} {0,2,4} 5 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 826 (by decide)]
  rfl

private theorem aux827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 827 ↔ ordFull t A {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 827 (by decide)]
  rfl

private theorem aux828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 828 ↔ endFull t A B {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 828 (by decide)]
  rfl

private theorem aux835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 835 ↔ ordFull t A {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 835 (by decide)]
  rfl

private theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ ordFull t B {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

private theorem aux837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 837 ↔ endFull t B A {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 837 (by decide)]
  rfl

private theorem aux838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 838 ↔ endC1 t A {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 838 (by decide)]
  rfl

private theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ endC2 t B A {0,2,4} {3,5,6} 1 5 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

private theorem aux840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 840 ↔ endC2 t B A {0,2,4} {3,5,6} 1 5 2 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 840 (by decide)]
  rfl

private theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ endC2 t B A {0,2,4} {3,5,6} 1 5 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

private theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ False := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

private theorem aux843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 843 ↔ endC3b t B A {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 843 (by decide)]
  rfl

private theorem aux844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 844 ↔ ordFull t B {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 844 (by decide)]
  rfl

private theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ ordFull t A {3,5,6} {0,2,4} 1 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

private theorem aux846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 846 ↔ ordFull t B {3,5,6} {0,2,4} 1 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 846 (by decide)]
  rfl

private theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ ordFull t A {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

private theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ ordFull t B {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

private theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ ordFull t A {1,3,6} {0,4,5} 2 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

private theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ ordFull t A {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

private theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ endFull t A B {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

private theorem aux858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 858 ↔ ordFull t B {1,3,6} {0,4,5} 2 0 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 858 (by decide)]
  rfl

private theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ ordFull t B {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

private theorem aux860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 860 ↔ endFull t B A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 860 (by decide)]
  rfl

private theorem aux861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 861 ↔ endC1 t A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 861 (by decide)]
  rfl

private theorem aux862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 862 ↔ endC2 t B A {1,3,6} {0,4,5} 2 5 1 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 862 (by decide)]
  rfl

private theorem aux863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 863 ↔ endC2 t B A {1,3,6} {0,4,5} 2 5 3 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 863 (by decide)]
  rfl

private theorem aux864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 864 ↔ endC2 t B A {1,3,6} {0,4,5} 2 5 6 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 864 (by decide)]
  rfl

private theorem aux865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 865 ↔ False := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 865 (by decide)]
  rfl

private theorem aux866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 866 ↔ endC3b t B A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach39596.val Selector.valuation
  rw [Membership.selector 866 (by decide)]
  rfl

private theorem c30885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 2 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat false 96 [0, 1, 2, 3, 2, 3, 3] (TradeIndex.face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((litPat false 1 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 125 → ¬ v t A B 220 → False := by
  intro p deny
  exact deny ((litPat true 96 [0, 1, 2, 3, 2, 3, 3] (TradeIndex.face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((litPat true 1 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 22 → ¬ v t A B 36 → ¬ v t A B 23 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide)
    ((litPat false 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 22 → ¬ v t A B 36 → ¬ v t A B 21 → ¬ v t A B 743 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,5,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux743.mpr h3)

private theorem c30891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,5,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨1,3,5,6⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux744.mp p).1)

private theorem c30901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 744 → ¬ v t A B 144 → ¬ v t A B 154 → ¬ v t A B 157 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 66) (fun q => TradeIndex.armTest ⟨1,3,5,6⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [144, 154, 157] (by decide +kernel) (aux744.mp p).2

private theorem c30902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.armFace ⟨1,3,5,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux745.mp p).1)

private theorem c30903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 745 → ¬ v t A B 144 → ¬ v t A B 155 → ¬ v t A B 158 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 72) (fun q => TradeIndex.armTest ⟨1,3,5,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [144, 155, 158] (by decide +kernel) (aux745.mp p).2

private theorem c30904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 744 → ¬ v t A B 745 → ¬ v t A B 144 → False := by
  intro p n0 n1 nb
  rcases (aux743.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux744.mpr hp)
  · exact n1 (aux745.mpr hq)

private theorem c30905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 22 → ¬ v t A B 23 → ¬ v t A B 32 → ¬ v t A B 746 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,1,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨5,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 31 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux746.mpr h3)

private theorem c30906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat false 88 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨5,6,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c30916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 747 → ¬ v t A B 154 → ¬ v t A B 155 → ¬ v t A B 156 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 40) (fun q => TradeIndex.armTest ⟨5,6,1,3⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [154, 155, 156] (by decide +kernel) (aux747.mp p).2

private theorem c30918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 748 → ¬ v t A B 144 → ¬ v t A B 155 → ¬ v t A B 158 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 72) (fun q => TradeIndex.armTest ⟨5,6,1,3⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [144, 155, 158] (by decide +kernel) (aux748.mp p).2

private theorem c30919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 747 → ¬ v t A B 748 → ¬ v t A B 155 → False := by
  intro p n0 n1 nb
  rcases (aux746.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 31 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux747.mpr hp)
  · exact n1 (aux748.mpr hq)

private theorem c30920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 145 → ¬ v t A B 159 → ¬ v t A B 146 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 145 → ¬ v t A B 159 → ¬ v t A B 144 → ¬ v t A B 749 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux749.mpr h3)

private theorem c30922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,5,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 187 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 180 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨1,3,5,6⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux750.mp p).1)

private theorem c30932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 750 → ¬ v t A B 21 → ¬ v t A B 31 → ¬ v t A B 34 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 66) (fun q => TradeIndex.armTest ⟨1,3,5,6⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 31, 34] (by decide +kernel) (aux750.mp p).2

private theorem c30933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.armFace ⟨1,3,5,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux751.mp p).1)

private theorem c30934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 751 → ¬ v t A B 21 → ¬ v t A B 32 → ¬ v t A B 35 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 72) (fun q => TradeIndex.armTest ⟨1,3,5,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 32, 35] (by decide +kernel) (aux751.mp p).2

private theorem c30935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 750 → ¬ v t A B 751 → ¬ v t A B 21 → False := by
  intro p n0 n1 nb
  rcases (aux749.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux750.mpr hp)
  · exact n1 (aux751.mpr hq)

private theorem c30936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 145 → ¬ v t A B 146 → ¬ v t A B 155 → ¬ v t A B 752 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,1,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨5,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 31 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux752.mpr h3)

private theorem c30937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 212 → False := by
  intro p deny
  exact deny ((litPat true 88 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨5,6,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 172 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.paint ⟨5,6,1,3⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c30942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 186 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 179 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c30946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨5,6,1,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux753.mp p).1)

private theorem c30947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 753 → ¬ v t A B 31 → ¬ v t A B 32 → ¬ v t A B 33 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 40) (fun q => TradeIndex.armTest ⟨5,6,1,3⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [31, 32, 33] (by decide +kernel) (aux753.mp p).2

private theorem c30948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨5,6,1,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux754.mp p).1)

private theorem c30949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 754 → ¬ v t A B 21 → ¬ v t A B 32 → ¬ v t A B 35 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 72) (fun q => TradeIndex.armTest ⟨5,6,1,3⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 32, 35] (by decide +kernel) (aux754.mp p).2

private theorem c30950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 753 → ¬ v t A B 754 → ¬ v t A B 32 → False := by
  intro p n0 n1 nb
  rcases (aux752.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 31 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux753.mpr hp)
  · exact n1 (aux754.mpr hq)

private theorem c30951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 24 → ¬ v t A B 69 → ¬ v t A B 27 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide)
    ((litPat false 23 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 68 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 26 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 24 → ¬ v t A B 69 → ¬ v t A B 21 → ¬ v t A B 755 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,5,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 23 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 68 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux755.mpr h3)

private theorem c30953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨2,0,5,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨2,0,5,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨2,0,5,4⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c30958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 0, 2, 3, 3, 1] (TradeIndex.paint ⟨2,0,5,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c30962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat false 60 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,0,5,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux756.mp p).1)

private theorem c30964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨2,0,5,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux757.mp p).1)

private theorem c30966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 756 → ¬ v t A B 757 → ¬ v t A B 144 → False := by
  intro p n0 n1 nb
  rcases (aux755.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux757.mpr hp)
  · exact n0 (aux756.mpr hq)

private theorem c30967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 24 → ¬ v t A B 27 → ¬ v t A B 51 → ¬ v t A B 758 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 23 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 26 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 50 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux758.mpr h3)

private theorem c30968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.paint ⟨5,4,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux758.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat false 113 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨5,4,2,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux758.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 0, 2, 3, 3, 1] (TradeIndex.paint ⟨5,4,2,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux758.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c30978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 759 → ¬ v t A B 144 → ¬ v t A B 174 → ¬ v t A B 177 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 74 17) (fun q => TradeIndex.armTest ⟨5,4,2,0⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [144, 174, 177] (by decide +kernel) (aux759.mp p).2

private theorem c30980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 760 → ¬ v t A B 174 → ¬ v t A B 181 → ¬ v t A B 188 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 74 33) (fun q => TradeIndex.armTest ⟨5,4,2,0⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [174, 181, 188] (by decide +kernel) (aux760.mp p).2

private theorem c30981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 759 → ¬ v t A B 760 → ¬ v t A B 174 → False := by
  intro p n0 n1 nb
  rcases (aux758.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 50 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux760.mpr hp)
  · exact n0 (aux759.mpr hq)

private theorem c30982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 147 → ¬ v t A B 192 → ¬ v t A B 150 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 23 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 68 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 26 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 147 → ¬ v t A B 192 → ¬ v t A B 144 → ¬ v t A B 761 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,5,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 23 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 68 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux761.mpr h3)

private theorem c30984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 150 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨2,0,5,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 170 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨2,0,5,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨2,0,5,4⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c30988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨2,0,5,4⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c30989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 166 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 165 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 0, 2, 3, 3, 1] (TradeIndex.paint ⟨2,0,5,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c30993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 60 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,0,5,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux762.mp p).1)

private theorem c30994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 762 → ¬ v t A B 21 → ¬ v t A B 51 → ¬ v t A B 54 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 17) (fun q => TradeIndex.armTest ⟨2,0,5,4⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 51, 54] (by decide +kernel) (aux762.mp p).2

private theorem c30995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 177 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨2,0,5,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux763.mp p).1)

private theorem c30996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 763 → ¬ v t A B 21 → ¬ v t A B 58 → ¬ v t A B 61 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 20) (fun q => TradeIndex.armTest ⟨2,0,5,4⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 58, 61] (by decide +kernel) (aux763.mp p).2

private theorem c30997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 762 → ¬ v t A B 763 → ¬ v t A B 21 → False := by
  intro p n0 n1 nb
  rcases (aux761.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux763.mpr hp)
  · exact n0 (aux762.mpr hq)

private theorem c30998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 147 → ¬ v t A B 150 → ¬ v t A B 174 → ¬ v t A B 764 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 23 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 26 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 50 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux764.mpr h3)

private theorem c30999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 192 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.paint ⟨5,4,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux764.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 237 → False := by
  intro p deny
  exact deny ((litPat true 113 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨5,4,2,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux764.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 165 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 0, 2, 3, 3, 1] (TradeIndex.paint ⟨5,4,2,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux764.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c31021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 31 → ¬ v t A B 33 → ¬ v t A B 34 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,3,5⟩) h (by decide) (by decide)
    ((litPat false 30 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 32 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 33 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 31 → ¬ v t A B 33 → ¬ v t A B 21 → ¬ v t A B 767 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,5,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 32 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,5,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux767.mpr h3)

private theorem c31023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat false 98 [0, 1, 2, 3, 2, 4, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c31026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat false 94 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat false 81 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c31032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨1,6,5,3⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux768.mp p).1)

private theorem c31033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 768 → ¬ v t A B 144 → ¬ v t A B 145 → ¬ v t A B 146 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 10) (fun q => TradeIndex.armTest ⟨1,6,5,3⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [144, 145, 146] (by decide +kernel) (aux768.mp p).2

private theorem c31034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,6,5,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux769.mp p).1)

private theorem c31035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 769 → ¬ v t A B 144 → ¬ v t A B 155 → ¬ v t A B 158 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 72) (fun q => TradeIndex.armTest ⟨1,6,5,3⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [144, 155, 158] (by decide +kernel) (aux769.mp p).2

private theorem c31036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 768 → ¬ v t A B 769 → ¬ v t A B 144 → False := by
  intro p n0 n1 nb
  rcases (aux767.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux768.mpr hp)
  · exact n1 (aux769.mpr hq)

private theorem c31037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 31 → ¬ v t A B 34 → ¬ v t A B 32 → ¬ v t A B 770 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,3,1,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 33 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 31 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux770.mpr h3)

private theorem c31038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.paint ⟨5,3,1,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux770.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 31 → False := by
  intro p deny
  exact deny ((litPat false 30 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.paint ⟨5,3,1,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux770.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat false 94 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨5,3,1,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux770.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 0, 2, 3, 2, 1] (TradeIndex.paint ⟨5,3,1,6⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux770.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c31047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨5,3,1,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux771.mp p).1)

private theorem c31049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨5,3,1,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux772.mp p).1)

private theorem c31051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 771 → ¬ v t A B 772 → ¬ v t A B 155 → False := by
  intro p n0 n1 nb
  rcases (aux770.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 31 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux772.mpr hp)
  · exact n0 (aux771.mpr hq)

private theorem c31052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 154 → ¬ v t A B 156 → ¬ v t A B 157 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 30 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 32 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 33 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 154 → ¬ v t A B 156 → ¬ v t A B 144 → ¬ v t A B 773 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,5,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 32 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,5,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux773.mpr h3)

private theorem c31054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 222 → False := by
  intro p deny
  exact deny ((litPat true 98 [0, 1, 2, 3, 2, 4, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 209 → False := by
  intro p deny
  exact deny ((litPat true 85 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c31057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 205 → False := by
  intro p deny
  exact deny ((litPat true 81 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c31061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 161 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 0, 2, 3, 2, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c31063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨1,6,5,3⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux774.mp p).1)

private theorem c31065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,6,5,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux775.mp p).1)

private theorem c31067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 774 → ¬ v t A B 775 → ¬ v t A B 21 → False := by
  intro p n0 n1 nb
  rcases (aux773.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux774.mpr hp)
  · exact n1 (aux775.mpr hq)

private theorem c31068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 154 → ¬ v t A B 157 → ¬ v t A B 155 → ¬ v t A B 776 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,3,1,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 33 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 31 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux776.mpr h3)

private theorem c31069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.paint ⟨5,3,1,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 154 → False := by
  intro p deny
  exact deny ((litPat true 30 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.paint ⟨5,3,1,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 218 → False := by
  intro p deny
  exact deny ((litPat true 94 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨5,3,1,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 161 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 0, 2, 3, 2, 1] (TradeIndex.paint ⟨5,3,1,6⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c31078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨5,3,1,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux777.mp p).1)

private theorem c31079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 777 → ¬ v t A B 21 → ¬ v t A B 32 → ¬ v t A B 35 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 72) (fun q => TradeIndex.armTest ⟨5,3,1,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 32, 35] (by decide +kernel) (aux777.mp p).2

private theorem c31080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨5,3,1,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux778.mp p).1)

private theorem c31081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 778 → ¬ v t A B 22 → ¬ v t A B 32 → ¬ v t A B 36 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 96) (fun q => TradeIndex.armTest ⟨5,3,1,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [22, 32, 36] (by decide +kernel) (aux778.mp p).2

private theorem c31082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 777 → ¬ v t A B 778 → ¬ v t A B 32 → False := by
  intro p n0 n1 nb
  rcases (aux776.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 31 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux778.mpr hp)
  · exact n0 (aux777.mpr hq)

private theorem c31083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 52 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((litPat false 51 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 175 → ¬ v t A B 176 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((litPat true 51 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 58 → ¬ v t A B 61 → ¬ v t A B 65 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,2,4⟩) h (by decide) (by decide)
    ((litPat false 57 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 60 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 64 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 58 → ¬ v t A B 61 → ¬ v t A B 51 → ¬ v t A B 779 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,2,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 57 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 60 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 50 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux779.mpr h3)

private theorem c31090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat false 105 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat false 103 [0, 1, 2, 3, 4, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat false 92 [0, 1, 2, 3, 2, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat false 90 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c31096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 1, 2, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux780.mp p).1)

private theorem c31100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux781.mp p).1)

private theorem c31102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 780 → ¬ v t A B 781 → ¬ v t A B 174 → False := by
  intro p n0 n1 nb
  rcases (aux779.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 50 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux781.mpr hp)
  · exact n0 (aux780.mpr hq)

private theorem c31103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 58 → ¬ v t A B 65 → ¬ v t A B 21 → ¬ v t A B 782 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 57 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 64 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux782.mpr h3)

private theorem c31104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat false 60 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.paint ⟨2,4,5,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat false 100 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat false 98 [0, 1, 2, 3, 2, 4, 1] (TradeIndex.paint ⟨2,4,5,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c31108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.paint ⟨2,4,5,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat false 90 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨2,4,5,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c31111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 1, 2, 0, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨2,4,5,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux783.mp p).1)

private theorem c31115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,4,5,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux784.mp p).1)

private theorem c31117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 783 → ¬ v t A B 784 → ¬ v t A B 144 → False := by
  intro p n0 n1 nb
  rcases (aux782.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux783.mpr hp)
  · exact n1 (aux784.mpr hq)

private theorem c31118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 181 → ¬ v t A B 184 → ¬ v t A B 188 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,2,4⟩) h.flip (by decide) (by decide)
    ((litPat true 57 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 60 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 64 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 181 → ¬ v t A B 184 → ¬ v t A B 174 → ¬ v t A B 785 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,2,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 57 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 60 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 50 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux785.mpr h3)

private theorem c31120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 188 → False := by
  intro p deny
  exact deny ((litPat true 64 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 229 → False := by
  intro p deny
  exact deny ((litPat true 105 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 227 → False := by
  intro p deny
  exact deny ((litPat true 103 [0, 1, 2, 3, 4, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 181 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 216 → False := by
  intro p deny
  exact deny ((litPat true 92 [0, 1, 2, 3, 2, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 214 → False := by
  intro p deny
  exact deny ((litPat true 90 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c31129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 192 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux786.mp p).1)

private theorem c31130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 786 → ¬ v t A B 21 → ¬ v t A B 51 → ¬ v t A B 54 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 17) (fun q => TradeIndex.armTest ⟨5,0,2,4⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [21, 51, 54] (by decide +kernel) (aux786.mp p).2

private theorem c31131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 787 → ¬ v t A B 177 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux787.mp p).1)

private theorem c31132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 787 → ¬ v t A B 24 → ¬ v t A B 51 → ¬ v t A B 69 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 48) (fun q => TradeIndex.armTest ⟨5,0,2,4⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [24, 51, 69] (by decide +kernel) (aux787.mp p).2

private theorem c31133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 786 → ¬ v t A B 787 → ¬ v t A B 51 → False := by
  intro p n0 n1 nb
  rcases (aux785.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 50 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux787.mpr hp)
  · exact n0 (aux786.mpr hq)

private theorem c31134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 181 → ¬ v t A B 188 → ¬ v t A B 144 → ¬ v t A B 788 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 57 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 64 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux788.mpr h3)

private theorem c31135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 60 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.paint ⟨2,4,5,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 224 → False := by
  intro p deny
  exact deny ((litPat true 100 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 222 → False := by
  intro p deny
  exact deny ((litPat true 98 [0, 1, 2, 3, 2, 4, 1] (TradeIndex.paint ⟨2,4,5,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 187 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c31141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 214 → False := by
  intro p deny
  exact deny ((litPat true 90 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨2,4,5,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c31142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 1, 2, 0, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 789 → ¬ v t A B 177 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨2,4,5,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux789.mp p).1)

private theorem c31146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 790 → ¬ v t A B 150 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,4,5,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux790.mp p).1)

private theorem c31148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 789 → ¬ v t A B 790 → ¬ v t A B 21 → False := by
  intro p n0 n1 nb
  rcases (aux788.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 20 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux789.mpr hp)
  · exact n1 (aux790.mpr hq)

private theorem c31157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 21 → ¬ v t A B 34 → ¬ v t A B 23 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 20 33 22 {0,2,4} {1,3,6} 5 1 3 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c31158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 144 → ¬ v t A B 157 → ¬ v t A B 146 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 20 33 22 {0,2,4} {1,3,6} 5 1 3 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c31159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 21 → ¬ v t A B 61 → ¬ v t A B 27 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 20 60 26 {1,3,6} {0,2,4} 5 2 0 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c31160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 144 → ¬ v t A B 184 → ¬ v t A B 150 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 20 60 26 {1,3,6} {0,2,4} 5 2 0 4
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c31161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 32 → ¬ v t A B 36 → ¬ v t A B 33 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 31 35 32 {0,2,4} {3,5,6} 1 5 3 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 2, 3] rfl (by decide +kernel))

private theorem c31162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 155 → ¬ v t A B 159 → ¬ v t A B 156 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 31 35 32 {0,2,4} {3,5,6} 1 5 3 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 2, 3] rfl (by decide +kernel))

private theorem c31165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := (aux791.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 792 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := aux792.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 793 → ¬ v t A B 125 → ¬ v t A B 155 → ¬ v t A B 220 → False := by
  intro p
  have hw := (aux793.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [125, 155, 220] (by decide +kernel) hw

private theorem c31172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 794 → ¬ v t A B 155 → ¬ v t A B 207 → False := by
  intro p
  have hw := (aux794.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 2 = Joint.decode 17 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 17 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [155, 207] (by decide +kernel) hw

private theorem c31174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := (aux795.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 27 → False := by
  intro p; exact (aux796.mp p).elim

private theorem c31188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := ((aux797.mp p).1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 792 → ¬ v t A B 793 → ¬ v t A B 794 → ¬ v t A B 795 → ¬ v t A B 796 → ¬ v t A B 797 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux791.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux792.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux793.mpr h2)
    · exact n2b (aux794.mpr h2)
    · exact n2c (aux795.mpr h2)
  · exact n3b (aux797.mpr h3)

private theorem c31193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux798.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {0,2,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux798.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 60 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := ((aux798.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := ((aux798.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := (aux799.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 60 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 2 (by decide)).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 0, 3, 4] rfl {0,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 21 → ¬ v t A B 791 → ¬ v t A B 798 → ¬ v t A B 799 → ¬ v t A B 35 → False := by
  intro p na791 na798 na799 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth false 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na791 (aux791.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na798 (aux798.mpr hand)
    · exact na799 (aux799.mpr hand)

private theorem c31211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 21 → ¬ v t A B 791 → ¬ v t A B 798 → ¬ v t A B 799 → ¬ v t A B 23 → False := by
  intro p na791 na798 na799 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth false 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na791 (aux791.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na798 (aux798.mpr hand)
    · exact na799 (aux799.mpr hand)

private theorem c31212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := (aux800.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := aux801.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 184 → False := by
  intro p deny
  have mem := (aux802.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 60 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 802 → ¬ v t A B 2 → ¬ v t A B 32 → ¬ v t A B 97 → False := by
  intro p
  have hw := (aux802.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [2, 32, 97] (by decide +kernel) hw

private theorem c31219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 803 → ¬ v t A B 32 → ¬ v t A B 84 → False := by
  intro p
  have hw := (aux803.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 2 = Joint.decode 17 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 17 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [32, 84] (by decide +kernel) hw

private theorem c31221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := (aux804.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 804 → ¬ v t A B 32 → ¬ v t A B 39 → False := by
  intro p
  have hw := (aux804.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 4 = Joint.decode 5 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 5 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [32, 39] (by decide +kernel) hw

private theorem c31224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 184 → False := by
  intro p; exact (aux805.mp p).elim

private theorem c31228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 150 → False := by
  intro p; exact (aux805.mp p).elim

private theorem c31231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 184 → False := by
  intro p deny
  have mem := ((aux806.mp p).1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 60 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := ((aux806.mp p).1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 801 → ¬ v t A B 802 → ¬ v t A B 803 → ¬ v t A B 804 → ¬ v t A B 805 → ¬ v t A B 806 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux800.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux801.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux802.mpr h2)
    · exact n2b (aux803.mpr h2)
    · exact n2c (aux804.mpr h2)
  · exact n3b (aux806.mpr h3)

private theorem c31241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 184 → False := by
  intro p deny
  have mem := ((aux807.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 60 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := ((aux807.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := ((aux807.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := (aux808.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 184 → False := by
  intro p deny
  have mem := ((aux808.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 60 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := ((aux808.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := ((aux808.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 144 → ¬ v t A B 800 → ¬ v t A B 807 → ¬ v t A B 808 → ¬ v t A B 158 → False := by
  intro p na800 na807 na808 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na800 (aux800.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na807 (aux807.mpr hand)
    · exact na808 (aux808.mpr hand)

private theorem c31258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 144 → ¬ v t A B 800 → ¬ v t A B 807 → ¬ v t A B 808 → ¬ v t A B 146 → False := by
  intro p na800 na807 na808 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth true 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na800 (aux800.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na807 (aux807.mpr hand)
    · exact na808 (aux808.mpr hand)

private theorem c31262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux809.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux809.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := (aux810.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 811 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := aux811.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = {0,4,5} by decide] at mem
  exact deny ((litBoth true 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 812 → ¬ v t A B 174 → ¬ v t A B 203 → False := by
  intro p
  have hw := (aux812.mp p).2.2
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 1 = Joint.decode 72 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 49 72 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [174, 203] (by decide +kernel) hw

private theorem c31273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux813.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 813 → ¬ v t A B 174 → ¬ v t A B 201 → False := by
  intro p
  have hw := (aux813.mp p).2.2
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 49 66 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [174, 201] (by decide +kernel) hw

private theorem c31275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := (aux814.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 0, 3, 4] rfl {1,3} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := (aux814.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 34 → False := by
  intro p; exact (aux815.mp p).elim

private theorem c31283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 23 → False := by
  intro p; exact (aux815.mp p).elim

private theorem c31288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 816 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux816.mp p).1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 816 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux816.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 811 → ¬ v t A B 812 → ¬ v t A B 813 → ¬ v t A B 814 → ¬ v t A B 815 → ¬ v t A B 816 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux810.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux811.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux812.mpr h2)
    · exact n2b (aux813.mpr h2)
    · exact n2c (aux814.mpr h2)
  · exact n3b (aux816.mpr h3)

private theorem c31295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := (aux817.mp p).1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux817.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux817.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 21 → ¬ v t A B 809 → ¬ v t A B 810 → ¬ v t A B 817 → ¬ v t A B 61 → False := by
  intro p na809 na810 na817 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 60 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {1,3,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na810 (aux810.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na809 (aux809.mpr hand)
    · exact na817 (aux817.mpr hand)

private theorem c31304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 21 → ¬ v t A B 809 → ¬ v t A B 810 → ¬ v t A B 817 → ¬ v t A B 54 → False := by
  intro p na809 na810 na817 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na810 (aux810.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na809 (aux809.mpr hand)
    · exact na817 (aux817.mpr hand)

private theorem c31305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 21 → ¬ v t A B 809 → ¬ v t A B 810 → ¬ v t A B 817 → ¬ v t A B 27 → False := by
  intro p na809 na810 na817 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na810 (aux810.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na809 (aux809.mpr hand)
    · exact na817 (aux817.mpr hand)

private theorem c31306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 184 → False := by
  intro p deny
  have mem := (aux818.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 60 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {1,3,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux818.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux818.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := ((aux818.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := (aux819.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := aux820.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = {0,4,5} by decide] at mem
  exact deny ((litBoth false 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := (aux821.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 821 → ¬ v t A B 51 → ¬ v t A B 80 → False := by
  intro p
  have hw := (aux821.mp p).2.2
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 1 = Joint.decode 72 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 72 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [51, 80] (by decide +kernel) hw

private theorem c31321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 822 → ¬ v t A B 51 → ¬ v t A B 78 → False := by
  intro p
  have hw := (aux822.mp p).2.2
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 66 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [51, 78] (by decide +kernel) hw

private theorem c31323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := (aux823.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 823 → ¬ v t A B 51 → ¬ v t A B 52 → ¬ v t A B 53 → False := by
  intro p
  have hw := (aux823.mp p).2.2
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 6 = Joint.decode 10 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 10 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [51, 52, 53] (by decide +kernel) hw

private theorem c31326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 158 → False := by
  intro p; exact (aux824.mp p).elim

private theorem c31330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 146 → False := by
  intro p; exact (aux824.mp p).elim

private theorem c31333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 825 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux825.mp p).1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 825 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := ((aux825.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 820 → ¬ v t A B 821 → ¬ v t A B 822 → ¬ v t A B 823 → ¬ v t A B 824 → ¬ v t A B 825 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux819.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux820.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux821.mpr h2)
    · exact n2b (aux822.mpr h2)
    · exact n2c (aux823.mpr h2)
  · exact n3b (aux825.mpr h3)

private theorem c31342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := (aux826.mp p).1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux826.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux826.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := ((aux826.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → v t A B 147 → ¬ v t A B 160 → False := by
  intro p hd deny
  have htr : triple t B {1,3,6} (({0,2,4} : Finset V).erase 4) {5,4} := by
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide,
        show ({5,4} : Finset V) = {4,5} by decide]
    exact (litTriple true 23 (by decide) [0, 1, 0, 1, 2, 2, 1] rfl {1,3,6} {0,2} {4,5} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle true 36 (by decide) [0, 1, 0, 2, 0, 3, 4] rfl {0,2,4} (by unfold matchesSingle; decide +kernel)).mpr ((aux826.mp p).2.2 htr))

private theorem c31350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 144 → ¬ v t A B 818 → ¬ v t A B 819 → ¬ v t A B 826 → ¬ v t A B 184 → False := by
  intro p na818 na819 na826 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 60 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {1,3,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na819 (aux819.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na818 (aux818.mpr hand)
    · exact na826 (aux826.mpr hand)

private theorem c31351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 144 → ¬ v t A B 818 → ¬ v t A B 819 → ¬ v t A B 826 → ¬ v t A B 177 → False := by
  intro p na818 na819 na826 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na819 (aux819.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na818 (aux818.mpr hand)
    · exact na826 (aux826.mpr hand)

private theorem c31352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 144 → ¬ v t A B 818 → ¬ v t A B 819 → ¬ v t A B 826 → ¬ v t A B 150 → False := by
  intro p na818 na819 na826 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 26 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na819 (aux819.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na818 (aux818.mpr hand)
    · exact na826 (aux826.mpr hand)

private theorem c31356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := ((aux827.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := (aux828.mp p).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := ((aux835.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 32 → ¬ v t A B 827 → ¬ v t A B 828 → ¬ v t A B 835 → ¬ v t A B 35 → False := by
  intro p na827 na828 na835 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth false 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39596 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 39596 1 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na828 (aux828.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39596 1 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na827 (aux827.mpr hand)
    · exact na835 (aux835.mpr hand)

private theorem c31403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux836.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := aux838.mp p
  unfold endC1 at mem
  rw [show insert (1 : V) (({3,5,6} : Finset V).erase 5) = {1,3,6} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 839 → ¬ v t A B 21 → ¬ v t A B 58 → ¬ v t A B 61 → False := by
  intro p
  have hw := (aux839.mp p).2.2
  rw [show insert (1 : V) (({3,5,6} : Finset V).erase 5) = Joint.decode 74 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({5} : Finset V) = Joint.decode 32 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 74 20 32)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 32).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [21, 58, 61] (by decide +kernel) hw

private theorem c31414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 840 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := (aux840.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 170 → False := by
  intro p deny
  have mem := (aux841.mp p).1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide,
      show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 46 (by decide) [0, 1, 0, 2, 3, 4, 2] rfl {0,2} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 207 → False := by
  intro p; exact (aux842.mp p).elim

private theorem c31429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux843.mp p).1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 838 → ¬ v t A B 839 → ¬ v t A B 840 → ¬ v t A B 841 → ¬ v t A B 842 → ¬ v t A B 843 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux837.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux838.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux839.mpr h2)
    · exact n2b (aux840.mpr h2)
    · exact n2c (aux841.mpr h2)
  · exact n3b (aux843.mpr h3)

private theorem c31439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux844.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 155 → ¬ v t A B 836 → ¬ v t A B 837 → ¬ v t A B 844 → ¬ v t A B 158 → False := by
  intro p na836 na837 na844 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39596 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 39596 1 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na837 (aux837.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39596 1 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na836 (aux836.mpr hand)
    · exact na844 (aux844.mpr hand)

private theorem c31447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := (aux845.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 96 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := ((aux845.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 35 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := ((aux845.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := ((aux845.mp p).2.1 5 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 100 (by decide) [0, 1, 2, 3, 2, 4, 3] rfl {3,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux845.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → v t A B 2 → ¬ v t A B 37 → False := by
  intro p hd deny
  have htr : triple t A {3,5,6} (({0,2,4} : Finset V).erase 0) {1,0} := by
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide,
        show ({1,0} : Finset V) = {0,1} by decide]
    exact (litTriple false 1 (by decide) [0, 0, 1, 2, 1, 2, 2] rfl {3,5,6} {2,4} {0,1} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 36 (by decide) [0, 1, 0, 2, 0, 3, 4] rfl {0,2,4} (by unfold matchesSingle; decide +kernel)).mpr ((aux845.mp p).2.2 htr))

private theorem c31455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 32 → ¬ v t A B 845 → ¬ v t A B 97 → False := by
  intro p na845 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 96 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na845 (aux845.mpr hand)

private theorem c31456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 32 → ¬ v t A B 845 → ¬ v t A B 84 → False := by
  intro p na845 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na845 (aux845.mpr hand)

private theorem c31457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 32 → ¬ v t A B 845 → ¬ v t A B 39 → False := by
  intro p na845 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 38 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na845 (aux845.mpr hand)

private theorem c31458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 220 → False := by
  intro p deny
  have mem := (aux846.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 96 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 35 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 224 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 5 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 100 (by decide) [0, 1, 2, 3, 2, 4, 3] rfl {3,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 155 → ¬ v t A B 846 → ¬ v t A B 220 → False := by
  intro p na846 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 96 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na846 (aux846.mpr hand)

private theorem c31467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 155 → ¬ v t A B 846 → ¬ v t A B 207 → False := by
  intro p na846 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na846 (aux846.mpr hand)

private theorem c31468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 155 → ¬ v t A B 846 → ¬ v t A B 162 → False := by
  intro p na846 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 31 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 38 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39596 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39596 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na846 (aux846.mpr hand)

private theorem c31469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 53 → False := by
  intro p deny
  have mem := (aux847.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 52 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 69 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 68 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 5 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 0, 3, 4] rfl {0,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 51 → ¬ v t A B 847 → ¬ v t A B 80 → False := by
  intro p na847 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth false 79 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na847 (aux847.mpr hand)

private theorem c31478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 51 → ¬ v t A B 847 → ¬ v t A B 78 → False := by
  intro p na847 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na847 (aux847.mpr hand)

private theorem c31479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 51 → ¬ v t A B 847 → ¬ v t A B 53 → False := by
  intro p na847 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth false 52 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na847 (aux847.mpr hand)

private theorem c31480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := (aux848.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 52 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 192 → False := by
  intro p deny
  have mem := ((aux848.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 68 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := ((aux848.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := ((aux848.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 180 → False := by
  intro p deny
  have mem := ((aux848.mp p).2.1 5 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 2, 1, 0, 3, 4] rfl {0,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 174 → ¬ v t A B 848 → ¬ v t A B 203 → False := by
  intro p na848 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth true 79 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na848 (aux848.mpr hand)

private theorem c31489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 174 → ¬ v t A B 848 → ¬ v t A B 201 → False := by
  intro p na848 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth true 77 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na848 (aux848.mpr hand)

private theorem c31490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 174 → ¬ v t A B 848 → ¬ v t A B 176 → False := by
  intro p na848 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth true 52 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39596 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39596 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na848 (aux848.mpr hand)

private theorem c31494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux849.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux850.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := (aux851.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 51 → ¬ v t A B 849 → ¬ v t A B 850 → ¬ v t A B 851 → ¬ v t A B 54 → False := by
  intro p na849 na850 na851 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth false 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39596 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39596 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na851 (aux851.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39596 2 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na849 (aux849.mpr hand)
    · exact na850 (aux850.mpr hand)

private theorem c31539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 858 → ¬ v t A B 203 → False := by
  intro p deny
  have mem := ((aux858.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 79 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 858 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := ((aux858.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 203 → False := by
  intro p deny
  have mem := ((aux859.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 79 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := ((aux859.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := (aux860.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 861 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := aux861.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 5) = {0,2,4} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 862 → ¬ v t A B 21 → ¬ v t A B 32 → ¬ v t A B 35 → False := by
  intro p
  have hw := (aux862.mp p).2.2
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 5) = Joint.decode 21 by decide,
      show ({1,3,6} : Finset V).erase 1 = Joint.decode 72 by decide,
      show ({5} : Finset V) = Joint.decode 32 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 21 72 32)
    (fun q => Joint.decode 21 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 21).Nonempty ∧ (s ∩ Joint.decode 32).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [21, 32, 35] (by decide +kernel) hw

private theorem c31560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := (aux863.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 180 → False := by
  intro p deny
  have mem := (aux864.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 2, 1, 0, 3, 4] rfl {1,3} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := (aux864.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 52 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 864 → ¬ v t A B 21 → ¬ v t A B 22 → ¬ v t A B 23 → False := by
  intro p
  have hw := (aux864.mp p).2.2
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 5) = Joint.decode 21 by decide,
      show ({1,3,6} : Finset V).erase 6 = Joint.decode 10 by decide,
      show ({5} : Finset V) = Joint.decode 32 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 21 10 32)
    (fun q => Joint.decode 21 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 21).Nonempty ∧ (s ∩ Joint.decode 32).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [21, 22, 23] (by decide +kernel) hw

private theorem c31565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 211 → False := by
  intro p; exact (aux865.mp p).elim

private theorem c31566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 203 → False := by
  intro p; exact (aux865.mp p).elim

private theorem c31568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 201 → False := by
  intro p; exact (aux865.mp p).elim

private theorem c31569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 180 → False := by
  intro p; exact (aux865.mp p).elim

private theorem c31570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 176 → False := by
  intro p; exact (aux865.mp p).elim

private theorem c31572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := ((aux866.mp p).1 1 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 4, 3] rfl {3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 203 → False := by
  intro p deny
  have mem := ((aux866.mp p).1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 79 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := ((aux866.mp p).1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 180 → False := by
  intro p deny
  have mem := ((aux866.mp p).1 6 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 2, 1, 0, 3, 4] rfl {1,3} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := ((aux866.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 52 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 204 → False := by
  intro p deny
  exact deny ((litSingle true 80 (by decide) [0, 1, 2, 3, 0, 0, 4] rfl {0,4,5} (by unfold matchesSingle; decide +kernel)).mpr (aux866.mp p).2.2.1)

private theorem c31581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 861 → ¬ v t A B 862 → ¬ v t A B 863 → ¬ v t A B 864 → ¬ v t A B 865 → ¬ v t A B 866 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux860.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux861.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux862.mpr h2)
    · exact n2b (aux863.mpr h2)
    · exact n2c (aux864.mpr h2)
  · exact n3b (aux866.mpr h3)

private theorem c31582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 174 → ¬ v t A B 858 → ¬ v t A B 859 → ¬ v t A B 860 → ¬ v t A B 192 → False := by
  intro p na858 na859 na860 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth true 68 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39596 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39596 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na860 (aux860.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39596 2 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na858 (aux858.mpr hand)
    · exact na859 (aux859.mpr hand)

private theorem c31584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39596) : v t A B 174 → ¬ v t A B 858 → ¬ v t A B 859 → ¬ v t A B 860 → ¬ v t A B 177 → False := by
  intro p na858 na859 na860 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth true 53 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39596 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39596 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na860 (aux860.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39596 2 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na858 (aux858.mpr hand)
    · exact na859 (aux859.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39596 i j = true) : False := by
  have agree : Realizes G t 39596 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39596 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39596.unsat (v t A B) (show R39596.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 8 (by decide), no 13 (by decide)⟩, ⟨no 20 (by decide), no 21 (by decide)⟩⟩, ⟨⟨no 22 (by decide), no 23 (by decide)⟩, ⟨no 26 (by decide), no 28 (by decide)⟩⟩⟩, ⟨⟨⟨no 29 (by decide), no 30 (by decide)⟩, ⟨no 31 (by decide), no 32 (by decide)⟩⟩, ⟨⟨no 33 (by decide), no 34 (by decide)⟩, ⟨no 35 (by decide), no 36 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 37 (by decide), no 38 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩, ⟨⟨no 45 (by decide), no 46 (by decide)⟩, ⟨no 48 (by decide), no 50 (by decide)⟩⟩⟩, ⟨⟨⟨no 52 (by decide), no 53 (by decide)⟩, ⟨no 55 (by decide), no 56 (by decide)⟩⟩, ⟨⟨no 57 (by decide), no 59 (by decide)⟩, ⟨no 60 (by decide), no 62 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 63 (by decide), no 64 (by decide)⟩, ⟨no 68 (by decide), no 77 (by decide)⟩⟩, ⟨⟨no 79 (by decide), no 80 (by decide)⟩, ⟨no 81 (by decide), no 83 (by decide)⟩⟩⟩, ⟨⟨⟨no 85 (by decide), no 87 (by decide)⟩, ⟨no 88 (by decide), no 90 (by decide)⟩⟩, ⟨⟨no 92 (by decide), no 94 (by decide)⟩, ⟨no 96 (by decide), no 98 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 100 (by decide), no 103 (by decide)⟩, ⟨no 105 (by decide), no 113 (by decide)⟩⟩, ⟨⟨row583 h.agree (rest t A B), row584 h.agree (rest t A B)⟩, ⟨row595 h.agree (rest t A B), row596 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row601 h.agree (rest t A B), row602 h.agree (rest t A B)⟩, ⟨row605 h.agree (rest t A B), row685 h.agree (rest t A B)⟩⟩, ⟨⟨row686 h.agree (rest t A B), row687 h.agree (rest t A B)⟩, ⟨row688 h.agree (rest t A B), row689 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row690 h.agree (rest t A B), row701 h.agree (rest t A B)⟩, ⟨row707 h.agree (rest t A B), row708 h.agree (rest t A B)⟩⟩, ⟨⟨row783 h.agree (rest t A B), row784 h.agree (rest t A B)⟩, ⟨row809 h.agree (rest t A B), row811 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row812 h.agree (rest t A B), row817 h.agree (rest t A B)⟩, ⟨row818 h.agree (rest t A B), row939 h.agree (rest t A B)⟩⟩, ⟨⟨row940 h.agree (rest t A B), row955 h.agree (rest t A B)⟩, ⟨row956 h.agree (rest t A B), row969 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row970 h.agree (rest t A B), row988 h.agree (rest t A B)⟩, ⟨row1035 h.agree (rest t A B), row1036 h.agree (rest t A B)⟩⟩, ⟨⟨row1037 h.agree (rest t A B), row1038 h.agree (rest t A B)⟩, ⟨row1039 h.agree (rest t A B), row1042 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1048 h.agree (rest t A B), row1049 h.agree (rest t A B)⟩, ⟨row1050 h.agree (rest t A B), row1051 h.agree (rest t A B)⟩⟩, ⟨⟨row1065 h.agree (rest t A B), row1066 h.agree (rest t A B)⟩, ⟨row1179 h.agree (rest t A B), row1180 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1181 h.agree (rest t A B), row1182 h.agree (rest t A B)⟩, ⟨row1187 h.agree (rest t A B), row1188 h.agree (rest t A B)⟩⟩, ⟨⟨row1191 h.agree (rest t A B), row1192 h.agree (rest t A B)⟩, ⟨row1207 h.agree (rest t A B), row1217 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1223 h.agree (rest t A B), row1224 h.agree (rest t A B)⟩, ⟨row1233 h.agree (rest t A B), row1365 h.agree (rest t A B)⟩⟩, ⟨⟨row1366 h.agree (rest t A B), row1377 h.agree (rest t A B)⟩, ⟨row1378 h.agree (rest t A B), row1379 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1380 h.agree (rest t A B), row1405 h.agree (rest t A B)⟩, ⟨row1407 h.agree (rest t A B), row1431 h.agree (rest t A B)⟩⟩, ⟨⟨row1432 h.agree (rest t A B), row1499 h.agree (rest t A B)⟩, ⟨row1500 h.agree (rest t A B), row1501 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1502 h.agree (rest t A B), row1503 h.agree (rest t A B)⟩, ⟨row1506 h.agree (rest t A B), row1507 h.agree (rest t A B)⟩⟩, ⟨⟨row1508 h.agree (rest t A B), row1511 h.agree (rest t A B)⟩, ⟨row1512 h.agree (rest t A B), row1519 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1520 h.agree (rest t A B), row1611 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1612 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1613 h.agree (rest t A B)⟩⟩, ⟨⟨row1614 h.agree (rest t A B), row1615 h.agree (rest t A B)⟩, ⟨row1617 h.agree (rest t A B), row1618 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1623 h.agree (rest t A B), row1624 h.agree (rest t A B)⟩, ⟨row1627 h.agree (rest t A B), row1635 h.agree (rest t A B)⟩⟩, ⟨⟨row1636 h.agree (rest t A B), row1717 h.agree (rest t A B)⟩, ⟨row1719 h.agree (rest t A B), row1720 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1722 h.agree (rest t A B), row1723 h.agree (rest t A B)⟩, ⟨row1725 h.agree (rest t A B), row1726 h.agree (rest t A B)⟩⟩, ⟨⟨row1729 h.agree (rest t A B), row1730 h.agree (rest t A B)⟩, ⟨row1731 h.agree (rest t A B), row1733 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1734 h.agree (rest t A B), row1739 h.agree (rest t A B)⟩, ⟨row1741 h.agree (rest t A B), row1883 h.agree (rest t A B)⟩⟩, ⟨⟨row1887 h.agree (rest t A B), row1888 h.agree (rest t A B)⟩, ⟨row1889 h.agree (rest t A B), row1890 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1909 h.agree (rest t A B), row1993 h.agree (rest t A B)⟩, ⟨row1994 h.agree (rest t A B), row1995 h.agree (rest t A B)⟩⟩, ⟨⟨row1996 h.agree (rest t A B), row1997 h.agree (rest t A B)⟩, ⟨row1998 h.agree (rest t A B), row2000 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2001 h.agree (rest t A B), row2003 h.agree (rest t A B)⟩, ⟨row2004 h.agree (rest t A B), row2005 h.agree (rest t A B)⟩⟩, ⟨⟨row2006 h.agree (rest t A B), row2013 h.agree (rest t A B)⟩, ⟨row2014 h.agree (rest t A B), row2101 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2102 h.agree (rest t A B), row2107 h.agree (rest t A B)⟩, ⟨row2108 h.agree (rest t A B), row2123 h.agree (rest t A B)⟩⟩, ⟨⟨row2243 h.agree (rest t A B), row2244 h.agree (rest t A B)⟩, ⟨row2247 h.agree (rest t A B), row2248 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2253 h.agree (rest t A B), row2254 h.agree (rest t A B)⟩, ⟨row2371 h.agree (rest t A B), row2372 h.agree (rest t A B)⟩⟩, ⟨⟨row2399 h.agree (rest t A B), row2401 h.agree (rest t A B)⟩, ⟨row2405 h.agree (rest t A B), row2406 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2541 h.agree (rest t A B), row2542 h.agree (rest t A B)⟩, ⟨row2543 h.agree (rest t A B), row2544 h.agree (rest t A B)⟩⟩, ⟨⟨row2619 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2620 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2623 h.agree (rest t A B), row2624 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2718 h.agree (rest t A B), row2719 h.agree (rest t A B)⟩, ⟨row2720 h.agree (rest t A B), row2805 h.agree (rest t A B)⟩⟩, ⟨⟨row2806 h.agree (rest t A B), row2828 h.agree (rest t A B)⟩, ⟨row2924 h.agree (rest t A B), row2925 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2930 h.agree (rest t A B), row2951 h.agree (rest t A B)⟩, ⟨row3135 h.agree (rest t A B), row3136 h.agree (rest t A B)⟩⟩, ⟨⟨row3271 h.agree (rest t A B), row3272 h.agree (rest t A B)⟩, ⟨row3375 h.agree (rest t A B), row3376 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3507 h.agree (rest t A B), row3508 h.agree (rest t A B)⟩, ⟨row3627 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3628 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3629 h.agree (rest t A B), row3630 h.agree (rest t A B)⟩, ⟨row3723 h.agree (rest t A B), row3724 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3820 h.agree (rest t A B), row3821 h.agree (rest t A B)⟩, ⟨row3844 h.agree (rest t A B), row3860 h.agree (rest t A B)⟩⟩, ⟨⟨row4005 h.agree (rest t A B), row4006 h.agree (rest t A B)⟩, ⟨row4018 h.agree (rest t A B), row4020 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4143 h.agree (rest t A B), row4144 h.agree (rest t A B)⟩, ⟨row4257 h.agree (rest t A B), row4258 h.agree (rest t A B)⟩⟩, ⟨⟨row4259 h.agree (rest t A B), row4260 h.agree (rest t A B)⟩, ⟨row4263 h.agree (rest t A B), row4393 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4403 h.agree (rest t A B), row4404 h.agree (rest t A B)⟩, ⟨row4410 h.agree (rest t A B), row4551 h.agree (rest t A B)⟩⟩, ⟨⟨row4552 h.agree (rest t A B), row4647 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4648 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4653 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4654 h.agree (rest t A B), row4655 h.agree (rest t A B)⟩, ⟨row4656 h.agree (rest t A B), row4658 h.agree (rest t A B)⟩⟩, ⟨⟨row4739 h.agree (rest t A B), row4740 h.agree (rest t A B)⟩, ⟨row4745 h.agree (rest t A B), row4746 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row4751 h.agree (rest t A B), row4752 h.agree (rest t A B)⟩, ⟨row4763 h.agree (rest t A B), row4764 h.agree (rest t A B)⟩⟩, ⟨⟨row4871 h.agree (rest t A B), row4872 h.agree (rest t A B)⟩, ⟨row4875 h.agree (rest t A B), row4880 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4881 h.agree (rest t A B), row4883 h.agree (rest t A B)⟩, ⟨row4884 h.agree (rest t A B), row4885 h.agree (rest t A B)⟩⟩, ⟨⟨row4886 h.agree (rest t A B), row4926 h.agree (rest t A B)⟩, ⟨row4993 h.agree (rest t A B), row4994 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4995 h.agree (rest t A B), row4996 h.agree (rest t A B)⟩, ⟨row5015 h.agree (rest t A B), row5016 h.agree (rest t A B)⟩⟩, ⟨⟨row5019 h.agree (rest t A B), row5020 h.agree (rest t A B)⟩, ⟨row5105 h.agree (rest t A B), row5106 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5107 h.agree (rest t A B), row5108 h.agree (rest t A B)⟩, ⟨row5109 h.agree (rest t A B), row5111 h.agree (rest t A B)⟩⟩, ⟨⟨row5112 h.agree (rest t A B), row5115 h.agree (rest t A B)⟩, ⟨row5116 h.agree (rest t A B), row5120 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5122 h.agree (rest t A B), row5129 h.agree (rest t A B)⟩, ⟨row5161 h.agree (rest t A B), row5240 h.agree (rest t A B)⟩⟩, ⟨⟨row5241 h.agree (rest t A B), row5242 h.agree (rest t A B)⟩, ⟨row5243 h.agree (rest t A B), row5244 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5245 h.agree (rest t A B), row5249 h.agree (rest t A B)⟩, ⟨row5250 h.agree (rest t A B), row5255 h.agree (rest t A B)⟩⟩, ⟨⟨row5256 h.agree (rest t A B), row5257 h.agree (rest t A B)⟩, ⟨row5273 h.agree (rest t A B), row5274 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5284 h.agree (rest t A B), row5286 h.agree (rest t A B)⟩, ⟨row5453 h.agree (rest t A B), row5454 h.agree (rest t A B)⟩⟩, ⟨⟨row5459 h.agree (rest t A B), row5460 h.agree (rest t A B)⟩, ⟨row5463 h.agree (rest t A B), row5464 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5485 h.agree (rest t A B), row5486 h.agree (rest t A B)⟩, ⟨row5487 h.agree (rest t A B), row5488 h.agree (rest t A B)⟩⟩, ⟨⟨row5587 h.agree (rest t A B), row5588 h.agree (rest t A B)⟩, ⟨row5597 h.agree (rest t A B), row5598 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5611 h.agree (rest t A B), row5612 h.agree (rest t A B)⟩, ⟨row5621 h.agree (rest t A B), row5622 h.agree (rest t A B)⟩⟩, ⟨⟨row5713 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5714 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5733 h.agree (rest t A B), row5734 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5737 h.agree (rest t A B), row5738 h.agree (rest t A B)⟩, ⟨row5825 h.agree (rest t A B), row5826 h.agree (rest t A B)⟩⟩, ⟨⟨row5837 h.agree (rest t A B), row5838 h.agree (rest t A B)⟩, ⟨row5845 h.agree (rest t A B), row5846 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5855 h.agree (rest t A B), row5862 h.agree (rest t A B)⟩, ⟨row5869 h.agree (rest t A B), row5933 h.agree (rest t A B)⟩⟩, ⟨⟨row5934 h.agree (rest t A B), row5945 h.agree (rest t A B)⟩, ⟨row5946 h.agree (rest t A B), row6039 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6040 h.agree (rest t A B), row6041 h.agree (rest t A B)⟩, ⟨row6042 h.agree (rest t A B), row6045 h.agree (rest t A B)⟩⟩, ⟨⟨row6046 h.agree (rest t A B), row6055 h.agree (rest t A B)⟩, ⟨row6056 h.agree (rest t A B), row6059 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6187 h.agree (rest t A B), row6188 h.agree (rest t A B)⟩, ⟨row6207 h.agree (rest t A B), row6208 h.agree (rest t A B)⟩⟩, ⟨⟨row6213 h.agree (rest t A B), row6214 h.agree (rest t A B)⟩, ⟨row6323 h.agree (rest t A B), row6324 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6325 h.agree (rest t A B), row6326 h.agree (rest t A B)⟩, ⟨row6340 h.agree (rest t A B), row6345 h.agree (rest t A B)⟩⟩, ⟨⟨row6408 h.agree (rest t A B), row6409 h.agree (rest t A B)⟩, ⟨row6410 h.agree (rest t A B), row6413 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6414 h.agree (rest t A B), row6424 h.agree (rest t A B)⟩, ⟨row6425 h.agree (rest t A B), row6426 h.agree (rest t A B)⟩⟩, ⟨⟨row6437 h.agree (rest t A B), row6438 h.agree (rest t A B)⟩, ⟨row6561 h.agree (rest t A B), row6562 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6563 h.agree (rest t A B), row6564 h.agree (rest t A B)⟩, ⟨row6565 h.agree (rest t A B), row6566 h.agree (rest t A B)⟩⟩, ⟨⟨row6569 h.agree (rest t A B), row6570 h.agree (rest t A B)⟩, ⟨row6576 h.agree (rest t A B), row6589 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6701 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6702 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6703 h.agree (rest t A B), row6704 h.agree (rest t A B)⟩⟩, ⟨⟨row6705 h.agree (rest t A B), row6706 h.agree (rest t A B)⟩, ⟨row6713 h.agree (rest t A B), row6714 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6724 h.agree (rest t A B), row6801 h.agree (rest t A B)⟩, ⟨row6802 h.agree (rest t A B), row6817 h.agree (rest t A B)⟩⟩, ⟨⟨row6818 h.agree (rest t A B), row6823 h.agree (rest t A B)⟩, ⟨row6824 h.agree (rest t A B), row6845 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6846 h.agree (rest t A B), row6929 h.agree (rest t A B)⟩, ⟨row6930 h.agree (rest t A B), row6931 h.agree (rest t A B)⟩⟩, ⟨⟨row6932 h.agree (rest t A B), row6933 h.agree (rest t A B)⟩, ⟨row6934 h.agree (rest t A B), row6936 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6937 h.agree (rest t A B), row6941 h.agree (rest t A B)⟩, ⟨row6945 h.agree (rest t A B), row6946 h.agree (rest t A B)⟩⟩, ⟨⟨row6948 h.agree (rest t A B), row6950 h.agree (rest t A B)⟩, ⟨row6955 h.agree (rest t A B), row6956 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7061 h.agree (rest t A B), row7062 h.agree (rest t A B)⟩, ⟨row7063 h.agree (rest t A B), row7064 h.agree (rest t A B)⟩⟩, ⟨⟨row7065 h.agree (rest t A B), row7070 h.agree (rest t A B)⟩, ⟨row7071 h.agree (rest t A B), row7072 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7076 h.agree (rest t A B), row7179 h.agree (rest t A B)⟩, ⟨row7180 h.agree (rest t A B), row7191 h.agree (rest t A B)⟩⟩, ⟨⟨row7192 h.agree (rest t A B), row7199 h.agree (rest t A B)⟩, ⟨row7200 h.agree (rest t A B), row7283 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7284 h.agree (rest t A B), row7299 h.agree (rest t A B)⟩, ⟨row7300 h.agree (rest t A B), row7301 h.agree (rest t A B)⟩⟩, ⟨⟨row7302 h.agree (rest t A B), row7317 h.agree (rest t A B)⟩, ⟨row7403 h.agree (rest t A B), row7404 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7405 h.agree (rest t A B), row7406 h.agree (rest t A B)⟩, ⟨row7407 h.agree (rest t A B), row7408 h.agree (rest t A B)⟩⟩, ⟨⟨row7412 h.agree (rest t A B), row7419 h.agree (rest t A B)⟩, ⟨row7424 h.agree (rest t A B), row7434 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7435 h.agree (rest t A B), row7436 h.agree (rest t A B)⟩, ⟨row7445 h.agree (rest t A B), row7577 h.agree (rest t A B)⟩⟩, ⟨⟨row7578 h.agree (rest t A B), row7587 h.agree (rest t A B)⟩, ⟨row7588 h.agree (rest t A B), row7595 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7596 h.agree (rest t A B), row7613 h.agree (rest t A B)⟩, ⟨row7614 h.agree (rest t A B), row7623 h.agree (rest t A B)⟩⟩, ⟨⟨row7705 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7706 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7709 h.agree (rest t A B), row7710 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7711 h.agree (rest t A B), row7712 h.agree (rest t A B)⟩, ⟨row7729 h.agree (rest t A B), row7730 h.agree (rest t A B)⟩⟩, ⟨⟨row7803 h.agree (rest t A B), row7804 h.agree (rest t A B)⟩, ⟨row7805 h.agree (rest t A B), row7806 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7809 h.agree (rest t A B), row7810 h.agree (rest t A B)⟩, ⟨row7815 h.agree (rest t A B), row7818 h.agree (rest t A B)⟩⟩, ⟨⟨row7819 h.agree (rest t A B), row7820 h.agree (rest t A B)⟩, ⟨row7823 h.agree (rest t A B), row7957 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7958 h.agree (rest t A B), row7959 h.agree (rest t A B)⟩, ⟨row7960 h.agree (rest t A B), row8022 h.agree (rest t A B)⟩⟩, ⟨⟨row8073 h.agree (rest t A B), row8074 h.agree (rest t A B)⟩, ⟨row8077 h.agree (rest t A B), row8078 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8175 h.agree (rest t A B), row8176 h.agree (rest t A B)⟩, ⟨row8177 h.agree (rest t A B), row8178 h.agree (rest t A B)⟩⟩, ⟨⟨row8185 h.agree (rest t A B), row8186 h.agree (rest t A B)⟩, ⟨row8193 h.agree (rest t A B), row8213 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8214 h.agree (rest t A B), row8289 h.agree (rest t A B)⟩, ⟨row8290 h.agree (rest t A B), row8291 h.agree (rest t A B)⟩⟩, ⟨⟨row8292 h.agree (rest t A B), row8294 h.agree (rest t A B)⟩, ⟨row8295 h.agree (rest t A B), row8296 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8301 h.agree (rest t A B), row8313 h.agree (rest t A B)⟩, ⟨row8413 h.agree (rest t A B), row8414 h.agree (rest t A B)⟩⟩, ⟨⟨row8423 h.agree (rest t A B), row8424 h.agree (rest t A B)⟩, ⟨row8443 h.agree (rest t A B), row8444 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row8445 h.agree (rest t A B), row8567 h.agree (rest t A B)⟩, ⟨row8568 h.agree (rest t A B), row8571 h.agree (rest t A B)⟩⟩, ⟨⟨row8572 h.agree (rest t A B), row8665 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8666 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8667 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8668 h.agree (rest t A B), row8669 h.agree (rest t A B)⟩, ⟨row8670 h.agree (rest t A B), row8674 h.agree (rest t A B)⟩⟩, ⟨⟨row8679 h.agree (rest t A B), row8687 h.agree (rest t A B)⟩, ⟨row8691 h.agree (rest t A B), row8692 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8694 h.agree (rest t A B), row8783 h.agree (rest t A B)⟩, ⟨row8784 h.agree (rest t A B), row8785 h.agree (rest t A B)⟩⟩, ⟨⟨row8786 h.agree (rest t A B), row8788 h.agree (rest t A B)⟩, ⟨row8790 h.agree (rest t A B), row8791 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8793 h.agree (rest t A B), row8794 h.agree (rest t A B)⟩, ⟨row8796 h.agree (rest t A B), row8895 h.agree (rest t A B)⟩⟩, ⟨⟨row8896 h.agree (rest t A B), row8897 h.agree (rest t A B)⟩, ⟨row8898 h.agree (rest t A B), row9015 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9016 h.agree (rest t A B), row9017 h.agree (rest t A B)⟩, ⟨row9018 h.agree (rest t A B), row9020 h.agree (rest t A B)⟩⟩, ⟨⟨row9135 h.agree (rest t A B), row9136 h.agree (rest t A B)⟩, ⟨row9137 h.agree (rest t A B), row9138 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9140 h.agree (rest t A B), row9143 h.agree (rest t A B)⟩, ⟨row9144 h.agree (rest t A B), row9149 h.agree (rest t A B)⟩⟩, ⟨⟨row9287 h.agree (rest t A B), row9288 h.agree (rest t A B)⟩, ⟨row9293 h.agree (rest t A B), row9294 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9393 h.agree (rest t A B), row9394 h.agree (rest t A B)⟩, ⟨row9399 h.agree (rest t A B), row9413 h.agree (rest t A B)⟩⟩, ⟨⟨row9414 h.agree (rest t A B), row9420 h.agree (rest t A B)⟩, ⟨row9533 h.agree (rest t A B), row9534 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9555 h.agree (rest t A B), row9556 h.agree (rest t A B)⟩, ⟨row9558 h.agree (rest t A B), row9637 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row9638 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9639 h.agree (rest t A B)⟩, ⟨row9640 h.agree (rest t A B), row9643 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9644 h.agree (rest t A B), row9662 h.agree (rest t A B)⟩, ⟨row9733 h.agree (rest t A B), row9734 h.agree (rest t A B)⟩⟩, ⟨⟨row9736 h.agree (rest t A B), row9739 h.agree (rest t A B)⟩, ⟨row9740 h.agree (rest t A B), row9745 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9746 h.agree (rest t A B), row9747 h.agree (rest t A B)⟩, ⟨row9748 h.agree (rest t A B), row9753 h.agree (rest t A B)⟩⟩, ⟨⟨row9758 h.agree (rest t A B), row9885 h.agree (rest t A B)⟩, ⟨row9886 h.agree (rest t A B), row9887 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10005 h.agree (rest t A B), row10006 h.agree (rest t A B)⟩, ⟨row10008 h.agree (rest t A B), row10105 h.agree (rest t A B)⟩⟩, ⟨⟨row10106 h.agree (rest t A B), row10107 h.agree (rest t A B)⟩, ⟨row10108 h.agree (rest t A B), row10118 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10125 h.agree (rest t A B), row10126 h.agree (rest t A B)⟩, ⟨row10185 h.agree (rest t A B), row10186 h.agree (rest t A B)⟩⟩, ⟨⟨row10188 h.agree (rest t A B), row10199 h.agree (rest t A B)⟩, ⟨row10200 h.agree (rest t A B), row10202 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10203 h.agree (rest t A B), row10204 h.agree (rest t A B)⟩, ⟨row10211 h.agree (rest t A B), row10361 h.agree (rest t A B)⟩⟩, ⟨⟨row10362 h.agree (rest t A B), row10363 h.agree (rest t A B)⟩, ⟨row10473 h.agree (rest t A B), row10485 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10486 h.agree (rest t A B), row10603 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10604 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10605 h.agree (rest t A B)⟩⟩, ⟨⟨row10606 h.agree (rest t A B), row10611 h.agree (rest t A B)⟩, ⟨row10612 h.agree (rest t A B), row10624 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10707 h.agree (rest t A B), row10708 h.agree (rest t A B)⟩, ⟨row10709 h.agree (rest t A B), row10710 h.agree (rest t A B)⟩⟩, ⟨⟨row10734 h.agree (rest t A B), row10804 h.agree (rest t A B)⟩, ⟨row10806 h.agree (rest t A B), row10808 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10817 h.agree (rest t A B), row10818 h.agree (rest t A B)⟩, ⟨row10822 h.agree (rest t A B), row10823 h.agree (rest t A B)⟩⟩, ⟨⟨row10975 h.agree (rest t A B), row10976 h.agree (rest t A B)⟩, ⟨row10977 h.agree (rest t A B), row10978 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row10992 h.agree (rest t A B), row11077 h.agree (rest t A B)⟩, ⟨row11078 h.agree (rest t A B), row11079 h.agree (rest t A B)⟩⟩, ⟨⟨row11080 h.agree (rest t A B), row11195 h.agree (rest t A B)⟩, ⟨row11196 h.agree (rest t A B), row11206 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11207 h.agree (rest t A B), row11328 h.agree (rest t A B)⟩, ⟨row11330 h.agree (rest t A B), row11333 h.agree (rest t A B)⟩⟩, ⟨⟨row11334 h.agree (rest t A B), row11336 h.agree (rest t A B)⟩, ⟨row11341 h.agree (rest t A B), row11344 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11346 h.agree (rest t A B), row11347 h.agree (rest t A B)⟩, ⟨row11348 h.agree (rest t A B), row11502 h.agree (rest t A B)⟩⟩, ⟨⟨row11511 h.agree (rest t A B), row11512 h.agree (rest t A B)⟩, ⟨row11515 h.agree (rest t A B), row11516 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11528 h.agree (rest t A B), row11560 h.agree (rest t A B)⟩, ⟨row11647 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11648 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11649 h.agree (rest t A B), row11650 h.agree (rest t A B)⟩, ⟨row11659 h.agree (rest t A B), row11660 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11668 h.agree (rest t A B), row11746 h.agree (rest t A B)⟩, ⟨row11747 h.agree (rest t A B), row11748 h.agree (rest t A B)⟩⟩, ⟨⟨row11749 h.agree (rest t A B), row11751 h.agree (rest t A B)⟩, ⟨row11754 h.agree (rest t A B), row11767 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11775 h.agree (rest t A B), row11776 h.agree (rest t A B)⟩, ⟨row11881 h.agree (rest t A B), row11882 h.agree (rest t A B)⟩⟩, ⟨⟨row11887 h.agree (rest t A B), row11888 h.agree (rest t A B)⟩, ⟨row11908 h.agree (rest t A B), row11928 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12009 h.agree (rest t A B), row12010 h.agree (rest t A B)⟩, ⟨row12011 h.agree (rest t A B), row12012 h.agree (rest t A B)⟩⟩, ⟨⟨row12141 h.agree (rest t A B), row12142 h.agree (rest t A B)⟩, ⟨row12145 h.agree (rest t A B), row12146 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12165 h.agree (rest t A B), row12166 h.agree (rest t A B)⟩, ⟨row12241 h.agree (rest t A B), row12242 h.agree (rest t A B)⟩⟩, ⟨⟨row12243 h.agree (rest t A B), row12244 h.agree (rest t A B)⟩, ⟨row12247 h.agree (rest t A B), row12257 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12430 h.agree (rest t A B), row12431 h.agree (rest t A B)⟩, ⟨row12432 h.agree (rest t A B), row12434 h.agree (rest t A B)⟩⟩, ⟨⟨row12436 h.agree (rest t A B), row12441 h.agree (rest t A B)⟩, ⟨row12443 h.agree (rest t A B), row12444 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12557 h.agree (rest t A B), row12558 h.agree (rest t A B)⟩, ⟨row12563 h.agree (rest t A B), row12567 h.agree (rest t A B)⟩⟩, ⟨⟨row12568 h.agree (rest t A B), row12577 h.agree (rest t A B)⟩, ⟨row12578 h.agree (rest t A B), row12701 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row12702 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12705 h.agree (rest t A B)⟩, ⟨row12706 h.agree (rest t A B), row12707 h.agree (rest t A B)⟩⟩, ⟨⟨row12708 h.agree (rest t A B), row12807 h.agree (rest t A B)⟩, ⟨row12809 h.agree (rest t A B), row12810 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12811 h.agree (rest t A B), row12812 h.agree (rest t A B)⟩, ⟨row12921 h.agree (rest t A B), row12922 h.agree (rest t A B)⟩⟩, ⟨⟨row12924 h.agree (rest t A B), row12925 h.agree (rest t A B)⟩, ⟨row12926 h.agree (rest t A B), row13044 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13045 h.agree (rest t A B), row13046 h.agree (rest t A B)⟩, ⟨row13146 h.agree (rest t A B), row13147 h.agree (rest t A B)⟩⟩, ⟨⟨row13148 h.agree (rest t A B), row13151 h.agree (rest t A B)⟩, ⟨row13152 h.agree (rest t A B), row13175 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13176 h.agree (rest t A B), row13282 h.agree (rest t A B)⟩, ⟨row13283 h.agree (rest t A B), row13284 h.agree (rest t A B)⟩⟩, ⟨⟨row13286 h.agree (rest t A B), row13289 h.agree (rest t A B)⟩, ⟨row13290 h.agree (rest t A B), row13294 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13296 h.agree (rest t A B), row13297 h.agree (rest t A B)⟩, ⟨row13298 h.agree (rest t A B), row13304 h.agree (rest t A B)⟩⟩, ⟨⟨row13320 h.agree (rest t A B), row13324 h.agree (rest t A B)⟩, ⟨row13330 h.agree (rest t A B), row13441 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13442 h.agree (rest t A B), row13457 h.agree (rest t A B)⟩, ⟨row13458 h.agree (rest t A B), row13459 h.agree (rest t A B)⟩⟩, ⟨⟨row13460 h.agree (rest t A B), row13502 h.agree (rest t A B)⟩, ⟨row13603 h.agree (rest t A B), row13604 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row13605 h.agree (rest t A B), row13606 h.agree (rest t A B)⟩, ⟨row13608 h.agree (rest t A B), row13610 h.agree (rest t A B)⟩⟩, ⟨⟨row13616 h.agree (rest t A B), row13621 h.agree (rest t A B)⟩, ⟨row13622 h.agree (rest t A B), row13705 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row13706 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13708 h.agree (rest t A B)⟩, ⟨row13710 h.agree (rest t A B), row13711 h.agree (rest t A B)⟩⟩, ⟨⟨row13712 h.agree (rest t A B), row13809 h.agree (rest t A B)⟩, ⟨row13810 h.agree (rest t A B), row13887 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13888 h.agree (rest t A B), row14009 h.agree (rest t A B)⟩, ⟨row14010 h.agree (rest t A B), row14012 h.agree (rest t A B)⟩⟩, ⟨⟨row14128 h.agree (rest t A B), row14157 h.agree (rest t A B)⟩, ⟨row14158 h.agree (rest t A B), row14271 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14272 h.agree (rest t A B), row14284 h.agree (rest t A B)⟩, ⟨row14285 h.agree (rest t A B), row14286 h.agree (rest t A B)⟩⟩, ⟨⟨row14375 h.agree (rest t A B), row14376 h.agree (rest t A B)⟩, ⟨row14389 h.agree (rest t A B), row14390 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14393 h.agree (rest t A B), row14410 h.agree (rest t A B)⟩, ⟨row14444 h.agree (rest t A B), row14508 h.agree (rest t A B)⟩⟩, ⟨⟨row14509 h.agree (rest t A B), row14510 h.agree (rest t A B)⟩, ⟨row14515 h.agree (rest t A B), row14519 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14520 h.agree (rest t A B), row14530 h.agree (rest t A B)⟩, ⟨row14531 h.agree (rest t A B), row14532 h.agree (rest t A B)⟩⟩, ⟨⟨row14562 h.agree (rest t A B), row14667 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14668 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14669 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14670 h.agree (rest t A B), row14743 h.agree (rest t A B)⟩, ⟨row14746 h.agree (rest t A B), row14747 h.agree (rest t A B)⟩⟩, ⟨⟨row14748 h.agree (rest t A B), row14841 h.agree (rest t A B)⟩, ⟨row14842 h.agree (rest t A B), row14961 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14962 h.agree (rest t A B), row15077 h.agree (rest t A B)⟩, ⟨row15078 h.agree (rest t A B), row15084 h.agree (rest t A B)⟩⟩, ⟨⟨row15094 h.agree (rest t A B), row15114 h.agree (rest t A B)⟩, ⟨row15187 h.agree (rest t A B), row15188 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15198 h.agree (rest t A B), row15240 h.agree (rest t A B)⟩, ⟨row15335 h.agree (rest t A B), row15336 h.agree (rest t A B)⟩⟩, ⟨⟨row15338 h.agree (rest t A B), row15342 h.agree (rest t A B)⟩, ⟨row15346 h.agree (rest t A B), row15359 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15360 h.agree (rest t A B), row15364 h.agree (rest t A B)⟩, ⟨row15374 h.agree (rest t A B), row15380 h.agree (rest t A B)⟩⟩, ⟨⟨row15503 h.agree (rest t A B), row15504 h.agree (rest t A B)⟩, ⟨row15506 h.agree (rest t A B), row15518 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15524 h.agree (rest t A B), row15617 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15618 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15619 h.agree (rest t A B)⟩⟩, ⟨⟨row15620 h.agree (rest t A B), row15621 h.agree (rest t A B)⟩, ⟨row15622 h.agree (rest t A B), row15624 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15625 h.agree (rest t A B), row15626 h.agree (rest t A B)⟩, ⟨row15637 h.agree (rest t A B), row15638 h.agree (rest t A B)⟩⟩, ⟨⟨row15720 h.agree (rest t A B), row15721 h.agree (rest t A B)⟩, ⟨row15722 h.agree (rest t A B), row15723 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15727 h.agree (rest t A B), row15728 h.agree (rest t A B)⟩, ⟨row15732 h.agree (rest t A B), row15734 h.agree (rest t A B)⟩⟩, ⟨⟨row15735 h.agree (rest t A B), row15736 h.agree (rest t A B)⟩, ⟨row15738 h.agree (rest t A B), row15742 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15743 h.agree (rest t A B), row15887 h.agree (rest t A B)⟩, ⟨row15888 h.agree (rest t A B), row15899 h.agree (rest t A B)⟩⟩, ⟨⟨row15900 h.agree (rest t A B), row15902 h.agree (rest t A B)⟩, ⟨row16001 h.agree (rest t A B), row16002 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16003 h.agree (rest t A B), row16005 h.agree (rest t A B)⟩, ⟨row16006 h.agree (rest t A B), row16030 h.agree (rest t A B)⟩⟩, ⟨⟨row16123 h.agree (rest t A B), row16124 h.agree (rest t A B)⟩, ⟨row16135 h.agree (rest t A B), row16136 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16141 h.agree (rest t A B), row16142 h.agree (rest t A B)⟩, ⟨row16241 h.agree (rest t A B), row16242 h.agree (rest t A B)⟩⟩, ⟨⟨row16267 h.agree (rest t A B), row16268 h.agree (rest t A B)⟩, ⟨row16269 h.agree (rest t A B), row16270 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row16271 h.agree (rest t A B), row16272 h.agree (rest t A B)⟩, ⟨row16316 h.agree (rest t A B), row16421 h.agree (rest t A B)⟩⟩, ⟨⟨row16422 h.agree (rest t A B), row16423 h.agree (rest t A B)⟩, ⟨row16424 h.agree (rest t A B), row16427 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16428 h.agree (rest t A B), row16433 h.agree (rest t A B)⟩, ⟨row16435 h.agree (rest t A B), row16437 h.agree (rest t A B)⟩⟩, ⟨⟨row16443 h.agree (rest t A B), row16444 h.agree (rest t A B)⟩, ⟨row16450 h.agree (rest t A B), row16537 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16538 h.agree (rest t A B), row16549 h.agree (rest t A B)⟩, ⟨row16550 h.agree (rest t A B), row16551 h.agree (rest t A B)⟩⟩, ⟨⟨row16552 h.agree (rest t A B), row16566 h.agree (rest t A B)⟩, ⟨row16578 h.agree (rest t A B), row16641 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row16642 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16645 h.agree (rest t A B)⟩, ⟨row16646 h.agree (rest t A B), row16726 h.agree (rest t A B)⟩⟩, ⟨⟨row16727 h.agree (rest t A B), row16728 h.agree (rest t A B)⟩, ⟨row16730 h.agree (rest t A B), row16819 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16820 h.agree (rest t A B), row16931 h.agree (rest t A B)⟩, ⟨row16932 h.agree (rest t A B), row17038 h.agree (rest t A B)⟩⟩, ⟨⟨row17039 h.agree (rest t A B), row17040 h.agree (rest t A B)⟩, ⟨row17150 h.agree (rest t A B), row17155 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17156 h.agree (rest t A B), row17158 h.agree (rest t A B)⟩, ⟨row17162 h.agree (rest t A B), row17302 h.agree (rest t A B)⟩⟩, ⟨⟨row17311 h.agree (rest t A B), row17312 h.agree (rest t A B)⟩, ⟨row17461 h.agree (rest t A B), row17462 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17472 h.agree (rest t A B), row17478 h.agree (rest t A B)⟩, ⟨row17563 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17564 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17574 h.agree (rest t A B), row17575 h.agree (rest t A B)⟩, ⟨row17576 h.agree (rest t A B), row17675 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17676 h.agree (rest t A B), row17753 h.agree (rest t A B)⟩, ⟨row17754 h.agree (rest t A B), row17865 h.agree (rest t A B)⟩⟩, ⟨⟨row17866 h.agree (rest t A B), row17868 h.agree (rest t A B)⟩, ⟨row17978 h.agree (rest t A B), row17983 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row18016 h.agree (rest t A B), row18022 h.agree (rest t A B)⟩, ⟨row18129 h.agree (rest t A B), row18130 h.agree (rest t A B)⟩⟩, ⟨⟨row18138 h.agree (rest t A B), row18144 h.agree (rest t A B)⟩, ⟨row18275 h.agree (rest t A B), row18276 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18409 h.agree (rest t A B), row18410 h.agree (rest t A B)⟩, ⟨row18527 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18528 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row18535 h.agree (rest t A B), row18536 h.agree (rest t A B)⟩, ⟨row18537 h.agree (rest t A B), row18538 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18621 h.agree (rest t A B), row18622 h.agree (rest t A B)⟩, ⟨row18626 h.agree (rest t A B), row18631 h.agree (rest t A B)⟩⟩, ⟨⟨row18632 h.agree (rest t A B), row18731 h.agree (rest t A B)⟩, ⟨row18732 h.agree (rest t A B), row18736 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18738 h.agree (rest t A B), row18742 h.agree (rest t A B)⟩, ⟨row18749 h.agree (rest t A B), row18846 h.agree (rest t A B)⟩⟩, ⟨⟨row18847 h.agree (rest t A B), row18848 h.agree (rest t A B)⟩, ⟨row18851 h.agree (rest t A B), row18853 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18854 h.agree (rest t A B), row18860 h.agree (rest t A B)⟩, ⟨row18868 h.agree (rest t A B), row18869 h.agree (rest t A B)⟩⟩, ⟨⟨row18878 h.agree (rest t A B), row18882 h.agree (rest t A B)⟩, ⟨row18884 h.agree (rest t A B), row19005 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19006 h.agree (rest t A B), row19007 h.agree (rest t A B)⟩, ⟨row19013 h.agree (rest t A B), row19014 h.agree (rest t A B)⟩⟩, ⟨⟨row19020 h.agree (rest t A B), row19109 h.agree (rest t A B)⟩, ⟨row19110 h.agree (rest t A B), row19111 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19112 h.agree (rest t A B), row19128 h.agree (rest t A B)⟩, ⟨row19131 h.agree (rest t A B), row19132 h.agree (rest t A B)⟩⟩, ⟨⟨row19231 h.agree (rest t A B), row19232 h.agree (rest t A B)⟩, ⟨row19237 h.agree (rest t A B), row19253 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19254 h.agree (rest t A B), row19361 h.agree (rest t A B)⟩, ⟨row19362 h.agree (rest t A B), row19389 h.agree (rest t A B)⟩⟩, ⟨⟨row19391 h.agree (rest t A B), row19392 h.agree (rest t A B)⟩, ⟨row19393 h.agree (rest t A B), row19394 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row19535 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19536 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20407 h.agree (rest t A B), row20408 h.agree (rest t A B)⟩⟩, ⟨⟨row20416 h.agree (rest t A B), row20509 h.agree (rest t A B)⟩, ⟨row20510 h.agree (rest t A B), row20606 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20611 h.agree (rest t A B), row20612 h.agree (rest t A B)⟩, ⟨row20626 h.agree (rest t A B), row20628 h.agree (rest t A B)⟩⟩, ⟨⟨row20775 h.agree (rest t A B), row20776 h.agree (rest t A B)⟩, ⟨row20781 h.agree (rest t A B), row20782 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20909 h.agree (rest t A B), row20910 h.agree (rest t A B)⟩, ⟨row21034 h.agree (rest t A B), row21035 h.agree (rest t A B)⟩⟩, ⟨⟨row21036 h.agree (rest t A B), row21046 h.agree (rest t A B)⟩, ⟨row21170 h.agree (rest t A B), row21171 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21172 h.agree (rest t A B), row21176 h.agree (rest t A B)⟩, ⟨row21323 h.agree (rest t A B), row21324 h.agree (rest t A B)⟩⟩, ⟨⟨row21411 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21412 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row21433 h.agree (rest t A B), row21434 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21526 h.agree (rest t A B), row21528 h.agree (rest t A B)⟩, ⟨row21529 h.agree (rest t A B), row21530 h.agree (rest t A B)⟩⟩, ⟨⟨row21676 h.agree (rest t A B), row21677 h.agree (rest t A B)⟩, ⟨row21678 h.agree (rest t A B), row21688 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21783 h.agree (rest t A B), row21784 h.agree (rest t A B)⟩, ⟨row21925 h.agree (rest t A B), row21926 h.agree (rest t A B)⟩⟩, ⟨⟨row22045 h.agree (rest t A B), row22046 h.agree (rest t A B)⟩, ⟨row22047 h.agree (rest t A B), row22053 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22058 h.agree (rest t A B), row22069 h.agree (rest t A B)⟩, ⟨row22070 h.agree (rest t A B), row22083 h.agree (rest t A B)⟩⟩, ⟨⟨row22084 h.agree (rest t A B), row22219 h.agree (rest t A B)⟩, ⟨row22220 h.agree (rest t A B), row22336 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22345 h.agree (rest t A B), row22346 h.agree (rest t A B)⟩, ⟨row22351 h.agree (rest t A B), row22352 h.agree (rest t A B)⟩⟩, ⟨⟨row22427 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22428 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22429 h.agree (rest t A B), row22430 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row22431 h.agree (rest t A B), row22432 h.agree (rest t A B)⟩, ⟨row22513 h.agree (rest t A B), row22514 h.agree (rest t A B)⟩⟩, ⟨⟨row22515 h.agree (rest t A B), row22519 h.agree (rest t A B)⟩, ⟨row22520 h.agree (rest t A B), row22613 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22614 h.agree (rest t A B), row22615 h.agree (rest t A B)⟩, ⟨row22616 h.agree (rest t A B), row22617 h.agree (rest t A B)⟩⟩, ⟨⟨row22618 h.agree (rest t A B), row22727 h.agree (rest t A B)⟩, ⟨row22728 h.agree (rest t A B), row22729 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22730 h.agree (rest t A B), row22744 h.agree (rest t A B)⟩, ⟨row22835 h.agree (rest t A B), row22836 h.agree (rest t A B)⟩⟩, ⟨⟨row22849 h.agree (rest t A B), row22850 h.agree (rest t A B)⟩, ⟨row22955 h.agree (rest t A B), row22956 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22957 h.agree (rest t A B), row22958 h.agree (rest t A B)⟩, ⟨row22961 h.agree (rest t A B), row22962 h.agree (rest t A B)⟩⟩, ⟨⟨row22970 h.agree (rest t A B), row22971 h.agree (rest t A B)⟩, ⟨row22972 h.agree (rest t A B), row23090 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row23091 h.agree (rest t A B), row23092 h.agree (rest t A B)⟩, ⟨row23096 h.agree (rest t A B), row23105 h.agree (rest t A B)⟩⟩, ⟨⟨row23106 h.agree (rest t A B), row23107 h.agree (rest t A B)⟩, ⟨row23108 h.agree (rest t A B), row23121 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23225 h.agree (rest t A B), row23226 h.agree (rest t A B)⟩, ⟨row23227 h.agree (rest t A B), row23228 h.agree (rest t A B)⟩⟩, ⟨⟨row23234 h.agree (rest t A B), row23235 h.agree (rest t A B)⟩, ⟨row23236 h.agree (rest t A B), row23239 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23240 h.agree (rest t A B), row23241 h.agree (rest t A B)⟩, ⟨row23242 h.agree (rest t A B), row23325 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row23326 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23331 h.agree (rest t A B)⟩, ⟨row23332 h.agree (rest t A B), row23333 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23334 h.agree (rest t A B), row23344 h.agree (rest t A B)⟩, ⟨row23411 h.agree (rest t A B), row23412 h.agree (rest t A B)⟩⟩, ⟨⟨row23413 h.agree (rest t A B), row23414 h.agree (rest t A B)⟩, ⟨row23415 h.agree (rest t A B), row23416 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row23513 h.agree (rest t A B), row23514 h.agree (rest t A B)⟩, ⟨row23515 h.agree (rest t A B), row23516 h.agree (rest t A B)⟩⟩, ⟨⟨row23517 h.agree (rest t A B), row23518 h.agree (rest t A B)⟩, ⟨row23538 h.agree (rest t A B), row23627 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23628 h.agree (rest t A B), row23629 h.agree (rest t A B)⟩, ⟨row23630 h.agree (rest t A B), row23737 h.agree (rest t A B)⟩⟩, ⟨⟨row23738 h.agree (rest t A B), row23739 h.agree (rest t A B)⟩, ⟨row23740 h.agree (rest t A B), row23748 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23758 h.agree (rest t A B), row23761 h.agree (rest t A B)⟩, ⟨row23762 h.agree (rest t A B), row23861 h.agree (rest t A B)⟩⟩, ⟨⟨row23862 h.agree (rest t A B), row23864 h.agree (rest t A B)⟩, ⟨row23865 h.agree (rest t A B), row23872 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23877 h.agree (rest t A B), row23878 h.agree (rest t A B)⟩, ⟨row23999 h.agree (rest t A B), row24000 h.agree (rest t A B)⟩⟩, ⟨⟨row24001 h.agree (rest t A B), row24002 h.agree (rest t A B)⟩, ⟨row24003 h.agree (rest t A B), row24004 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24006 h.agree (rest t A B), row24010 h.agree (rest t A B)⟩, ⟨row24017 h.agree (rest t A B), row24031 h.agree (rest t A B)⟩⟩, ⟨⟨row24034 h.agree (rest t A B), row24143 h.agree (rest t A B)⟩, ⟨row24144 h.agree (rest t A B), row24157 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24158 h.agree (rest t A B), row24167 h.agree (rest t A B)⟩, ⟨row24168 h.agree (rest t A B), row24257 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row24258 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24260 h.agree (rest t A B)⟩, ⟨row24261 h.agree (rest t A B), row24262 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24343 h.agree (rest t A B), row24344 h.agree (rest t A B)⟩, ⟨row24345 h.agree (rest t A B), row24346 h.agree (rest t A B)⟩⟩, ⟨⟨row24439 h.agree (rest t A B), row24440 h.agree (rest t A B)⟩, ⟨row24441 h.agree (rest t A B), row24523 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24524 h.agree (rest t A B), row24525 h.agree (rest t A B)⟩, ⟨row24526 h.agree (rest t A B), row24649 h.agree (rest t A B)⟩⟩, ⟨⟨row24650 h.agree (rest t A B), row24666 h.agree (rest t A B)⟩, ⟨row24694 h.agree (rest t A B), row24767 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row24769 h.agree (rest t A B), row24770 h.agree (rest t A B)⟩, ⟨row24773 h.agree (rest t A B), row24774 h.agree (rest t A B)⟩⟩, ⟨⟨row24919 h.agree (rest t A B), row24920 h.agree (rest t A B)⟩, ⟨row24921 h.agree (rest t A B), row24922 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24942 h.agree (rest t A B), row25013 h.agree (rest t A B)⟩, ⟨row25015 h.agree (rest t A B), row25016 h.agree (rest t A B)⟩⟩, ⟨⟨row25036 h.agree (rest t A B), row25039 h.agree (rest t A B)⟩, ⟨row25147 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25148 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row25149 h.agree (rest t A B), row25151 h.agree (rest t A B)⟩, ⟨row25160 h.agree (rest t A B), row25162 h.agree (rest t A B)⟩⟩, ⟨⟨row25265 h.agree (rest t A B), row25266 h.agree (rest t A B)⟩, ⟨row25267 h.agree (rest t A B), row25282 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25337 h.agree (rest t A B), row25338 h.agree (rest t A B)⟩, ⟨row25339 h.agree (rest t A B), row25350 h.agree (rest t A B)⟩⟩, ⟨⟨row25352 h.agree (rest t A B), row25481 h.agree (rest t A B)⟩, ⟨row25482 h.agree (rest t A B), row25495 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25496 h.agree (rest t A B), row25631 h.agree (rest t A B)⟩, ⟨row25632 h.agree (rest t A B), row25634 h.agree (rest t A B)⟩⟩, ⟨⟨row25755 h.agree (rest t A B), row25767 h.agree (rest t A B)⟩, ⟨row25768 h.agree (rest t A B), row25786 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25865 h.agree (rest t A B), row25866 h.agree (rest t A B)⟩, ⟨row25867 h.agree (rest t A B), row25868 h.agree (rest t A B)⟩⟩, ⟨⟨row25983 h.agree (rest t A B), row25984 h.agree (rest t A B)⟩, ⟨row25985 h.agree (rest t A B), row26000 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26001 h.agree (rest t A B), row26009 h.agree (rest t A B)⟩, ⟨row26097 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26098 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row26099 h.agree (rest t A B), row26100 h.agree (rest t A B)⟩, ⟨row26104 h.agree (rest t A B), row26109 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26110 h.agree (rest t A B), row26117 h.agree (rest t A B)⟩, ⟨row26118 h.agree (rest t A B), row26135 h.agree (rest t A B)⟩⟩, ⟨⟨row26136 h.agree (rest t A B), row26197 h.agree (rest t A B)⟩, ⟨row26198 h.agree (rest t A B), row26213 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row26214 h.agree (rest t A B), row26215 h.agree (rest t A B)⟩, ⟨row26216 h.agree (rest t A B), row26315 h.agree (rest t A B)⟩⟩, ⟨⟨row26316 h.agree (rest t A B), row26317 h.agree (rest t A B)⟩, ⟨row26318 h.agree (rest t A B), row26319 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26323 h.agree (rest t A B), row26324 h.agree (rest t A B)⟩, ⟨row26325 h.agree (rest t A B), row26326 h.agree (rest t A B)⟩⟩, ⟨⟨row26425 h.agree (rest t A B), row26426 h.agree (rest t A B)⟩, ⟨row26441 h.agree (rest t A B), row26442 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26443 h.agree (rest t A B), row26444 h.agree (rest t A B)⟩, ⟨row26473 h.agree (rest t A B), row26597 h.agree (rest t A B)⟩⟩, ⟨⟨row26598 h.agree (rest t A B), row26599 h.agree (rest t A B)⟩, ⟨row26600 h.agree (rest t A B), row26723 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26724 h.agree (rest t A B), row26725 h.agree (rest t A B)⟩, ⟨row26726 h.agree (rest t A B), row26729 h.agree (rest t A B)⟩⟩, ⟨⟨row26730 h.agree (rest t A B), row26733 h.agree (rest t A B)⟩, ⟨row26736 h.agree (rest t A B), row26739 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26740 h.agree (rest t A B), row26851 h.agree (rest t A B)⟩, ⟨row26852 h.agree (rest t A B), row26863 h.agree (rest t A B)⟩⟩, ⟨⟨row26864 h.agree (rest t A B), row26866 h.agree (rest t A B)⟩, ⟨row26871 h.agree (rest t A B), row26872 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26969 h.agree (rest t A B), row26971 h.agree (rest t A B)⟩, ⟨row26972 h.agree (rest t A B), row26973 h.agree (rest t A B)⟩⟩, ⟨⟨row26974 h.agree (rest t A B), row26975 h.agree (rest t A B)⟩, ⟨row26976 h.agree (rest t A B), row26980 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26985 h.agree (rest t A B), row26988 h.agree (rest t A B)⟩, ⟨row26992 h.agree (rest t A B), row27002 h.agree (rest t A B)⟩⟩, ⟨⟨row27004 h.agree (rest t A B), row27009 h.agree (rest t A B)⟩, ⟨row27109 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27110 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row27115 h.agree (rest t A B), row27116 h.agree (rest t A B)⟩, ⟨row27127 h.agree (rest t A B), row27193 h.agree (rest t A B)⟩⟩, ⟨⟨row27194 h.agree (rest t A B), row27195 h.agree (rest t A B)⟩, ⟨row27196 h.agree (rest t A B), row27291 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row27292 h.agree (rest t A B), row27293 h.agree (rest t A B)⟩, ⟨row27377 h.agree (rest t A B), row27378 h.agree (rest t A B)⟩⟩, ⟨⟨row27379 h.agree (rest t A B), row27380 h.agree (rest t A B)⟩, ⟨row27489 h.agree (rest t A B), row27490 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27491 h.agree (rest t A B), row27492 h.agree (rest t A B)⟩, ⟨row27499 h.agree (rest t A B), row27631 h.agree (rest t A B)⟩⟩, ⟨⟨row27632 h.agree (rest t A B), row27634 h.agree (rest t A B)⟩, ⟨row27741 h.agree (rest t A B), row27742 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27743 h.agree (rest t A B), row27744 h.agree (rest t A B)⟩, ⟨row27753 h.agree (rest t A B), row27761 h.agree (rest t A B)⟩⟩, ⟨⟨row27876 h.agree (rest t A B), row27893 h.agree (rest t A B)⟩, ⟨row27894 h.agree (rest t A B), row27985 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row27986 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27987 h.agree (rest t A B)⟩, ⟨row27988 h.agree (rest t A B), row27991 h.agree (rest t A B)⟩⟩, ⟨⟨row27992 h.agree (rest t A B), row28063 h.agree (rest t A B)⟩, ⟨row28064 h.agree (rest t A B), row28065 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row28066 h.agree (rest t A B), row28067 h.agree (rest t A B)⟩, ⟨row28068 h.agree (rest t A B), row28073 h.agree (rest t A B)⟩⟩, ⟨⟨row28075 h.agree (rest t A B), row28076 h.agree (rest t A B)⟩, ⟨row28171 h.agree (rest t A B), row28172 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28173 h.agree (rest t A B), row28174 h.agree (rest t A B)⟩, ⟨row28176 h.agree (rest t A B), row28273 h.agree (rest t A B)⟩⟩, ⟨⟨row28274 h.agree (rest t A B), row28275 h.agree (rest t A B)⟩, ⟨row28276 h.agree (rest t A B), row28279 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row28280 h.agree (rest t A B), row28283 h.agree (rest t A B)⟩, ⟨row28285 h.agree (rest t A B), row28286 h.agree (rest t A B)⟩⟩, ⟨⟨row28289 h.agree (rest t A B), row28425 h.agree (rest t A B)⟩, ⟨row28426 h.agree (rest t A B), row28427 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28428 h.agree (rest t A B), row28445 h.agree (rest t A B)⟩, ⟨row28446 h.agree (rest t A B), row28541 h.agree (rest t A B)⟩⟩, ⟨⟨row28542 h.agree (rest t A B), row28543 h.agree (rest t A B)⟩, ⟨row28544 h.agree (rest t A B), row28558 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row28669 h.agree (rest t A B), row28670 h.agree (rest t A B)⟩, ⟨row28671 h.agree (rest t A B), row28679 h.agree (rest t A B)⟩⟩, ⟨⟨row28680 h.agree (rest t A B), row28781 h.agree (rest t A B)⟩, ⟨row28782 h.agree (rest t A B), row28791 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28792 h.agree (rest t A B), row28809 h.agree (rest t A B)⟩, ⟨row28810 h.agree (rest t A B), row28813 h.agree (rest t A B)⟩⟩, ⟨⟨row28814 h.agree (rest t A B), row28917 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row28918 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row28919 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row28920 h.agree (rest t A B), row28941 h.agree (rest t A B)⟩, ⟨row28942 h.agree (rest t A B), row28943 h.agree (rest t A B)⟩⟩, ⟨⟨row28944 h.agree (rest t A B), row29025 h.agree (rest t A B)⟩, ⟨row29026 h.agree (rest t A B), row29031 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29032 h.agree (rest t A B), row29145 h.agree (rest t A B)⟩, ⟨row29146 h.agree (rest t A B), row29147 h.agree (rest t A B)⟩⟩, ⟨⟨row29148 h.agree (rest t A B), row29149 h.agree (rest t A B)⟩, ⟨row29150 h.agree (rest t A B), row29293 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row29294 h.agree (rest t A B), row29296 h.agree (rest t A B)⟩, ⟨row29297 h.agree (rest t A B), row29298 h.agree (rest t A B)⟩⟩, ⟨⟨row29301 h.agree (rest t A B), row29425 h.agree (rest t A B)⟩, ⟨row29426 h.agree (rest t A B), row29427 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29428 h.agree (rest t A B), row29432 h.agree (rest t A B)⟩, ⟨row29433 h.agree (rest t A B), row29435 h.agree (rest t A B)⟩⟩, ⟨⟨row29438 h.agree (rest t A B), row29441 h.agree (rest t A B)⟩, ⟨row29543 h.agree (rest t A B), row29544 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29545 h.agree (rest t A B), row29546 h.agree (rest t A B)⟩, ⟨row29657 h.agree (rest t A B), row29658 h.agree (rest t A B)⟩⟩, ⟨⟨row29659 h.agree (rest t A B), row29660 h.agree (rest t A B)⟩, ⟨row29666 h.agree (rest t A B), row29669 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29672 h.agree (rest t A B), row29787 h.agree (rest t A B)⟩, ⟨row29788 h.agree (rest t A B), row29807 h.agree (rest t A B)⟩⟩, ⟨⟨row29808 h.agree (rest t A B), row29813 h.agree (rest t A B)⟩, ⟨row29814 h.agree (rest t A B), row29909 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row29910 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row29921 h.agree (rest t A B)⟩, ⟨row29933 h.agree (rest t A B), row29934 h.agree (rest t A B)⟩⟩, ⟨⟨row30007 h.agree (rest t A B), row30008 h.agree (rest t A B)⟩, ⟨row30009 h.agree (rest t A B), row30010 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30021 h.agree (rest t A B), row30147 h.agree (rest t A B)⟩, ⟨row30148 h.agree (rest t A B), row30217 h.agree (rest t A B)⟩⟩, ⟨⟨row30218 h.agree (rest t A B), row30219 h.agree (rest t A B)⟩, ⟨row30223 h.agree (rest t A B), row30229 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30351 h.agree (rest t A B), row30352 h.agree (rest t A B)⟩, ⟨row30355 h.agree (rest t A B), row30356 h.agree (rest t A B)⟩⟩, ⟨⟨row30376 h.agree (rest t A B), row30501 h.agree (rest t A B)⟩, ⟨row30502 h.agree (rest t A B), row30504 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30566 h.agree (rest t A B), row30643 h.agree (rest t A B)⟩, ⟨row30644 h.agree (rest t A B), row30645 h.agree (rest t A B)⟩⟩, ⟨⟨row30646 h.agree (rest t A B), row30656 h.agree (rest t A B)⟩, ⟨row30752 h.agree (rest t A B), row30771 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row30772 h.agree (rest t A B), row30775 h.agree (rest t A B)⟩, ⟨row30875 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30876 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨c30885 h, c30887 h⟩, ⟨c30889 h, c30890 h⟩⟩⟩, ⟨⟨⟨c30891, c30892⟩, ⟨c30893, c30894⟩⟩, ⟨⟨c30896, c30900⟩, ⟨c30901 h, c30902⟩⟩⟩⟩, ⟨⟨⟨⟨c30903 h, c30904⟩, ⟨c30905 h, c30906⟩⟩, ⟨⟨c30908, c30909⟩, ⟨c30911, c30912⟩⟩⟩, ⟨⟨⟨c30913, c30916 h⟩, ⟨c30918 h, c30919⟩⟩, ⟨⟨c30920 h, c30921 h⟩, ⟨c30922, c30923⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨c30924, c30925⟩, ⟨c30931, c30932 h⟩⟩, ⟨⟨c30933, c30934 h⟩, ⟨c30935, c30936 h⟩⟩⟩, ⟨⟨⟨c30937, c30939⟩, ⟨c30940, c30941⟩⟩, ⟨⟨c30942, c30943⟩, ⟨c30944, c30946⟩⟩⟩⟩, ⟨⟨⟨⟨c30947 h, c30948⟩, ⟨c30949 h, c30950⟩⟩, ⟨⟨c30951 h, c30952 h⟩, ⟨c30953, c30954⟩⟩⟩, ⟨⟨⟨c30955, c30956⟩, ⟨c30958, c30959⟩⟩, ⟨⟨c30962, c30964⟩, ⟨c30966, c30967 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30968, c30970⟩, ⟨c30974, c30978 h⟩⟩, ⟨⟨c30980 h, c30981⟩, ⟨c30982 h, c30983 h⟩⟩⟩, ⟨⟨⟨c30984, c30985⟩, ⟨c30986, c30987⟩⟩, ⟨⟨c30988, c30989⟩, ⟨c30990, c30993⟩⟩⟩⟩, ⟨⟨⟨⟨c30994 h, c30995⟩, ⟨c30996 h, c30997⟩⟩, ⟨⟨c30998 h, c30999⟩, ⟨c31001, c31005⟩⟩⟩, ⟨⟨⟨c31021 h, c31022 h⟩, ⟨c31023, c31024⟩⟩, ⟨⟨c31025, c31026⟩, ⟨c31028, c31029⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31032, c31033 h⟩, ⟨c31034, c31035 h⟩⟩, ⟨⟨c31036, c31037 h⟩, ⟨c31038, c31042⟩⟩⟩, ⟨⟨⟨c31043, c31045⟩, ⟨c31047, c31049⟩⟩, ⟨⟨c31051, c31052 h⟩, ⟨c31053 h, c31054⟩⟩⟩⟩, ⟨⟨⟨⟨c31055, c31056⟩, ⟨c31057, c31060⟩⟩, ⟨⟨c31061, c31063⟩, ⟨c31065, c31067⟩⟩⟩, ⟨⟨⟨c31068 h, c31069⟩, ⟨c31073, c31074⟩⟩, ⟨⟨c31076, c31078⟩, ⟨c31079 h, c31080⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31081 h, c31082⟩, ⟨c31083 h, c31085 h⟩⟩, ⟨⟨c31087 h, c31088 h⟩, ⟨c31090, c31091⟩⟩⟩, ⟨⟨⟨c31094, c31095⟩, ⟨c31096, c31098⟩⟩, ⟨⟨c31100, c31102⟩, ⟨c31103 h, c31104⟩⟩⟩⟩, ⟨⟨⟨⟨c31105, c31106⟩, ⟨c31107, c31108⟩⟩, ⟨⟨c31110, c31111⟩, ⟨c31113, c31115⟩⟩⟩, ⟨⟨⟨c31117, c31118 h⟩, ⟨c31119 h, c31120⟩⟩, ⟨⟨c31121, c31122⟩, ⟨c31124, c31125⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c31126, c31129⟩, ⟨c31130 h, c31131⟩⟩, ⟨⟨c31132 h, c31133⟩, ⟨c31134 h, c31135⟩⟩⟩, ⟨⟨⟨c31136, c31137⟩, ⟨c31138, c31141⟩⟩, ⟨⟨c31142, c31144⟩, ⟨c31146, c31148⟩⟩⟩⟩, ⟨⟨⟨⟨c31157 h, c31158 h⟩, ⟨c31159 h, c31160 h⟩⟩, ⟨⟨c31161 h, c31162 h⟩, ⟨c31165, c31166⟩⟩⟩, ⟨⟨⟨c31169 h, c31172 h⟩, ⟨c31174, c31181⟩⟩, ⟨⟨c31188, c31192⟩, ⟨c31193, c31194⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31196, c31198⟩, ⟨c31201, c31202⟩⟩, ⟨⟨c31204, c31205⟩, ⟨c31206, c31209 h⟩⟩⟩, ⟨⟨⟨c31211 h, c31212⟩, ⟨c31213, c31215⟩⟩, ⟨⟨c31216 h, c31219 h⟩, ⟨c31221, c31222 h⟩⟩⟩⟩, ⟨⟨⟨⟨c31224, c31228⟩, ⟨c31231, c31235⟩⟩, ⟨⟨c31239, c31241⟩, ⟨c31243, c31245⟩⟩⟩, ⟨⟨⟨c31248, c31249⟩, ⟨c31251, c31253⟩⟩, ⟨⟨c31256 h, c31258 h⟩, ⟨c31262, c31264⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31267, c31268⟩, ⟨c31271 h, c31273⟩⟩, ⟨⟨c31274 h, c31275⟩, ⟨c31276, c31281⟩⟩⟩, ⟨⟨⟨c31283, c31288⟩, ⟨c31290, c31294⟩⟩, ⟨⟨c31295, c31298⟩, ⟨c31300, c31303 h⟩⟩⟩⟩, ⟨⟨⟨⟨c31304 h, c31305 h⟩, ⟨c31306, c31307⟩⟩, ⟨⟨c31309, c31311⟩, ⟨c31314, c31315⟩⟩⟩, ⟨⟨⟨c31317, c31318 h⟩, ⟨c31321 h, c31323⟩⟩, ⟨⟨c31324 h, c31326⟩, ⟨c31330, c31333⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31337, c31341⟩, ⟨c31342, c31343⟩⟩, ⟨⟨c31345, c31347⟩, ⟨c31349, c31350 h⟩⟩⟩, ⟨⟨⟨c31351 h, c31352 h⟩, ⟨c31356, c31361⟩⟩, ⟨⟨c31392, c31398 h⟩, ⟨c31403, c31409⟩⟩⟩⟩, ⟨⟨⟨⟨c31412 h, c31414⟩, ⟨c31416, c31422⟩⟩, ⟨⟨c31429, c31435⟩, ⟨c31439, c31445 h⟩⟩⟩, ⟨⟨⟨c31447, c31448⟩, ⟨c31450, c31451⟩⟩, ⟨⟨c31452, c31454⟩, ⟨c31455 h, c31456 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31457 h, c31458⟩, ⟨c31459, c31461⟩⟩, ⟨⟨c31462, c31463⟩, ⟨c31466 h, c31467 h⟩⟩⟩, ⟨⟨⟨c31468 h, c31469⟩, ⟨c31470, c31472⟩⟩, ⟨⟨c31474, c31475⟩, ⟨c31477 h, c31478 h⟩⟩⟩⟩, ⟨⟨⟨⟨c31479 h, c31480⟩, ⟨c31481, c31483⟩⟩, ⟨⟨c31485, c31486⟩, ⟨c31488 h, c31489 h⟩⟩⟩, ⟨⟨⟨c31490 h, c31494⟩, ⟨c31502, c31507⟩⟩, ⟨⟨c31537 h, c31539⟩, ⟨c31541, c31547⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31549, c31554⟩, ⟨c31555, c31558 h⟩⟩, ⟨⟨c31560, c31562⟩, ⟨c31563, c31564 h⟩⟩⟩, ⟨⟨⟨c31565, c31566⟩, ⟨c31568, c31569⟩⟩, ⟨⟨c31570, c31572⟩, ⟨c31573, c31575⟩⟩⟩⟩, ⟨⟨⟨c31576, c31577⟩, ⟨c31579, c31581⟩⟩, ⟨c31582 h, c31584 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39596
