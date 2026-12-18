import Section6Pilot.Attach102178
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch13
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble102178
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask102178 Attach102178 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 743 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,6⟩
  | 744 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 2
  | 745 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 5
  | 746 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,2,5⟩
  | 749 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,6⟩
  | 750 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 2
  | 751 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 5
  | 755 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,4,5⟩
  | 758 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,6⟩
  | 759 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,6⟩ 4
  | 760 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,6⟩ 5
  | 761 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,4,5⟩
  | 762 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 2
  | 763 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 6
  | 764 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,6⟩
  | 767 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩
  | 770 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,5⟩
  | 771 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 3
  | 772 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 6
  | 773 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩
  | 774 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 2
  | 775 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 5
  | 776 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩
  | 777 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 3
  | 778 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 6
  | 779 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,5⟩
  | 780 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 2
  | 781 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 6
  | 782 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩
  | 785 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩
  | 788 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩
  | 791 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,1⟩
  | 794 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,0⟩
  | 795 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 1
  | 796 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 4
  | 797 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,1⟩
  | 798 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,1⟩ 0
  | 799 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,1⟩ 3
  | 800 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,0⟩
  | 803 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,1⟩
  | 806 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,0⟩
  | 807 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 1
  | 808 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 3
  | 809 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,1⟩
  | 810 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 0
  | 811 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 4
  | 812 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,0⟩
  | 815 => endFull t A B {0,1,3} {2,5,6} 4 2
  | 822 => ordFull t A {0,1,3} {2,5,6} 4 5
  | 823 => ordFull t A {0,1,3} {2,5,6} 4 6
  | 824 => endFull t B A {0,1,3} {2,5,6} 4 2
  | 825 => endC1 t A {0,1,3} {2,5,6} 4 2
  | 826 => endC2 t B A {0,1,3} {2,5,6} 4 2 0
  | 827 => endC2 t B A {0,1,3} {2,5,6} 4 2 1
  | 828 => endC2 t B A {0,1,3} {2,5,6} 4 2 3
  | 829 => False
  | 830 => endC3b t B A {0,1,3} {2,5,6} 4 2
  | 831 => ordFull t B {0,1,3} {2,5,6} 4 5
  | 832 => ordFull t B {0,1,3} {2,5,6} 4 6
  | 833 => ordFull t A {2,5,6} {0,1,3} 4 0
  | 834 => ordFull t A {2,5,6} {0,1,3} 4 1
  | 835 => endFull t A B {2,5,6} {0,1,3} 4 3
  | 836 => endC1 t B {2,5,6} {0,1,3} 4 3
  | 837 => endC2 t A B {2,5,6} {0,1,3} 4 3 2
  | 838 => endC2 t A B {2,5,6} {0,1,3} 4 3 5
  | 839 => endC2 t A B {2,5,6} {0,1,3} 4 3 6
  | 840 => False
  | 841 => endC3b t A B {2,5,6} {0,1,3} 4 3
  | 842 => ordFull t B {2,5,6} {0,1,3} 4 0
  | 843 => ordFull t B {2,5,6} {0,1,3} 4 1
  | 844 => endFull t B A {2,5,6} {0,1,3} 4 3
  | 845 => endC1 t A {2,5,6} {0,1,3} 4 3
  | 846 => endC2 t B A {2,5,6} {0,1,3} 4 3 2
  | 847 => endC2 t B A {2,5,6} {0,1,3} 4 3 5
  | 848 => endC2 t B A {2,5,6} {0,1,3} 4 3 6
  | 849 => False
  | 850 => endC3b t B A {2,5,6} {0,1,3} 4 3
  | 851 => endFull t A B {0,1,3} {4,5,6} 2 4
  | 858 => ordFull t A {0,1,3} {4,5,6} 2 5
  | 859 => ordFull t A {0,1,3} {4,5,6} 2 6
  | 869 => ordFull t A {4,5,6} {0,1,3} 2 1
  | 870 => ordFull t B {4,5,6} {0,1,3} 2 1
  | 871 => endFull t A B {0,1,4} {2,5,6} 3 2
  | 872 => endC1 t B {0,1,4} {2,5,6} 3 2
  | 873 => endC2 t A B {0,1,4} {2,5,6} 3 2 0
  | 874 => endC2 t A B {0,1,4} {2,5,6} 3 2 1
  | 875 => endC2 t A B {0,1,4} {2,5,6} 3 2 4
  | 876 => False
  | 877 => endC3b t A B {0,1,4} {2,5,6} 3 2
  | 878 => ordFull t A {0,1,4} {2,5,6} 3 5
  | 879 => ordFull t A {0,1,4} {2,5,6} 3 6
  | 880 => endFull t B A {0,1,4} {2,5,6} 3 2
  | 881 => endC1 t A {0,1,4} {2,5,6} 3 2
  | 882 => endC2 t B A {0,1,4} {2,5,6} 3 2 0
  | 883 => endC2 t B A {0,1,4} {2,5,6} 3 2 1
  | 884 => endC2 t B A {0,1,4} {2,5,6} 3 2 4
  | 885 => False
  | 886 => endC3b t B A {0,1,4} {2,5,6} 3 2
  | 887 => ordFull t B {0,1,4} {2,5,6} 3 5
  | 888 => ordFull t B {0,1,4} {2,5,6} 3 6
  | 889 => ordFull t A {2,5,6} {0,1,4} 3 0
  | 890 => ordFull t A {2,5,6} {0,1,4} 3 1
  | 891 => endFull t A B {2,5,6} {0,1,4} 3 4
  | 892 => endC1 t B {2,5,6} {0,1,4} 3 4
  | 893 => endC2 t A B {2,5,6} {0,1,4} 3 4 2
  | 894 => endC2 t A B {2,5,6} {0,1,4} 3 4 5
  | 895 => endC2 t A B {2,5,6} {0,1,4} 3 4 6
  | 896 => False
  | 897 => endC3b t A B {2,5,6} {0,1,4} 3 4
  | 898 => ordFull t B {2,5,6} {0,1,4} 3 0
  | 899 => ordFull t B {2,5,6} {0,1,4} 3 1
  | 900 => endFull t B A {2,5,6} {0,1,4} 3 4
  | 901 => endC1 t A {2,5,6} {0,1,4} 3 4
  | 902 => endC2 t B A {2,5,6} {0,1,4} 3 4 2
  | 903 => endC2 t B A {2,5,6} {0,1,4} 3 4 5
  | 904 => endC2 t B A {2,5,6} {0,1,4} 3 4 6
  | 905 => False
  | 906 => endC3b t B A {2,5,6} {0,1,4} 3 4
  | 925 => ordFull t A {3,5,6} {0,1,4} 2 1
  | 926 => ordFull t B {3,5,6} {0,1,4} 2 1
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach102178.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach102178.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach102178.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach102178.val Selector.valuation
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
    v t A B 743 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,6⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,2,5⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,6⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,4,5⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,6⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,6⟩ 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,6⟩ 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,4,5⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,6⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,5⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,5⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

private theorem aux788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 788 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 788 (by decide)]
  rfl

private theorem aux791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 791 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,1⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 791 (by decide)]
  rfl

private theorem aux794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 794 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,0⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 794 (by decide)]
  rfl

private theorem aux795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 795 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 795 (by decide)]
  rfl

private theorem aux796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 796 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 796 (by decide)]
  rfl

private theorem aux797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 797 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,1⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 797 (by decide)]
  rfl

private theorem aux798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 798 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,1⟩ 0 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 798 (by decide)]
  rfl

private theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,1⟩ 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

private theorem aux800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 800 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,0⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 800 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,1⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,0⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

private theorem aux808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 808 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 808 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,1⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 810 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 0 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 810 (by decide)]
  rfl

private theorem aux811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 811 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 811 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,0⟩ := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ endFull t A B {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 822 ↔ ordFull t A {0,1,3} {2,5,6} 4 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 822 (by decide)]
  rfl

private theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ ordFull t A {0,1,3} {2,5,6} 4 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ endFull t B A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 825 ↔ endC1 t A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 825 (by decide)]
  rfl

private theorem aux826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 826 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 0 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 826 (by decide)]
  rfl

private theorem aux827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 827 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 827 (by decide)]
  rfl

private theorem aux828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 828 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 828 (by decide)]
  rfl

private theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ False := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ endC3b t B A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 831 ↔ ordFull t B {0,1,3} {2,5,6} 4 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 831 (by decide)]
  rfl

private theorem aux832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 832 ↔ ordFull t B {0,1,3} {2,5,6} 4 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 832 (by decide)]
  rfl

private theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ ordFull t A {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

private theorem aux834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 834 ↔ ordFull t A {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 834 (by decide)]
  rfl

private theorem aux835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 835 ↔ endFull t A B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 835 (by decide)]
  rfl

private theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ endC1 t B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

private theorem aux837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 837 ↔ endC2 t A B {2,5,6} {0,1,3} 4 3 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 837 (by decide)]
  rfl

private theorem aux838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 838 ↔ endC2 t A B {2,5,6} {0,1,3} 4 3 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 838 (by decide)]
  rfl

private theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ endC2 t A B {2,5,6} {0,1,3} 4 3 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

private theorem aux840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 840 ↔ False := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 840 (by decide)]
  rfl

private theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ endC3b t A B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

private theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ ordFull t B {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

private theorem aux843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 843 ↔ ordFull t B {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 843 (by decide)]
  rfl

private theorem aux844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 844 ↔ endFull t B A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 844 (by decide)]
  rfl

private theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ endC1 t A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

private theorem aux846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 846 ↔ endC2 t B A {2,5,6} {0,1,3} 4 3 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 846 (by decide)]
  rfl

private theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ endC2 t B A {2,5,6} {0,1,3} 4 3 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

private theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ endC2 t B A {2,5,6} {0,1,3} 4 3 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

private theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ False := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

private theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ endC3b t B A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

private theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ endFull t A B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

private theorem aux858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 858 ↔ ordFull t A {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 858 (by decide)]
  rfl

private theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

private theorem aux869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 869 ↔ ordFull t A {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 869 (by decide)]
  rfl

private theorem aux870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 870 ↔ ordFull t B {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 870 (by decide)]
  rfl

private theorem aux871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 871 ↔ endFull t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 871 (by decide)]
  rfl

private theorem aux872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 872 ↔ endC1 t B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 872 (by decide)]
  rfl

private theorem aux873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 873 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 0 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 873 (by decide)]
  rfl

private theorem aux874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 874 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 874 (by decide)]
  rfl

private theorem aux875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 875 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 875 (by decide)]
  rfl

private theorem aux876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 876 ↔ False := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 876 (by decide)]
  rfl

private theorem aux877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 877 ↔ endC3b t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 877 (by decide)]
  rfl

private theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ ordFull t A {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

private theorem aux879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 879 ↔ ordFull t A {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 879 (by decide)]
  rfl

private theorem aux880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 880 ↔ endFull t B A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 880 (by decide)]
  rfl

private theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ endC1 t A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

private theorem aux882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 882 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 0 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 882 (by decide)]
  rfl

private theorem aux883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 883 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 883 (by decide)]
  rfl

private theorem aux884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 884 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 884 (by decide)]
  rfl

private theorem aux885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 885 ↔ False := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 885 (by decide)]
  rfl

private theorem aux886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 886 ↔ endC3b t B A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 886 (by decide)]
  rfl

private theorem aux887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 887 ↔ ordFull t B {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 887 (by decide)]
  rfl

private theorem aux888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 888 ↔ ordFull t B {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 888 (by decide)]
  rfl

private theorem aux889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 889 ↔ ordFull t A {2,5,6} {0,1,4} 3 0 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 889 (by decide)]
  rfl

private theorem aux890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 890 ↔ ordFull t A {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 890 (by decide)]
  rfl

private theorem aux891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 891 ↔ endFull t A B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 891 (by decide)]
  rfl

private theorem aux892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 892 ↔ endC1 t B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 892 (by decide)]
  rfl

private theorem aux893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 893 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 893 (by decide)]
  rfl

private theorem aux894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 894 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 894 (by decide)]
  rfl

private theorem aux895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 895 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 895 (by decide)]
  rfl

private theorem aux896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 896 ↔ False := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 896 (by decide)]
  rfl

private theorem aux897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 897 ↔ endC3b t A B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 897 (by decide)]
  rfl

private theorem aux898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 898 ↔ ordFull t B {2,5,6} {0,1,4} 3 0 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 898 (by decide)]
  rfl

private theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ ordFull t B {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

private theorem aux900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 900 ↔ endFull t B A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 900 (by decide)]
  rfl

private theorem aux901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 901 ↔ endC1 t A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 901 (by decide)]
  rfl

private theorem aux902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 902 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 2 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 902 (by decide)]
  rfl

private theorem aux903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 903 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 5 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 903 (by decide)]
  rfl

private theorem aux904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 904 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 6 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 904 (by decide)]
  rfl

private theorem aux905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 905 ↔ False := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 905 (by decide)]
  rfl

private theorem aux906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 906 ↔ endC3b t B A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 906 (by decide)]
  rfl

private theorem aux925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 925 ↔ ordFull t A {3,5,6} {0,1,4} 2 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 925 (by decide)]
  rfl

private theorem aux926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 926 ↔ ordFull t B {3,5,6} {0,1,4} 2 1 := by
  unfold v Attach102178.val Selector.valuation
  rw [Membership.selector 926 (by decide)]
  rfl

private theorem c31541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 743 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux743.mpr h3)

private theorem c31544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat false 79 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat false 64 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨2,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,5,4,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux744.mp p).1)

private theorem c31554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux745.mp p).1)

private theorem c31556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 744 → ¬ v t A B 745 → ¬ v t A B 124 → False := by
  intro p n0 n1 nb
  rcases (aux743.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux744.mpr hp)
  · exact n1 (aux745.mpr hq)

private theorem c31557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 746 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face ⟨4,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux746.mpr h3)

private theorem c31558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨4,6,2,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 125 → ¬ v t A B 131 → ¬ v t A B 126 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 125 → ¬ v t A B 131 → ¬ v t A B 124 → ¬ v t A B 749 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux749.mpr h3)

private theorem c31574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.paint ⟨2,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 203 → False := by
  intro p deny
  exact deny ((litPat true 79 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 188 → False := by
  intro p deny
  exact deny ((litPat true 64 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.paint ⟨2,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 202 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,5,4,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux750.mp p).1)

private theorem c31585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux751.mp p).1)

private theorem c31587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 750 → ¬ v t A B 751 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux749.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux750.mpr hp)
  · exact n1 (aux751.mpr hq)

private theorem c31603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 755 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux755.mpr h3)

private theorem c31606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,4,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c31609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.paint ⟨2,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c31610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat false 80 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 758 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux758.mpr h3)

private theorem c31629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨4,5,2,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux759.mp p).1)

private theorem c31631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨4,5,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux760.mp p).1)

private theorem c31633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 759 → ¬ v t A B 760 → ¬ v t A B 128 → False := by
  intro p n0 n1 nb
  rcases (aux758.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux759.mpr hp)
  · exact n1 (aux760.mpr hq)

private theorem c31634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 127 → ¬ v t A B 129 → ¬ v t A B 130 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 127 → ¬ v t A B 129 → ¬ v t A B 124 → ¬ v t A B 761 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux761.mpr h3)

private theorem c31637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 207 → False := by
  intro p deny
  exact deny ((litPat true 83 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 192 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 204 → False := by
  intro p deny
  exact deny ((litPat true 80 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 189 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux762.mp p).1)

private theorem c31647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux763.mp p).1)

private theorem c31649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 762 → ¬ v t A B 763 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux761.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux762.mpr hp)
  · exact n1 (aux763.mpr hq)

private theorem c31650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 127 → ¬ v t A B 130 → ¬ v t A B 128 → ¬ v t A B 764 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux764.mpr h3)

private theorem c31652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 206 → False := by
  intro p deny
  exact deny ((litPat true 82 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨4,5,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux764.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 204 → False := by
  intro p deny
  exact deny ((litPat true 80 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨4,5,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux764.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 12 → ¬ v t A B 18 → ¬ v t A B 13 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 12 → ¬ v t A B 18 → ¬ v t A B 11 → ¬ v t A B 767 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux767.mpr h3)

private theorem c31667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.paint ⟨2,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat false 99 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat false 89 [0, 1, 2, 3, 0, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat false 98 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat false 88 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 12 → ¬ v t A B 13 → ¬ v t A B 15 → ¬ v t A B 770 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face ⟨3,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux770.mpr h3)

private theorem c31691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux771.mp p).1)

private theorem c31693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux772.mp p).1)

private theorem c31695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 771 → ¬ v t A B 772 → ¬ v t A B 138 → False := by
  intro p n0 n1 nb
  rcases (aux770.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux771.mpr hp)
  · exact n1 (aux772.mpr hq)

private theorem c31696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 135 → ¬ v t A B 141 → ¬ v t A B 136 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 135 → ¬ v t A B 141 → ¬ v t A B 134 → ¬ v t A B 773 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux773.mpr h3)

private theorem c31698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.paint ⟨2,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 223 → False := by
  intro p deny
  exact deny ((litPat true 99 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 213 → False := by
  intro p deny
  exact deny ((litPat true 89 [0, 1, 2, 3, 0, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 222 → False := by
  intro p deny
  exact deny ((litPat true 98 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 212 → False := by
  intro p deny
  exact deny ((litPat true 88 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,5,3,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux774.mp p).1)

private theorem c31709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨2,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux775.mp p).1)

private theorem c31711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 774 → ¬ v t A B 775 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux773.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux774.mpr hp)
  · exact n1 (aux775.mpr hq)

private theorem c31712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 135 → ¬ v t A B 136 → ¬ v t A B 138 → ¬ v t A B 776 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face ⟨3,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux776.mpr h3)

private theorem c31713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat true 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨3,6,2,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux777.mp p).1)

private theorem c31724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux778.mp p).1)

private theorem c31726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 777 → ¬ v t A B 778 → ¬ v t A B 15 → False := by
  intro p n0 n1 nb
  rcases (aux776.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux777.mpr hp)
  · exact n1 (aux778.mpr hq)

private theorem c31727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 14 → ¬ v t A B 16 → ¬ v t A B 17 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide)
    ((litPat false 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 14 → ¬ v t A B 16 → ¬ v t A B 11 → ¬ v t A B 779 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux779.mpr h3)

private theorem c31730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat false 103 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,3,5⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat false 100 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat false 90 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux780.mp p).1)

private theorem c31740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux781.mp p).1)

private theorem c31742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 780 → ¬ v t A B 781 → ¬ v t A B 134 → False := by
  intro p n0 n1 nb
  rcases (aux779.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux780.mpr hp)
  · exact n1 (aux781.mpr hq)

private theorem c31743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 14 → ¬ v t A B 17 → ¬ v t A B 15 → ¬ v t A B 782 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux782.mpr h3)

private theorem c31744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 137 → ¬ v t A B 139 → ¬ v t A B 140 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 137 → ¬ v t A B 139 → ¬ v t A B 134 → ¬ v t A B 785 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux785.mpr h3)

private theorem c31761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 227 → False := by
  intro p deny
  exact deny ((litPat true 103 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 217 → False := by
  intro p deny
  exact deny ((litPat true 93 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,3,5⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c31765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 224 → False := by
  intro p deny
  exact deny ((litPat true 100 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 214 → False := by
  intro p deny
  exact deny ((litPat true 90 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 137 → ¬ v t A B 140 → ¬ v t A B 138 → ¬ v t A B 788 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux788.mpr h3)

private theorem c31776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 226 → False := by
  intro p deny
  exact deny ((litPat true 102 [0, 1, 2, 3, 1, 3, 4] (TradeIndex.paint ⟨3,5,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 224 → False := by
  intro p deny
  exact deny ((litPat true 100 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨3,5,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 38 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((litPat false 37 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 161 → ¬ v t A B 190 → False := by
  intro p deny
  exact deny ((litPat true 66 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((litPat true 37 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 43 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat false 91 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((litPat false 42 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 166 → ¬ v t A B 215 → False := by
  intro p deny
  exact deny ((litPat true 91 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((litPat true 42 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 58 → ¬ v t A B 98 → ¬ v t A B 63 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,4⟩) h (by decide) (by decide)
    ((litPat false 57 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 97 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 62 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 58 → ¬ v t A B 98 → ¬ v t A B 1 → ¬ v t A B 791 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 57 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 97 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux791.mpr h3)

private theorem c31799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.paint ⟨3,0,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c31802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat false 64 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨3,0,4,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c31805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨3,0,4,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 58 → ¬ v t A B 63 → ¬ v t A B 11 → ¬ v t A B 794 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 57 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 62 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux794.mpr h3)

private theorem c31816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat false 103 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨4,1,3,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux794.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c31820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨4,1,3,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux794.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨4,1,3,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux794.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat false 87 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.armFace ⟨4,1,3,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux795.mp p).1)

private theorem c31825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨4,1,3,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux796.mp p).1)

private theorem c31827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 795 → ¬ v t A B 796 → ¬ v t A B 134 → False := by
  intro p n0 n1 nb
  rcases (aux794.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux796.mpr hp)
  · exact n0 (aux795.mpr hq)

private theorem c31828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 181 → ¬ v t A B 221 → ¬ v t A B 186 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide)
    ((litPat true 57 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 97 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 62 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 181 → ¬ v t A B 221 → ¬ v t A B 124 → ¬ v t A B 797 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 57 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 97 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux797.mpr h3)

private theorem c31830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 186 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.paint ⟨3,0,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 194 → False := by
  intro p deny
  exact deny ((litPat true 70 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨3,0,4,1⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c31836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 182 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨3,0,4,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 201 → False := by
  intro p deny
  exact deny ((litPat true 77 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.armFace ⟨3,0,4,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux798.mp p).1)

private theorem c31841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨3,0,4,1⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux799.mp p).1)

private theorem c31843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 798 → ¬ v t A B 799 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux797.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux799.mpr hp)
  · exact n0 (aux798.mpr hq)

private theorem c31844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 181 → ¬ v t A B 186 → ¬ v t A B 134 → ¬ v t A B 800 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 57 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 62 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux800.mpr h3)

private theorem c31845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 221 → False := by
  intro p deny
  exact deny ((litPat true 97 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.paint ⟨4,1,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 223 → False := by
  intro p deny
  exact deny ((litPat true 99 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨4,1,3,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c31851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨4,1,3,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 182 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨4,1,3,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 73 → ¬ v t A B 78 → ¬ v t A B 88 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,3⟩) h (by decide) (by decide)
    ((litPat false 72 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 77 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 87 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 73 → ¬ v t A B 78 → ¬ v t A B 11 → ¬ v t A B 803 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 72 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 77 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux803.mpr h3)

private theorem c31862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat false 95 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨4,0,3,1⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c31863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c31867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 74 → False := by
  intro p deny
  exact deny ((litPat false 73 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨4,0,3,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 73 → ¬ v t A B 88 → ¬ v t A B 1 → ¬ v t A B 806 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 72 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 87 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux806.mpr h3)

private theorem c31879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat false 79 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c31882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨3,1,4,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.armFace ⟨3,1,4,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux807.mp p).1)

private theorem c31887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨3,1,4,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux808.mp p).1)

private theorem c31889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 807 → ¬ v t A B 808 → ¬ v t A B 124 → False := by
  intro p n0 n1 nb
  rcases (aux806.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux808.mpr hp)
  · exact n0 (aux807.mpr hq)

private theorem c31890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 196 → ¬ v t A B 201 → ¬ v t A B 211 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,3⟩) h.flip (by decide) (by decide)
    ((litPat true 72 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 77 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 87 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 196 → ¬ v t A B 201 → ¬ v t A B 134 → ¬ v t A B 809 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 72 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 77 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux809.mpr h3)

private theorem c31892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 211 → False := by
  intro p deny
  exact deny ((litPat true 87 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.paint ⟨4,0,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 213 → False := by
  intro p deny
  exact deny ((litPat true 89 [0, 1, 2, 3, 0, 2, 4] (TradeIndex.paint ⟨4,0,3,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c31898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 198 → False := by
  intro p deny
  exact deny ((litPat true 74 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 197 → False := by
  intro p deny
  exact deny ((litPat true 73 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨4,0,3,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 221 → False := by
  intro p deny
  exact deny ((litPat true 97 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.armFace ⟨4,0,3,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux810.mp p).1)

private theorem c31903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 811 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨4,0,3,1⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux811.mp p).1)

private theorem c31905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 810 → ¬ v t A B 811 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux809.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux811.mpr hp)
  · exact n0 (aux810.mpr hq)

private theorem c31906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 196 → ¬ v t A B 211 → ¬ v t A B 124 → ¬ v t A B 812 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 72 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 87 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux812.mpr h3)

private theorem c31910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 203 → False := by
  intro p deny
  exact deny ((litPat true 79 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c31913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 198 → False := by
  intro p deny
  exact deny ((litPat true 74 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨3,1,4,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c31914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 197 → False := by
  intro p deny
  exact deny ((litPat true 73 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c31921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,3} {2,5,6} 4 2 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 3] rfl (by decide +kernel))

private theorem c31922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 124 → ¬ v t A B 130 → ¬ v t A B 126 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,3} {2,5,6} 4 2 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 3] rfl (by decide +kernel))

private theorem c31923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 1 → ¬ v t A B 78 → ¬ v t A B 63 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 77 62 {2,5,6} {0,1,3} 4 3 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 2, 2] rfl (by decide +kernel))

private theorem c31924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 124 → ¬ v t A B 201 → ¬ v t A B 186 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 77 62 {2,5,6} {0,1,3} 4 3 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 2, 2] rfl (by decide +kernel))

private theorem c31926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 128 → ¬ v t A B 131 → ¬ v t A B 129 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 7 5 {0,1,3} {4,5,6} 2 4 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 3] rfl (by decide +kernel))

private theorem c31927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 11 → ¬ v t A B 17 → ¬ v t A B 13 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 16 12 {0,1,4} {2,5,6} 3 2 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 3] rfl (by decide +kernel))

private theorem c31928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 134 → ¬ v t A B 140 → ¬ v t A B 136 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 16 12 {0,1,4} {2,5,6} 3 2 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 3] rfl (by decide +kernel))

private theorem c31929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 11 → ¬ v t A B 98 → ¬ v t A B 88 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 97 87 {2,5,6} {0,1,4} 3 4 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 2, 2] rfl (by decide +kernel))

private theorem c31930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 134 → ¬ v t A B 221 → ¬ v t A B 211 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 97 87 {2,5,6} {0,1,4} 3 4 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 2, 2] rfl (by decide +kernel))

private theorem c31932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 138 → ¬ v t A B 141 → ¬ v t A B 139 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 14 17 15 {0,1,4} {3,5,6} 2 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 3] rfl (by decide +kernel))

private theorem c31933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux815.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 822 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux822.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 822 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux822.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 822 → ¬ v t A B 63 → False := by
  intro p deny
  have mem := ((aux822.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux823.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux823.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 63 → False := by
  intro p deny
  have mem := ((aux823.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux823.mp p).2.1 3 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide,
      show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {0,1} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 1 → ¬ v t A B 815 → ¬ v t A B 822 → ¬ v t A B 823 → ¬ v t A B 9 → False := by
  intro p na815 na822 na823 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na815 (aux815.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na822 (aux822.mpr hand)
    · exact na823 (aux823.mpr hand)

private theorem c31978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 1 → ¬ v t A B 815 → ¬ v t A B 822 → ¬ v t A B 823 → ¬ v t A B 7 → False := by
  intro p na815 na822 na823 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
    exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na815 (aux815.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na822 (aux822.mpr hand)
    · exact na823 (aux823.mpr hand)

private theorem c31979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 1 → ¬ v t A B 815 → ¬ v t A B 822 → ¬ v t A B 823 → ¬ v t A B 3 → False := by
  intro p na815 na822 na823 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na815 (aux815.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na822 (aux822.mpr hand)
    · exact na823 (aux823.mpr hand)

private theorem c31980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := (aux824.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 825 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := aux825.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = {4,5,6} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := (aux826.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 826 → ¬ v t A B 5 → ¬ v t A B 82 → False := by
  intro p
  have hw := (aux826.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 0 = Joint.decode 10 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 10 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 82] (by decide +kernel) hw

private theorem c31986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 186 → False := by
  intro p deny
  have mem := (aux827.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 827 → ¬ v t A B 5 → ¬ v t A B 38 → ¬ v t A B 67 → False := by
  intro p
  have hw := (aux827.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 1 = Joint.decode 9 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 9 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 38, 67] (by decide +kernel) hw

private theorem c31989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := (aux828.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 201 → False := by
  intro p; exact (aux829.mp p).elim

private theorem c31994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 186 → False := by
  intro p; exact (aux829.mp p).elim

private theorem c31999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := ((aux830.mp p).1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 186 → False := by
  intro p deny
  have mem := ((aux830.mp p).1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 825 → ¬ v t A B 826 → ¬ v t A B 827 → ¬ v t A B 828 → ¬ v t A B 829 → ¬ v t A B 830 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux824.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux825.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,3} : Finset V), d = 0 ∨ d = 1 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux826.mpr h2)
    · exact n2b (aux827.mpr h2)
    · exact n2c (aux828.mpr h2)
  · exact n3b (aux830.mpr h3)

private theorem c32009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 831 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := ((aux831.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 831 → ¬ v t A B 186 → False := by
  intro p deny
  have mem := ((aux831.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := ((aux832.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 186 → False := by
  intro p deny
  have mem := ((aux832.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := ((aux832.mp p).2.1 1 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide,
      show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 0, 3, 2, 4] rfl {0,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := ((aux832.mp p).2.1 3 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide,
      show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {0,1} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 124 → ¬ v t A B 824 → ¬ v t A B 831 → ¬ v t A B 832 → ¬ v t A B 132 → False := by
  intro p na824 na831 na832 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na824 (aux824.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na831 (aux831.mpr hand)
    · exact na832 (aux832.mpr hand)

private theorem c32025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 124 → ¬ v t A B 824 → ¬ v t A B 831 → ¬ v t A B 832 → ¬ v t A B 130 → False := by
  intro p na824 na831 na832 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
    exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na824 (aux824.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na831 (aux831.mpr hand)
    · exact na832 (aux832.mpr hand)

private theorem c32026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 124 → ¬ v t A B 824 → ¬ v t A B 831 → ¬ v t A B 832 → ¬ v t A B 126 → False := by
  intro p na824 na831 na832 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na824 (aux824.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na831 (aux831.mpr hand)
    · exact na832 (aux832.mpr hand)

private theorem c32027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := (aux833.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux833.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux833.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux833.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → v t A B 73 → ¬ v t A B 10 → False := by
  intro p hd deny
  have htr : triple t A {2,5,6} (({0,1,3} : Finset V).erase 0) {4,0} := by
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide,
        show ({4,0} : Finset V) = {0,4} by decide]
    exact (litTriple false 72 (by decide) [0, 1, 2, 1, 0, 2, 2] rfl {2,5,6} {1,3} {0,4} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 9 (by decide) [0, 0, 1, 0, 2, 3, 4] rfl {0,1,3} (by unfold matchesSingle; decide +kernel)).mpr ((aux833.mp p).2.2 htr))

private theorem c32035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 834 → ¬ v t A B 63 → False := by
  intro p deny
  have mem := (aux834.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {2,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 834 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux834.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 834 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux834.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux835.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := aux836.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = {0,1,4} by decide] at mem
  exact deny ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 837 → ¬ v t A B 134 → ¬ v t A B 138 → ¬ v t A B 142 → False := by
  intro p
  have hw := (aux837.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 96 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [134, 138, 142] (by decide +kernel) hw

private theorem c32048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux838.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 839 → ¬ v t A B 134 → ¬ v t A B 135 → ¬ v t A B 136 → False := by
  intro p
  have hw := (aux839.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 6 = Joint.decode 36 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 36 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [134, 135, 136] (by decide +kernel) hw

private theorem c32056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 840 → ¬ v t A B 33 → False := by
  intro p; exact (aux840.mp p).elim

private theorem c32063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux841.mp p).1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 836 → ¬ v t A B 837 → ¬ v t A B 838 → ¬ v t A B 839 → ¬ v t A B 840 → ¬ v t A B 841 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux835.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux836.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux837.mpr h2)
    · exact n2b (aux838.mpr h2)
    · exact n2c (aux839.mpr h2)
  · exact n3b (aux841.mpr h3)

private theorem c32071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 1 → ¬ v t A B 833 → ¬ v t A B 834 → ¬ v t A B 835 → ¬ v t A B 78 → False := by
  intro p na833 na834 na835 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na835 (aux835.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na833 (aux833.mpr hand)
    · exact na834 (aux834.mpr hand)

private theorem c32072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 1 → ¬ v t A B 833 → ¬ v t A B 834 → ¬ v t A B 835 → ¬ v t A B 63 → False := by
  intro p na833 na834 na835 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {2,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na835 (aux835.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na833 (aux833.mpr hand)
    · exact na834 (aux834.mpr hand)

private theorem c32073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 1 → ¬ v t A B 833 → ¬ v t A B 834 → ¬ v t A B 835 → ¬ v t A B 21 → False := by
  intro p na833 na834 na835 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na835 (aux835.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na833 (aux833.mpr hand)
    · exact na834 (aux834.mpr hand)

private theorem c32074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := (aux842.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := ((aux842.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux842.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux842.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 186 → False := by
  intro p deny
  have mem := (aux843.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {2,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 0, 3, 2, 4] rfl {2,5} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := (aux844.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 11 → False := by
  intro p deny
  have mem := aux845.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = {0,1,4} by decide] at mem
  exact deny ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 846 → ¬ v t A B 11 → ¬ v t A B 15 → ¬ v t A B 19 → False := by
  intro p
  have hw := (aux846.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 19 96 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 15, 19] (by decide +kernel) hw

private theorem c32095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := (aux847.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 847 → ¬ v t A B 11 → ¬ v t A B 14 → ¬ v t A B 17 → False := by
  intro p
  have hw := (aux847.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 5 = Joint.decode 68 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 19 68 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 14, 17] (by decide +kernel) hw

private theorem c32098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := (aux848.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := (aux848.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 156 → False := by
  intro p; exact (aux849.mp p).elim

private theorem c32105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 147 → False := by
  intro p; exact (aux849.mp p).elim

private theorem c32106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 126 → False := by
  intro p; exact (aux849.mp p).elim

private theorem c32110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := ((aux850.mp p).1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := ((aux850.mp p).1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux850.mp p).1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 845 → ¬ v t A B 846 → ¬ v t A B 847 → ¬ v t A B 848 → ¬ v t A B 849 → ¬ v t A B 850 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux844.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux845.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux846.mpr h2)
    · exact n2b (aux847.mpr h2)
    · exact n2c (aux848.mpr h2)
  · exact n3b (aux850.mpr h3)

private theorem c32118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 124 → ¬ v t A B 842 → ¬ v t A B 843 → ¬ v t A B 844 → ¬ v t A B 201 → False := by
  intro p na842 na843 na844 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 77 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na844 (aux844.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na842 (aux842.mpr hand)
    · exact na843 (aux843.mpr hand)

private theorem c32119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 124 → ¬ v t A B 842 → ¬ v t A B 843 → ¬ v t A B 844 → ¬ v t A B 186 → False := by
  intro p na842 na843 na844 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 62 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {2,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na844 (aux844.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na842 (aux842.mpr hand)
    · exact na843 (aux843.mpr hand)

private theorem c32120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 124 → ¬ v t A B 842 → ¬ v t A B 843 → ¬ v t A B 844 → ¬ v t A B 144 → False := by
  intro p na842 na843 na844 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na844 (aux844.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na842 (aux842.mpr hand)
    · exact na843 (aux843.mpr hand)

private theorem c32121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux851.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 858 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux858.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 81 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux859.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 81 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 5 → ¬ v t A B 851 → ¬ v t A B 858 → ¬ v t A B 859 → ¬ v t A B 9 → False := by
  intro p na851 na858 na859 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 102178 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 102178 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na851 (aux851.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 102178 2 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na858 (aux858.mpr hand)
    · exact na859 (aux859.mpr hand)

private theorem c32215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 67 → False := by
  intro p deny
  have mem := (aux869.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 66 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 71 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 4 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide,
      show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 70 (by decide) [0, 1, 2, 0, 3, 4, 4] rfl {5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 5 → ¬ v t A B 869 → ¬ v t A B 82 → False := by
  intro p na869 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 81 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na869 (aux869.mpr hand)

private theorem c32224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 5 → ¬ v t A B 869 → ¬ v t A B 67 → False := by
  intro p na869 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 66 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na869 (aux869.mpr hand)

private theorem c32226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := (aux870.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 128 → ¬ v t A B 870 → ¬ v t A B 205 → False := by
  intro p na870 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 81 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na870 (aux870.mpr hand)

private theorem c32235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 128 → ¬ v t A B 870 → ¬ v t A B 190 → False := by
  intro p na870 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 66 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102178 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102178 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na870 (aux870.mpr hand)

private theorem c32237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux871.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := aux872.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = {3,5,6} by decide] at mem
  exact deny ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 873 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := (aux873.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 874 → ¬ v t A B 138 → ¬ v t A B 166 → ¬ v t A B 215 → False := by
  intro p
  have hw := (aux874.mp p).2.2
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 104 by decide,
      show ({0,1,4} : Finset V).erase 1 = Joint.decode 17 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 17 4)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [138, 166, 215] (by decide +kernel) hw

private theorem c32247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 875 → ¬ v t A B 138 → ¬ v t A B 149 → False := by
  intro p
  have hw := (aux875.mp p).2.2
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 104 by decide,
      show ({0,1,4} : Finset V).erase 4 = Joint.decode 3 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 3 4)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 3 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [138, 149] (by decide +kernel) hw

private theorem c32249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 98 → False := by
  intro p; exact (aux876.mp p).elim

private theorem c32256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux877.mp p).1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 872 → ¬ v t A B 873 → ¬ v t A B 874 → ¬ v t A B 875 → ¬ v t A B 876 → ¬ v t A B 877 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux871.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux872.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,4} : Finset V), d = 0 ∨ d = 1 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux873.mpr h2)
    · exact n2b (aux874.mpr h2)
    · exact n2c (aux875.mpr h2)
  · exact n3b (aux877.mpr h3)

private theorem c32266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux878.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux878.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux879.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux879.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux879.mp p).2.1 4 (by decide)).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide,
      show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {0,1} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 11 → ¬ v t A B 871 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 19 → False := by
  intro p na871 na878 na879 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na871 (aux871.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na878 (aux878.mpr hand)
    · exact na879 (aux879.mpr hand)

private theorem c32282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 11 → ¬ v t A B 871 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 17 → False := by
  intro p na871 na878 na879 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {0,1,4} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na871 (aux871.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na878 (aux878.mpr hand)
    · exact na879 (aux879.mpr hand)

private theorem c32284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := (aux880.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := aux881.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = {3,5,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := (aux882.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 883 → ¬ v t A B 15 → ¬ v t A B 43 → ¬ v t A B 92 → False := by
  intro p
  have hw := (aux883.mp p).2.2
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 104 by decide,
      show ({0,1,4} : Finset V).erase 1 = Joint.decode 17 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 17 4)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [15, 43, 92] (by decide +kernel) hw

private theorem c32293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := (aux884.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 885 → ¬ v t A B 221 → False := by
  intro p; exact (aux885.mp p).elim

private theorem c32303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := ((aux886.mp p).1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 881 → ¬ v t A B 882 → ¬ v t A B 883 → ¬ v t A B 884 → ¬ v t A B 885 → ¬ v t A B 886 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux880.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux881.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,4} : Finset V), d = 0 ∨ d = 1 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux882.mpr h2)
    · exact n2b (aux883.mpr h2)
    · exact n2c (aux884.mpr h2)
  · exact n3b (aux886.mpr h3)

private theorem c32312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := (aux887.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {0,1,4} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := ((aux887.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := ((aux887.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {0,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := (aux888.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {0,1,4} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := ((aux888.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := ((aux888.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {0,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 134 → ¬ v t A B 880 → ¬ v t A B 887 → ¬ v t A B 888 → ¬ v t A B 140 → False := by
  intro p na880 na887 na888 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {0,1,4} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na880 (aux880.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na887 (aux887.mpr hand)
    · exact na888 (aux888.mpr hand)

private theorem c32330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 134 → ¬ v t A B 880 → ¬ v t A B 887 → ¬ v t A B 888 → ¬ v t A B 136 → False := by
  intro p na880 na887 na888 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
    exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {0,1,4} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na880 (aux880.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102178 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na887 (aux887.mpr hand)
    · exact na888 (aux888.mpr hand)

private theorem c32331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := (aux889.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux889.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux889.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := (aux890.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 87 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux890.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux890.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux891.mp p).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := aux892.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = {0,1,3} by decide] at mem
  exact deny ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 893 → ¬ v t A B 124 → ¬ v t A B 128 → ¬ v t A B 132 → False := by
  intro p
  have hw := (aux893.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 11 96 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [124, 128, 132] (by decide +kernel) hw

private theorem c32353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 894 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := (aux894.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 894 → ¬ v t A B 124 → ¬ v t A B 127 → ¬ v t A B 130 → False := by
  intro p
  have hw := (aux894.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 5 = Joint.decode 68 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 11 68 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [124, 127, 130] (by decide +kernel) hw

private theorem c32355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := (aux895.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux895.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 895 → ¬ v t A B 124 → ¬ v t A B 125 → ¬ v t A B 126 → False := by
  intro p
  have hw := (aux895.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 6 = Joint.decode 36 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 11 36 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [124, 125, 126] (by decide +kernel) hw

private theorem c32361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 17 → False := by
  intro p; exact (aux896.mp p).elim

private theorem c32362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 24 → False := by
  intro p; exact (aux896.mp p).elim

private theorem c32363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 13 → False := by
  intro p; exact (aux896.mp p).elim

private theorem c32368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 897 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux897.mp p).1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 897 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux897.mp p).1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 897 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux897.mp p).1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 892 → ¬ v t A B 893 → ¬ v t A B 894 → ¬ v t A B 895 → ¬ v t A B 896 → ¬ v t A B 897 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux891.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux892.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux893.mpr h2)
    · exact n2b (aux894.mpr h2)
    · exact n2c (aux895.mpr h2)
  · exact n3b (aux897.mpr h3)

private theorem c32375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 11 → ¬ v t A B 889 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 98 → False := by
  intro p na889 na890 na891 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na891 (aux891.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na889 (aux889.mpr hand)
    · exact na890 (aux890.mpr hand)

private theorem c32376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 11 → ¬ v t A B 889 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 88 → False := by
  intro p na889 na890 na891 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 87 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na891 (aux891.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na889 (aux889.mpr hand)
    · exact na890 (aux890.mpr hand)

private theorem c32377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 11 → ¬ v t A B 889 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 21 → False := by
  intro p na889 na890 na891 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na891 (aux891.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na889 (aux889.mpr hand)
    · exact na890 (aux890.mpr hand)

private theorem c32378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := (aux898.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := ((aux898.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := ((aux898.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := (aux899.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := ((aux899.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := ((aux899.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := ((aux899.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := (aux900.mp p).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 1 → False := by
  intro p deny
  have mem := aux901.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = {0,1,3} by decide] at mem
  exact deny ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 902 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  have hw := (aux902.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 11 96 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 5, 9] (by decide +kernel) hw

private theorem c32399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 903 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := (aux903.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 903 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := (aux903.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 903 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 7 → False := by
  intro p
  have hw := (aux903.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 5 = Joint.decode 68 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 11 68 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 4, 7] (by decide +kernel) hw

private theorem c32402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := (aux904.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := (aux904.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 904 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  have hw := (aux904.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 6 = Joint.decode 36 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 11 36 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 2, 3] (by decide +kernel) hw

private theorem c32407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 905 → ¬ v t A B 156 → False := by
  intro p; exact (aux905.mp p).elim

private theorem c32408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 905 → ¬ v t A B 140 → False := by
  intro p; exact (aux905.mp p).elim

private theorem c32409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 905 → ¬ v t A B 147 → False := by
  intro p; exact (aux905.mp p).elim

private theorem c32410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 905 → ¬ v t A B 136 → False := by
  intro p; exact (aux905.mp p).elim

private theorem c32414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 906 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := ((aux906.mp p).1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 906 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := ((aux906.mp p).1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 906 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := ((aux906.mp p).1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 906 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := ((aux906.mp p).1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 901 → ¬ v t A B 902 → ¬ v t A B 903 → ¬ v t A B 904 → ¬ v t A B 905 → ¬ v t A B 906 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux900.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux901.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux902.mpr h2)
    · exact n2b (aux903.mpr h2)
    · exact n2c (aux904.mpr h2)
  · exact n3b (aux906.mpr h3)

private theorem c32422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 134 → ¬ v t A B 898 → ¬ v t A B 899 → ¬ v t A B 900 → ¬ v t A B 221 → False := by
  intro p na898 na899 na900 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 97 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na900 (aux900.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na898 (aux898.mpr hand)
    · exact na899 (aux899.mpr hand)

private theorem c32423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 134 → ¬ v t A B 898 → ¬ v t A B 899 → ¬ v t A B 900 → ¬ v t A B 211 → False := by
  intro p na898 na899 na900 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na900 (aux900.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na898 (aux898.mpr hand)
    · exact na899 (aux899.mpr hand)

private theorem c32424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 134 → ¬ v t A B 898 → ¬ v t A B 899 → ¬ v t A B 900 → ¬ v t A B 144 → False := by
  intro p na898 na899 na900 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na900 (aux900.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na898 (aux898.mpr hand)
    · exact na899 (aux899.mpr hand)

private theorem c32519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 92 → False := by
  intro p deny
  have mem := (aux925.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 91 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 18 → False := by
  intro p deny
  have mem := ((aux925.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 17 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := ((aux925.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {3,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 15 → ¬ v t A B 925 → ¬ v t A B 102 → False := by
  intro p na925 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 101 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na925 (aux925.mpr hand)

private theorem c32528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 15 → ¬ v t A B 925 → ¬ v t A B 92 → False := by
  intro p na925 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 91 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na925 (aux925.mpr hand)

private theorem c32530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 215 → False := by
  intro p deny
  have mem := (aux926.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 91 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 219 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 3 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide,
      show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 95 (by decide) [0, 1, 2, 3, 0, 4, 4] rfl {5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 17 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 139 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {3,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c32538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 138 → ¬ v t A B 926 → ¬ v t A B 225 → False := by
  intro p na926 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 101 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na926 (aux926.mpr hand)

private theorem c32539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102178) : v t A B 138 → ¬ v t A B 926 → ¬ v t A B 215 → False := by
  intro p na926 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 91 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102178 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102178 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na926 (aux926.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 102178 i j = true) : False := by
  have agree : Realizes G t 102178 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 102178 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R102178.unsat (v t A B) (show R102178.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 9 (by decide)⟩, ⟨no 10 (by decide), no 11 (by decide)⟩⟩, ⟨⟨no 12 (by decide), no 13 (by decide)⟩, ⟨no 14 (by decide), no 15 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 16 (by decide), no 17 (by decide)⟩, ⟨no 18 (by decide), no 20 (by decide)⟩⟩, ⟨⟨no 23 (by decide), no 25 (by decide)⟩, ⟨no 30 (by decide), no 32 (by decide)⟩⟩⟩, ⟨⟨⟨no 57 (by decide), no 58 (by decide)⟩, ⟨no 59 (by decide), no 62 (by decide)⟩⟩, ⟨⟨no 63 (by decide), no 64 (by decide)⟩, ⟨no 65 (by decide), no 66 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 68 (by decide), no 70 (by decide)⟩, ⟨no 72 (by decide), no 73 (by decide)⟩⟩, ⟨⟨no 74 (by decide), no 77 (by decide)⟩, ⟨no 78 (by decide), no 79 (by decide)⟩⟩⟩, ⟨⟨⟨no 80 (by decide), no 81 (by decide)⟩, ⟨no 82 (by decide), no 83 (by decide)⟩⟩, ⟨⟨no 87 (by decide), no 88 (by decide)⟩, ⟨no 89 (by decide), no 90 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 91 (by decide), no 93 (by decide)⟩, ⟨no 95 (by decide), no 97 (by decide)⟩⟩, ⟨⟨no 98 (by decide), no 99 (by decide)⟩, ⟨no 100 (by decide), no 101 (by decide)⟩⟩⟩, ⟨⟨⟨no 102 (by decide), no 103 (by decide)⟩, ⟨row591 h.agree (rest t A B), row592 h.agree (rest t A B)⟩⟩, ⟨⟨row595 h.agree (rest t A B), row596 h.agree (rest t A B)⟩, ⟨row597 h.agree (rest t A B), row599 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row600 h.agree (rest t A B), row601 h.agree (rest t A B)⟩, ⟨row605 h.agree (rest t A B), row613 h.agree (rest t A B)⟩⟩, ⟨⟨row697 h.agree (rest t A B), row698 h.agree (rest t A B)⟩, ⟨row699 h.agree (rest t A B), row700 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row702 h.agree (rest t A B), row721 h.agree (rest t A B)⟩, ⟨row723 h.agree (rest t A B), row791 h.agree (rest t A B)⟩⟩, ⟨⟨row792 h.agree (rest t A B), row793 h.agree (rest t A B)⟩, ⟨row794 h.agree (rest t A B), row795 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row797 h.agree (rest t A B), row803 h.agree (rest t A B)⟩, ⟨row804 h.agree (rest t A B), row807 h.agree (rest t A B)⟩⟩, ⟨⟨row812 h.agree (rest t A B), row823 h.agree (rest t A B)⟩, ⟨row825 h.agree (rest t A B), row833 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row835 h.agree (rest t A B), row836 h.agree (rest t A B)⟩, ⟨row957 h.agree (rest t A B), row958 h.agree (rest t A B)⟩⟩, ⟨⟨row969 h.agree (rest t A B), row971 h.agree (rest t A B)⟩, ⟨row972 h.agree (rest t A B), row973 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row974 h.agree (rest t A B), row984 h.agree (rest t A B)⟩, ⟨row1005 h.agree (rest t A B), row1006 h.agree (rest t A B)⟩⟩, ⟨⟨row1007 h.agree (rest t A B), row1008 h.agree (rest t A B)⟩, ⟨row1123 h.agree (rest t A B), row1124 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1126 h.agree (rest t A B), row1127 h.agree (rest t A B)⟩, ⟨row1128 h.agree (rest t A B), row1135 h.agree (rest t A B)⟩⟩, ⟨⟨row1141 h.agree (rest t A B), row1142 h.agree (rest t A B)⟩, ⟨row1247 h.agree (rest t A B), row1248 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1249 h.agree (rest t A B), row1250 h.agree (rest t A B)⟩, ⟨row1253 h.agree (rest t A B), row1254 h.agree (rest t A B)⟩⟩, ⟨⟨row1255 h.agree (rest t A B), row1256 h.agree (rest t A B)⟩, ⟨row1280 h.agree (rest t A B), row1282 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1359 h.agree (rest t A B), row1360 h.agree (rest t A B)⟩, ⟨row1361 h.agree (rest t A B), row1362 h.agree (rest t A B)⟩⟩, ⟨⟨row1364 h.agree (rest t A B), row1367 h.agree (rest t A B)⟩, ⟨row1368 h.agree (rest t A B), row1371 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1374 h.agree (rest t A B), row1376 h.agree (rest t A B)⟩, ⟨row1379 h.agree (rest t A B), row1383 h.agree (rest t A B)⟩⟩, ⟨⟨row1385 h.agree (rest t A B), row1386 h.agree (rest t A B)⟩, ⟨row1387 h.agree (rest t A B), row1388 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1477 h.agree (rest t A B), row1478 h.agree (rest t A B)⟩, ⟨row1483 h.agree (rest t A B), row1484 h.agree (rest t A B)⟩⟩, ⟨⟨row1485 h.agree (rest t A B), row1486 h.agree (rest t A B)⟩, ⟨row1508 h.agree (rest t A B), row1512 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1593 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1594 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1595 h.agree (rest t A B), row1596 h.agree (rest t A B)⟩⟩, ⟨⟨row1599 h.agree (rest t A B), row1600 h.agree (rest t A B)⟩, ⟨row1602 h.agree (rest t A B), row1610 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1701 h.agree (rest t A B), row1702 h.agree (rest t A B)⟩, ⟨row1703 h.agree (rest t A B), row1704 h.agree (rest t A B)⟩⟩, ⟨⟨row1707 h.agree (rest t A B), row1708 h.agree (rest t A B)⟩, ⟨row1723 h.agree (rest t A B), row1799 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1800 h.agree (rest t A B), row1802 h.agree (rest t A B)⟩, ⟨row1807 h.agree (rest t A B), row1808 h.agree (rest t A B)⟩⟩, ⟨⟨row1818 h.agree (rest t A B), row1826 h.agree (rest t A B)⟩, ⟨row1829 h.agree (rest t A B), row1832 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1859 h.agree (rest t A B), row1961 h.agree (rest t A B)⟩, ⟨row1962 h.agree (rest t A B), row1973 h.agree (rest t A B)⟩⟩, ⟨⟨row1974 h.agree (rest t A B), row1977 h.agree (rest t A B)⟩, ⟨row1978 h.agree (rest t A B), row2001 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2130 h.agree (rest t A B), row2131 h.agree (rest t A B)⟩, ⟨row2132 h.agree (rest t A B), row2139 h.agree (rest t A B)⟩⟩, ⟨⟨row2145 h.agree (rest t A B), row2146 h.agree (rest t A B)⟩, ⟨row2251 h.agree (rest t A B), row2252 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2253 h.agree (rest t A B), row2254 h.agree (rest t A B)⟩, ⟨row2255 h.agree (rest t A B), row2256 h.agree (rest t A B)⟩⟩, ⟨⟨row2282 h.agree (rest t A B), row2363 h.agree (rest t A B)⟩, ⟨row2364 h.agree (rest t A B), row2366 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2368 h.agree (rest t A B), row2370 h.agree (rest t A B)⟩, ⟨row2371 h.agree (rest t A B), row2372 h.agree (rest t A B)⟩⟩, ⟨⟨row2383 h.agree (rest t A B), row2389 h.agree (rest t A B)⟩, ⟨row2390 h.agree (rest t A B), row2481 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2482 h.agree (rest t A B), row2487 h.agree (rest t A B)⟩, ⟨row2489 h.agree (rest t A B), row2490 h.agree (rest t A B)⟩⟩, ⟨⟨row2516 h.agree (rest t A B), row2597 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2598 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3567 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3568 h.agree (rest t A B), row3569 h.agree (rest t A B)⟩, ⟨row3570 h.agree (rest t A B), row3655 h.agree (rest t A B)⟩⟩, ⟨⟨row3656 h.agree (rest t A B), row3657 h.agree (rest t A B)⟩, ⟨row3658 h.agree (rest t A B), row3659 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3690 h.agree (rest t A B), row3773 h.agree (rest t A B)⟩, ⟨row3775 h.agree (rest t A B), row3776 h.agree (rest t A B)⟩⟩, ⟨⟨row3777 h.agree (rest t A B), row3778 h.agree (rest t A B)⟩, ⟨row3780 h.agree (rest t A B), row3871 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3872 h.agree (rest t A B), row3873 h.agree (rest t A B)⟩, ⟨row3874 h.agree (rest t A B), row4027 h.agree (rest t A B)⟩⟩, ⟨⟨row4028 h.agree (rest t A B), row4030 h.agree (rest t A B)⟩, ⟨row4035 h.agree (rest t A B), row4042 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4057 h.agree (rest t A B), row4058 h.agree (rest t A B)⟩, ⟨row4165 h.agree (rest t A B), row4166 h.agree (rest t A B)⟩⟩, ⟨⟨row4167 h.agree (rest t A B), row4168 h.agree (rest t A B)⟩, ⟨row4273 h.agree (rest t A B), row4274 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4275 h.agree (rest t A B), row4276 h.agree (rest t A B)⟩, ⟨row4279 h.agree (rest t A B), row4280 h.agree (rest t A B)⟩⟩, ⟨⟨row4282 h.agree (rest t A B), row4293 h.agree (rest t A B)⟩, ⟨row4298 h.agree (rest t A B), row4315 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4316 h.agree (rest t A B), row4461 h.agree (rest t A B)⟩, ⟨row4462 h.agree (rest t A B), row4465 h.agree (rest t A B)⟩⟩, ⟨⟨row4466 h.agree (rest t A B), row4615 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4616 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5633 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5634 h.agree (rest t A B), row5639 h.agree (rest t A B)⟩, ⟨row5640 h.agree (rest t A B), row5729 h.agree (rest t A B)⟩⟩, ⟨⟨row5730 h.agree (rest t A B), row5732 h.agree (rest t A B)⟩, ⟨row5735 h.agree (rest t A B), row5736 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5875 h.agree (rest t A B), row5876 h.agree (rest t A B)⟩, ⟨row5880 h.agree (rest t A B), row5883 h.agree (rest t A B)⟩⟩, ⟨⟨row5884 h.agree (rest t A B), row5912 h.agree (rest t A B)⟩, ⟨row5996 h.agree (rest t A B), row5997 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5998 h.agree (rest t A B), row6030 h.agree (rest t A B)⟩, ⟨row6108 h.agree (rest t A B), row6111 h.agree (rest t A B)⟩⟩, ⟨⟨row6112 h.agree (rest t A B), row6121 h.agree (rest t A B)⟩, ⟨row6221 h.agree (rest t A B), row6222 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6224 h.agree (rest t A B), row6227 h.agree (rest t A B)⟩, ⟨row6233 h.agree (rest t A B), row6253 h.agree (rest t A B)⟩⟩, ⟨⟨row6266 h.agree (rest t A B), row6407 h.agree (rest t A B)⟩, ⟨row6408 h.agree (rest t A B), row6411 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6412 h.agree (rest t A B), row6426 h.agree (rest t A B)⟩, ⟨row6545 h.agree (rest t A B), row6547 h.agree (rest t A B)⟩⟩, ⟨⟨row6553 h.agree (rest t A B), row6554 h.agree (rest t A B)⟩, ⟨row6560 h.agree (rest t A B), row6572 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6574 h.agree (rest t A B), row6675 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6676 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6677 h.agree (rest t A B)⟩⟩, ⟨⟨row6678 h.agree (rest t A B), row6681 h.agree (rest t A B)⟩, ⟨row6682 h.agree (rest t A B), row6683 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6684 h.agree (rest t A B), row6705 h.agree (rest t A B)⟩, ⟨row6771 h.agree (rest t A B), row6773 h.agree (rest t A B)⟩⟩, ⟨⟨row6774 h.agree (rest t A B), row6775 h.agree (rest t A B)⟩, ⟨row6776 h.agree (rest t A B), row6779 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6780 h.agree (rest t A B), row6877 h.agree (rest t A B)⟩, ⟨row6878 h.agree (rest t A B), row6879 h.agree (rest t A B)⟩⟩, ⟨⟨row6881 h.agree (rest t A B), row6882 h.agree (rest t A B)⟩, ⟨row6883 h.agree (rest t A B), row6884 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6917 h.agree (rest t A B), row6918 h.agree (rest t A B)⟩, ⟨row7019 h.agree (rest t A B), row7020 h.agree (rest t A B)⟩⟩, ⟨⟨row7021 h.agree (rest t A B), row7022 h.agree (rest t A B)⟩, ⟨row7023 h.agree (rest t A B), row7024 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7115 h.agree (rest t A B), row7116 h.agree (rest t A B)⟩, ⟨row7119 h.agree (rest t A B), row7120 h.agree (rest t A B)⟩⟩, ⟨⟨row7123 h.agree (rest t A B), row7124 h.agree (rest t A B)⟩, ⟨row7129 h.agree (rest t A B), row7235 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7236 h.agree (rest t A B), row7237 h.agree (rest t A B)⟩, ⟨row7238 h.agree (rest t A B), row7241 h.agree (rest t A B)⟩⟩, ⟨⟨row7242 h.agree (rest t A B), row7247 h.agree (rest t A B)⟩, ⟨row7248 h.agree (rest t A B), row7250 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7255 h.agree (rest t A B), row7258 h.agree (rest t A B)⟩, ⟨row7262 h.agree (rest t A B), row7267 h.agree (rest t A B)⟩⟩, ⟨⟨row7277 h.agree (rest t A B), row7395 h.agree (rest t A B)⟩, ⟨row7396 h.agree (rest t A B), row7399 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7400 h.agree (rest t A B), row7403 h.agree (rest t A B)⟩, ⟨row7404 h.agree (rest t A B), row7414 h.agree (rest t A B)⟩⟩, ⟨⟨row7551 h.agree (rest t A B), row7552 h.agree (rest t A B)⟩, ⟨row7553 h.agree (rest t A B), row7554 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7556 h.agree (rest t A B), row7559 h.agree (rest t A B)⟩, ⟨row7560 h.agree (rest t A B), row7567 h.agree (rest t A B)⟩⟩, ⟨⟨row7568 h.agree (rest t A B), row7575 h.agree (rest t A B)⟩, ⟨row7578 h.agree (rest t A B), row7671 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row7672 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8689 h.agree (rest t A B)⟩, ⟨row8690 h.agree (rest t A B), row8693 h.agree (rest t A B)⟩⟩, ⟨⟨row8694 h.agree (rest t A B), row8713 h.agree (rest t A B)⟩, ⟨row8785 h.agree (rest t A B), row8786 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8787 h.agree (rest t A B), row8788 h.agree (rest t A B)⟩, ⟨row8790 h.agree (rest t A B), row8827 h.agree (rest t A B)⟩⟩, ⟨⟨row8931 h.agree (rest t A B), row8932 h.agree (rest t A B)⟩, ⟨row8935 h.agree (rest t A B), row8936 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row9051 h.agree (rest t A B), row9052 h.agree (rest t A B)⟩, ⟨row9053 h.agree (rest t A B), row9054 h.agree (rest t A B)⟩⟩, ⟨⟨row9067 h.agree (rest t A B), row9163 h.agree (rest t A B)⟩, ⟨row9164 h.agree (rest t A B), row9167 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9168 h.agree (rest t A B), row9177 h.agree (rest t A B)⟩, ⟨row9178 h.agree (rest t A B), row9277 h.agree (rest t A B)⟩⟩, ⟨⟨row9278 h.agree (rest t A B), row9281 h.agree (rest t A B)⟩, ⟨row9289 h.agree (rest t A B), row9290 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9293 h.agree (rest t A B), row9302 h.agree (rest t A B)⟩, ⟨row9309 h.agree (rest t A B), row9463 h.agree (rest t A B)⟩⟩, ⟨⟨row9464 h.agree (rest t A B), row9467 h.agree (rest t A B)⟩, ⟨row9468 h.agree (rest t A B), row9474 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9481 h.agree (rest t A B), row9601 h.agree (rest t A B)⟩, ⟨row9602 h.agree (rest t A B), row9603 h.agree (rest t A B)⟩⟩, ⟨⟨row9604 h.agree (rest t A B), row9615 h.agree (rest t A B)⟩, ⟨row9627 h.agree (rest t A B), row9629 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9731 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9732 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9735 h.agree (rest t A B), row9736 h.agree (rest t A B)⟩⟩, ⟨⟨row9737 h.agree (rest t A B), row9738 h.agree (rest t A B)⟩, ⟨row9827 h.agree (rest t A B), row9828 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9833 h.agree (rest t A B), row9834 h.agree (rest t A B)⟩, ⟨row9933 h.agree (rest t A B), row9934 h.agree (rest t A B)⟩⟩, ⟨⟨row9935 h.agree (rest t A B), row9936 h.agree (rest t A B)⟩, ⟨row9939 h.agree (rest t A B), row9941 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9942 h.agree (rest t A B), row10075 h.agree (rest t A B)⟩, ⟨row10076 h.agree (rest t A B), row10077 h.agree (rest t A B)⟩⟩, ⟨⟨row10078 h.agree (rest t A B), row10081 h.agree (rest t A B)⟩, ⟨row10082 h.agree (rest t A B), row10171 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10175 h.agree (rest t A B), row10176 h.agree (rest t A B)⟩, ⟨row10186 h.agree (rest t A B), row10194 h.agree (rest t A B)⟩⟩, ⟨⟨row10291 h.agree (rest t A B), row10292 h.agree (rest t A B)⟩, ⟨row10294 h.agree (rest t A B), row10295 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10304 h.agree (rest t A B), row10321 h.agree (rest t A B)⟩, ⟨row10329 h.agree (rest t A B), row10452 h.agree (rest t A B)⟩⟩, ⟨⟨row10455 h.agree (rest t A B), row10456 h.agree (rest t A B)⟩, ⟨row10459 h.agree (rest t A B), row10460 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10469 h.agree (rest t A B), row10470 h.agree (rest t A B)⟩, ⟨row10607 h.agree (rest t A B), row10608 h.agree (rest t A B)⟩⟩, ⟨⟨row10610 h.agree (rest t A B), row10615 h.agree (rest t A B)⟩, ⟨row10631 h.agree (rest t A B), row10633 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10634 h.agree (rest t A B), row10727 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10728 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10734 h.agree (rest t A B)⟩⟩, ⟨⟨row10842 h.agree (rest t A B), row10964 h.agree (rest t A B)⟩, ⟨row11094 h.agree (rest t A B), row11218 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11346 h.agree (rest t A B), row11490 h.agree (rest t A B)⟩, ⟨row11644 h.agree (rest t A B), row11760 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12685 h.agree (rest t A B), row12686 h.agree (rest t A B)⟩, ⟨row12687 h.agree (rest t A B), row12688 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12773 h.agree (rest t A B), row12774 h.agree (rest t A B)⟩, ⟨row12775 h.agree (rest t A B), row12776 h.agree (rest t A B)⟩⟩, ⟨⟨row12781 h.agree (rest t A B), row12891 h.agree (rest t A B)⟩, ⟨row12893 h.agree (rest t A B), row12896 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12897 h.agree (rest t A B), row12898 h.agree (rest t A B)⟩, ⟨row12989 h.agree (rest t A B), row12990 h.agree (rest t A B)⟩⟩, ⟨⟨row12991 h.agree (rest t A B), row12992 h.agree (rest t A B)⟩, ⟨row13153 h.agree (rest t A B), row13154 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13161 h.agree (rest t A B), row13163 h.agree (rest t A B)⟩, ⟨row13164 h.agree (rest t A B), row13175 h.agree (rest t A B)⟩⟩, ⟨⟨row13176 h.agree (rest t A B), row13283 h.agree (rest t A B)⟩, ⟨row13284 h.agree (rest t A B), row13285 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13286 h.agree (rest t A B), row13391 h.agree (rest t A B)⟩, ⟨row13392 h.agree (rest t A B), row13397 h.agree (rest t A B)⟩⟩, ⟨⟨row13398 h.agree (rest t A B), row13400 h.agree (rest t A B)⟩, ⟨row13402 h.agree (rest t A B), row13411 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row13425 h.agree (rest t A B), row13426 h.agree (rest t A B)⟩, ⟨row13433 h.agree (rest t A B), row13579 h.agree (rest t A B)⟩⟩, ⟨⟨row13580 h.agree (rest t A B), row13581 h.agree (rest t A B)⟩, ⟨row13582 h.agree (rest t A B), row13583 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13584 h.agree (rest t A B), row13733 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13734 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14752 h.agree (rest t A B)⟩⟩, ⟨⟨row14753 h.agree (rest t A B), row14754 h.agree (rest t A B)⟩, ⟨row14756 h.agree (rest t A B), row14757 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14758 h.agree (rest t A B), row14776 h.agree (rest t A B)⟩, ⟨row14847 h.agree (rest t A B), row14848 h.agree (rest t A B)⟩⟩, ⟨⟨row14852 h.agree (rest t A B), row14853 h.agree (rest t A B)⟩, ⟨row14854 h.agree (rest t A B), row14866 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14896 h.agree (rest t A B), row14993 h.agree (rest t A B)⟩, ⟨row14994 h.agree (rest t A B), row14996 h.agree (rest t A B)⟩⟩, ⟨⟨row14998 h.agree (rest t A B), row15001 h.agree (rest t A B)⟩, ⟨row15002 h.agree (rest t A B), row15010 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15028 h.agree (rest t A B), row15114 h.agree (rest t A B)⟩, ⟨row15115 h.agree (rest t A B), row15116 h.agree (rest t A B)⟩⟩, ⟨⟨row15117 h.agree (rest t A B), row15118 h.agree (rest t A B)⟩, ⟨row15134 h.agree (rest t A B), row15148 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15225 h.agree (rest t A B), row15226 h.agree (rest t A B)⟩, ⟨row15229 h.agree (rest t A B), row15230 h.agree (rest t A B)⟩⟩, ⟨⟨row15239 h.agree (rest t A B), row15341 h.agree (rest t A B)⟩, ⟨row15342 h.agree (rest t A B), row15345 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15346 h.agree (rest t A B), row15352 h.agree (rest t A B)⟩, ⟨row15383 h.agree (rest t A B), row15526 h.agree (rest t A B)⟩⟩, ⟨⟨row15529 h.agree (rest t A B), row15530 h.agree (rest t A B)⟩, ⟨row15532 h.agree (rest t A B), row15543 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15544 h.agree (rest t A B), row15596 h.agree (rest t A B)⟩, ⟨row15663 h.agree (rest t A B), row15664 h.agree (rest t A B)⟩⟩, ⟨⟨row15666 h.agree (rest t A B), row15672 h.agree (rest t A B)⟩, ⟨row15676 h.agree (rest t A B), row15691 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15748 h.agree (rest t A B), row15793 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15794 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15795 h.agree (rest t A B)⟩⟩, ⟨⟨row15796 h.agree (rest t A B), row15799 h.agree (rest t A B)⟩, ⟨row15800 h.agree (rest t A B), row15801 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15802 h.agree (rest t A B), row15889 h.agree (rest t A B)⟩, ⟨row15891 h.agree (rest t A B), row15892 h.agree (rest t A B)⟩⟩, ⟨⟨row15893 h.agree (rest t A B), row15894 h.agree (rest t A B)⟩, ⟨row15897 h.agree (rest t A B), row15898 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15909 h.agree (rest t A B), row15995 h.agree (rest t A B)⟩, ⟨row15996 h.agree (rest t A B), row15997 h.agree (rest t A B)⟩⟩, ⟨⟨row15999 h.agree (rest t A B), row16000 h.agree (rest t A B)⟩, ⟨row16001 h.agree (rest t A B), row16002 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16137 h.agree (rest t A B), row16138 h.agree (rest t A B)⟩, ⟨row16139 h.agree (rest t A B), row16140 h.agree (rest t A B)⟩⟩, ⟨⟨row16141 h.agree (rest t A B), row16142 h.agree (rest t A B)⟩, ⟨row16234 h.agree (rest t A B), row16237 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16238 h.agree (rest t A B), row16239 h.agree (rest t A B)⟩, ⟨row16244 h.agree (rest t A B), row16247 h.agree (rest t A B)⟩⟩, ⟨⟨row16248 h.agree (rest t A B), row16353 h.agree (rest t A B)⟩, ⟨row16354 h.agree (rest t A B), row16356 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16359 h.agree (rest t A B), row16360 h.agree (rest t A B)⟩, ⟨row16365 h.agree (rest t A B), row16366 h.agree (rest t A B)⟩⟩, ⟨⟨row16369 h.agree (rest t A B), row16380 h.agree (rest t A B)⟩, ⟨row16385 h.agree (rest t A B), row16386 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16513 h.agree (rest t A B), row16514 h.agree (rest t A B)⟩, ⟨row16517 h.agree (rest t A B), row16518 h.agree (rest t A B)⟩⟩, ⟨⟨row16519 h.agree (rest t A B), row16520 h.agree (rest t A B)⟩, ⟨row16531 h.agree (rest t A B), row16532 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16669 h.agree (rest t A B), row16670 h.agree (rest t A B)⟩, ⟨row16671 h.agree (rest t A B), row16672 h.agree (rest t A B)⟩⟩, ⟨⟨row16674 h.agree (rest t A B), row16677 h.agree (rest t A B)⟩, ⟨row16678 h.agree (rest t A B), row16679 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row16681 h.agree (rest t A B), row16682 h.agree (rest t A B)⟩, ⟨row16693 h.agree (rest t A B), row16789 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16790 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17807 h.agree (rest t A B)⟩, ⟨row17808 h.agree (rest t A B), row17811 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17812 h.agree (rest t A B), row17829 h.agree (rest t A B)⟩, ⟨row17903 h.agree (rest t A B), row17904 h.agree (rest t A B)⟩⟩, ⟨⟨row17905 h.agree (rest t A B), row17906 h.agree (rest t A B)⟩, ⟨row17907 h.agree (rest t A B), row17941 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18049 h.agree (rest t A B), row18050 h.agree (rest t A B)⟩, ⟨row18053 h.agree (rest t A B), row18054 h.agree (rest t A B)⟩⟩, ⟨⟨row18080 h.agree (rest t A B), row18169 h.agree (rest t A B)⟩, ⟨row18170 h.agree (rest t A B), row18171 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18172 h.agree (rest t A B), row18204 h.agree (rest t A B)⟩, ⟨row18281 h.agree (rest t A B), row18282 h.agree (rest t A B)⟩⟩, ⟨⟨row18285 h.agree (rest t A B), row18295 h.agree (rest t A B)⟩, ⟨row18395 h.agree (rest t A B), row18396 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18397 h.agree (rest t A B), row18398 h.agree (rest t A B)⟩, ⟨row18399 h.agree (rest t A B), row18409 h.agree (rest t A B)⟩⟩, ⟨⟨row18410 h.agree (rest t A B), row18420 h.agree (rest t A B)⟩, ⟨row18427 h.agree (rest t A B), row18585 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18586 h.agree (rest t A B), row18599 h.agree (rest t A B)⟩, ⟨row18719 h.agree (rest t A B), row18720 h.agree (rest t A B)⟩⟩, ⟨⟨row18727 h.agree (rest t A B), row18730 h.agree (rest t A B)⟩, ⟨row18745 h.agree (rest t A B), row18747 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18849 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18850 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18853 h.agree (rest t A B), row18854 h.agree (rest t A B)⟩⟩, ⟨⟨row18855 h.agree (rest t A B), row18856 h.agree (rest t A B)⟩, ⟨row18945 h.agree (rest t A B), row18946 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18951 h.agree (rest t A B), row18952 h.agree (rest t A B)⟩, ⟨row19053 h.agree (rest t A B), row19054 h.agree (rest t A B)⟩⟩, ⟨⟨row19058 h.agree (rest t A B), row19059 h.agree (rest t A B)⟩, ⟨row19060 h.agree (rest t A B), row19079 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row19193 h.agree (rest t A B), row19194 h.agree (rest t A B)⟩, ⟨row19195 h.agree (rest t A B), row19196 h.agree (rest t A B)⟩⟩, ⟨⟨row19199 h.agree (rest t A B), row19200 h.agree (rest t A B)⟩, ⟨row19289 h.agree (rest t A B), row19290 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19293 h.agree (rest t A B), row19294 h.agree (rest t A B)⟩, ⟨row19312 h.agree (rest t A B), row19409 h.agree (rest t A B)⟩⟩, ⟨⟨row19410 h.agree (rest t A B), row19411 h.agree (rest t A B)⟩, ⟨row19413 h.agree (rest t A B), row19422 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19439 h.agree (rest t A B), row19440 h.agree (rest t A B)⟩, ⟨row19447 h.agree (rest t A B), row19570 h.agree (rest t A B)⟩⟩, ⟨⟨row19573 h.agree (rest t A B), row19574 h.agree (rest t A B)⟩, ⟨row19587 h.agree (rest t A B), row19588 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19725 h.agree (rest t A B), row19726 h.agree (rest t A B)⟩, ⟨row19728 h.agree (rest t A B), row19733 h.agree (rest t A B)⟩⟩, ⟨⟨row19749 h.agree (rest t A B), row19751 h.agree (rest t A B)⟩, ⟨row19752 h.agree (rest t A B), row19845 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19846 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19852 h.agree (rest t A B)⟩, ⟨row19952 h.agree (rest t A B), row19960 h.agree (rest t A B)⟩⟩, ⟨⟨row20082 h.agree (rest t A B), row20094 h.agree (rest t A B)⟩, ⟨row20212 h.agree (rest t A B), row20214 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20316 h.agree (rest t A B), row20336 h.agree (rest t A B)⟩, ⟨row20452 h.agree (rest t A B), row20464 h.agree (rest t A B)⟩⟩, ⟨⟨row20606 h.agree (rest t A B), row20608 h.agree (rest t A B)⟩, ⟨row20762 h.agree (rest t A B), row20770 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20878 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20879 h.agree (rest t A B)⟩, ⟨row20961 h.agree (rest t A B), row21065 h.agree (rest t A B)⟩⟩, ⟨⟨row21177 h.agree (rest t A B), row21285 h.agree (rest t A B)⟩, ⟨row21395 h.agree (rest t A B), row21533 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21687 h.agree (rest t A B), row21801 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row26729 h.agree (rest t A B), row26735 h.agree (rest t A B)⟩⟩, ⟨⟨row26737 h.agree (rest t A B), row26739 h.agree (rest t A B)⟩, ⟨row26741 h.agree (rest t A B), row26742 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row26743 h.agree (rest t A B), row26839 h.agree (rest t A B)⟩, ⟨row26841 h.agree (rest t A B), row26851 h.agree (rest t A B)⟩⟩, ⟨⟨row26864 h.agree (rest t A B), row26871 h.agree (rest t A B)⟩, ⟨row26991 h.agree (rest t A B), row26993 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26994 h.agree (rest t A B), row26995 h.agree (rest t A B)⟩, ⟨row27095 h.agree (rest t A B), row27097 h.agree (rest t A B)⟩⟩, ⟨⟨row27099 h.agree (rest t A B), row27100 h.agree (rest t A B)⟩, ⟨row27237 h.agree (rest t A B), row27238 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27341 h.agree (rest t A B), row27342 h.agree (rest t A B)⟩, ⟨row27479 h.agree (rest t A B), row27483 h.agree (rest t A B)⟩⟩, ⟨⟨row27493 h.agree (rest t A B), row27494 h.agree (rest t A B)⟩, ⟨row27571 h.agree (rest t A B), row27575 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27576 h.agree (rest t A B), row27577 h.agree (rest t A B)⟩, ⟨row27579 h.agree (rest t A B), row27589 h.agree (rest t A B)⟩⟩, ⟨⟨row27685 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27686 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row29629 h.agree (rest t A B), row29630 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row29741 h.agree (rest t A B), row29742 h.agree (rest t A B)⟩, ⟨row29893 h.agree (rest t A B), row29894 h.agree (rest t A B)⟩⟩, ⟨⟨row29997 h.agree (rest t A B), row29998 h.agree (rest t A B)⟩, ⟨row30137 h.agree (rest t A B), row30138 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30239 h.agree (rest t A B), row30240 h.agree (rest t A B)⟩, ⟨row30385 h.agree (rest t A B), row30396 h.agree (rest t A B)⟩⟩, ⟨⟨row30478 h.agree (rest t A B), row30491 h.agree (rest t A B)⟩, ⟨row30587 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30588 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨c31541 h, c31542 h⟩, ⟨c31544, c31545⟩⟩, ⟨⟨c31546, c31548⟩, ⟨c31549, c31552⟩⟩⟩, ⟨⟨⟨c31554, c31556⟩, ⟨c31557 h, c31558⟩⟩, ⟨⟨c31572 h, c31573 h⟩, ⟨c31574, c31575⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31576, c31577⟩, ⟨c31578, c31579⟩⟩, ⟨⟨c31583, c31585⟩, ⟨c31587, c31603 h⟩⟩⟩, ⟨⟨⟨c31604 h, c31606⟩, ⟨c31607, c31608⟩⟩, ⟨⟨c31609, c31610⟩, ⟨c31611, c31619 h⟩⟩⟩⟩, ⟨⟨⟨⟨c31629, c31631⟩, ⟨c31633, c31634 h⟩⟩, ⟨⟨c31635 h, c31637⟩, ⟨c31638, c31641⟩⟩⟩, ⟨⟨⟨c31642, c31645⟩, ⟨c31647, c31649⟩⟩, ⟨⟨c31650 h, c31652⟩, ⟨c31656, c31665 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31666 h, c31667⟩, ⟨c31668, c31669⟩⟩, ⟨⟨c31670, c31672⟩, ⟨c31673, c31681 h⟩⟩⟩, ⟨⟨⟨c31691, c31693⟩, ⟨c31695, c31696 h⟩⟩, ⟨⟨c31697 h, c31698⟩, ⟨c31699, c31700⟩⟩⟩⟩, ⟨⟨⟨⟨c31701, c31703⟩, ⟨c31704, c31707⟩⟩, ⟨⟨c31709, c31711⟩, ⟨c31712 h, c31713⟩⟩⟩, ⟨⟨⟨c31722, c31724⟩, ⟨c31726, c31727 h⟩⟩, ⟨⟨c31728 h, c31730⟩, ⟨c31731, c31732⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c31734, c31735⟩, ⟨c31738, c31740⟩⟩, ⟨⟨c31742, c31743 h⟩, ⟨c31744, c31758 h⟩⟩⟩, ⟨⟨⟨c31759 h, c31761⟩, ⟨c31762, c31763⟩⟩, ⟨⟨c31765, c31766⟩, ⟨c31774 h, c31776⟩⟩⟩⟩, ⟨⟨⟨⟨c31780, c31789 h⟩, ⟨c31791 h, c31793 h⟩⟩, ⟨⟨c31795 h, c31797 h⟩, ⟨c31798 h, c31799⟩⟩⟩, ⟨⟨⟨c31801, c31802⟩, ⟨c31805, c31806⟩⟩, ⟨⟨c31813 h, c31816⟩, ⟨c31820, c31821⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31823, c31825⟩, ⟨c31827, c31828 h⟩⟩, ⟨⟨c31829 h, c31830⟩, ⟨c31831, c31836⟩⟩⟩, ⟨⟨⟨c31837, c31839⟩, ⟨c31841, c31843⟩⟩, ⟨⟨c31844 h, c31845⟩, ⟨c31848, c31851⟩⟩⟩⟩, ⟨⟨⟨⟨c31852, c31859 h⟩, ⟨c31860 h, c31862⟩⟩, ⟨⟨c31863, c31867⟩, ⟨c31868, c31875 h⟩⟩⟩, ⟨⟨⟨c31879, c31882⟩, ⟨c31885, c31887⟩⟩, ⟨⟨c31889, c31890 h⟩, ⟨c31891 h, c31892⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31895, c31898⟩, ⟨c31899, c31901⟩⟩, ⟨⟨c31903, c31905⟩, ⟨c31906 h, c31910⟩⟩⟩, ⟨⟨⟨c31913, c31914⟩, ⟨c31921 h, c31922 h⟩⟩, ⟨⟨c31923 h, c31924 h⟩, ⟨c31926 h, c31927 h⟩⟩⟩⟩, ⟨⟨⟨⟨c31928 h, c31929 h⟩, ⟨c31930 h, c31932 h⟩⟩, ⟨⟨c31933, c31961⟩, ⟨c31962, c31964⟩⟩⟩, ⟨⟨⟨c31969, c31970⟩, ⟨c31972, c31975⟩⟩, ⟨⟨c31977 h, c31978 h⟩, ⟨c31979 h, c31980⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31981, c31983⟩, ⟨c31984 h, c31986⟩⟩, ⟨⟨c31987 h, c31989⟩, ⟨c31992, c31994⟩⟩⟩, ⟨⟨⟨c31999, c32001⟩, ⟨c32007, c32009⟩⟩, ⟨⟨c32011, c32017⟩, ⟨c32019, c32020⟩⟩⟩⟩, ⟨⟨⟨⟨c32022, c32024 h⟩, ⟨c32025 h, c32026 h⟩⟩, ⟨⟨c32027, c32028⟩, ⟨c32030, c32032⟩⟩⟩, ⟨⟨⟨c32034, c32035⟩, ⟨c32036, c32038⟩⟩, ⟨⟨c32043, c32044⟩, ⟨c32047 h, c32048⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c32053 h, c32056⟩, ⟨c32063, c32070⟩⟩, ⟨⟨c32071 h, c32072 h⟩, ⟨c32073 h, c32074⟩⟩⟩, ⟨⟨⟨c32075, c32077⟩, ⟨c32079, c32082⟩⟩, ⟨⟨c32083, c32085⟩, ⟨c32087, c32088⟩⟩⟩⟩, ⟨⟨⟨⟨c32090, c32091⟩, ⟨c32094 h, c32095⟩⟩, ⟨⟨c32097 h, c32098⟩, ⟨c32099, c32103⟩⟩⟩, ⟨⟨⟨c32105, c32106⟩, ⟨c32110, c32112⟩⟩, ⟨⟨c32113, c32117⟩, ⟨c32118 h, c32119 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c32120 h, c32121⟩, ⟨c32150, c32158⟩⟩, ⟨⟨c32165 h, c32215⟩, ⟨c32216, c32217⟩⟩⟩, ⟨⟨⟨c32218, c32220⟩, ⟨c32223 h, c32224 h⟩⟩, ⟨⟨c32226, c32227⟩, ⟨c32229, c32231⟩⟩⟩⟩, ⟨⟨⟨⟨c32234 h, c32235 h⟩, ⟨c32237, c32238⟩⟩, ⟨⟨c32240, c32244 h⟩, ⟨c32247 h, c32249⟩⟩⟩, ⟨⟨⟨c32256, c32264⟩, ⟨c32266, c32270⟩⟩, ⟨⟨c32274, c32278⟩, ⟨c32279, c32281 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c32282 h, c32284⟩, ⟨c32285, c32287⟩⟩, ⟨⟨c32291 h, c32293⟩, ⟨c32296, c32303⟩⟩⟩, ⟨⟨⟨c32311, c32312⟩, ⟨c32313, c32315⟩⟩, ⟨⟨c32320, c32321⟩, ⟨c32323, c32329 h⟩⟩⟩⟩, ⟨⟨⟨⟨c32330 h, c32331⟩, ⟨c32334, c32336⟩⟩, ⟨⟨c32339, c32342⟩, ⟨c32344, c32347⟩⟩⟩, ⟨⟨⟨c32348, c32351 h⟩, ⟨c32353, c32354 h⟩⟩, ⟨⟨c32355, c32356⟩, ⟨c32357 h, c32361⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c32362, c32363⟩, ⟨c32368, c32369⟩⟩, ⟨⟨c32370, c32374⟩, ⟨c32375 h, c32376 h⟩⟩⟩, ⟨⟨⟨c32377 h, c32378⟩, ⟨c32381, c32383⟩⟩, ⟨⟨c32386, c32387⟩, ⟨c32389, c32391⟩⟩⟩⟩, ⟨⟨⟨⟨c32394, c32395⟩, ⟨c32398 h, c32399⟩⟩, ⟨⟨c32400, c32401 h⟩, ⟨c32402, c32403⟩⟩⟩, ⟨⟨⟨c32404 h, c32407⟩, ⟨c32408, c32409⟩⟩, ⟨⟨c32410, c32414⟩, ⟨c32415, c32416⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c32417, c32421⟩, ⟨c32422 h, c32423 h⟩⟩, ⟨⟨c32424 h, c32519⟩, ⟨c32522, c32524⟩⟩⟩, ⟨⟨⟨c32527 h, c32528 h⟩, ⟨c32530, c32531⟩⟩, ⟨⟨c32532, c32533⟩, ⟨c32535, c32538 h⟩⟩⟩⟩, c32539 h⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble102178
