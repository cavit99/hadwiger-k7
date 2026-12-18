import Section6Pilot.Attach36644
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch16
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble36644
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask36644 Attach36644 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 797 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,6⟩
  | 798 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 2
  | 799 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 5
  | 803 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,6⟩
  | 804 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 2
  | 805 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 5
  | 806 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,2,5⟩
  | 807 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 4
  | 808 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 6
  | 809 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,4,5⟩
  | 810 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 2
  | 811 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 6
  | 812 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,6⟩
  | 815 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,4,5⟩
  | 816 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 2
  | 817 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 6
  | 818 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,6⟩
  | 819 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 4
  | 820 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 5
  | 821 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩
  | 822 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 2
  | 823 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 5
  | 824 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,5⟩
  | 827 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩
  | 828 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 2
  | 829 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 5
  | 830 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩
  | 833 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,5⟩
  | 834 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 2
  | 835 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 6
  | 836 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩
  | 839 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩
  | 840 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2
  | 841 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6
  | 842 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩
  | 845 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,1⟩
  | 848 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,0⟩
  | 849 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 1
  | 850 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 4
  | 851 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,1⟩
  | 854 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,0⟩
  | 857 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,1⟩
  | 860 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,0⟩
  | 861 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 1
  | 862 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 3
  | 863 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,1⟩
  | 864 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 0
  | 865 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 4
  | 866 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,0⟩
  | 869 => endFull t A B {0,1,3} {2,5,6} 4 2
  | 870 => endC1 t B {0,1,3} {2,5,6} 4 2
  | 871 => endC2 t A B {0,1,3} {2,5,6} 4 2 0
  | 872 => endC2 t A B {0,1,3} {2,5,6} 4 2 1
  | 873 => endC2 t A B {0,1,3} {2,5,6} 4 2 3
  | 874 => False
  | 875 => endC3b t A B {0,1,3} {2,5,6} 4 2
  | 876 => ordFull t A {0,1,3} {2,5,6} 4 5
  | 877 => ordFull t A {0,1,3} {2,5,6} 4 6
  | 878 => endFull t B A {0,1,3} {2,5,6} 4 2
  | 879 => endC1 t A {0,1,3} {2,5,6} 4 2
  | 880 => endC2 t B A {0,1,3} {2,5,6} 4 2 0
  | 881 => endC2 t B A {0,1,3} {2,5,6} 4 2 1
  | 882 => endC2 t B A {0,1,3} {2,5,6} 4 2 3
  | 883 => False
  | 884 => endC3b t B A {0,1,3} {2,5,6} 4 2
  | 885 => ordFull t B {0,1,3} {2,5,6} 4 5
  | 886 => ordFull t B {0,1,3} {2,5,6} 4 6
  | 887 => ordFull t A {2,5,6} {0,1,3} 4 0
  | 888 => ordFull t A {2,5,6} {0,1,3} 4 1
  | 889 => endFull t A B {2,5,6} {0,1,3} 4 3
  | 890 => endC1 t B {2,5,6} {0,1,3} 4 3
  | 891 => endC2 t A B {2,5,6} {0,1,3} 4 3 2
  | 892 => endC2 t A B {2,5,6} {0,1,3} 4 3 5
  | 893 => endC2 t A B {2,5,6} {0,1,3} 4 3 6
  | 894 => False
  | 895 => endC3b t A B {2,5,6} {0,1,3} 4 3
  | 896 => ordFull t B {2,5,6} {0,1,3} 4 0
  | 897 => ordFull t B {2,5,6} {0,1,3} 4 1
  | 898 => endFull t B A {2,5,6} {0,1,3} 4 3
  | 899 => endC1 t A {2,5,6} {0,1,3} 4 3
  | 900 => endC2 t B A {2,5,6} {0,1,3} 4 3 2
  | 901 => endC2 t B A {2,5,6} {0,1,3} 4 3 5
  | 902 => endC2 t B A {2,5,6} {0,1,3} 4 3 6
  | 903 => False
  | 904 => endC3b t B A {2,5,6} {0,1,3} 4 3
  | 905 => endFull t A B {0,1,3} {4,5,6} 2 4
  | 906 => endC1 t B {0,1,3} {4,5,6} 2 4
  | 907 => endC2 t A B {0,1,3} {4,5,6} 2 4 0
  | 908 => endC2 t A B {0,1,3} {4,5,6} 2 4 1
  | 909 => endC2 t A B {0,1,3} {4,5,6} 2 4 3
  | 910 => False
  | 911 => endC3b t A B {0,1,3} {4,5,6} 2 4
  | 912 => ordFull t A {0,1,3} {4,5,6} 2 5
  | 913 => ordFull t A {0,1,3} {4,5,6} 2 6
  | 914 => endFull t B A {0,1,3} {4,5,6} 2 4
  | 921 => ordFull t B {0,1,3} {4,5,6} 2 5
  | 922 => ordFull t B {0,1,3} {4,5,6} 2 6
  | 923 => ordFull t A {4,5,6} {0,1,3} 2 0
  | 924 => ordFull t B {4,5,6} {0,1,3} 2 0
  | 925 => endFull t A B {0,1,4} {2,5,6} 3 2
  | 926 => endC1 t B {0,1,4} {2,5,6} 3 2
  | 927 => endC2 t A B {0,1,4} {2,5,6} 3 2 0
  | 928 => endC2 t A B {0,1,4} {2,5,6} 3 2 1
  | 929 => endC2 t A B {0,1,4} {2,5,6} 3 2 4
  | 930 => False
  | 931 => endC3b t A B {0,1,4} {2,5,6} 3 2
  | 932 => ordFull t A {0,1,4} {2,5,6} 3 5
  | 933 => ordFull t A {0,1,4} {2,5,6} 3 6
  | 934 => endFull t B A {0,1,4} {2,5,6} 3 2
  | 935 => endC1 t A {0,1,4} {2,5,6} 3 2
  | 936 => endC2 t B A {0,1,4} {2,5,6} 3 2 0
  | 937 => endC2 t B A {0,1,4} {2,5,6} 3 2 1
  | 938 => endC2 t B A {0,1,4} {2,5,6} 3 2 4
  | 939 => False
  | 940 => endC3b t B A {0,1,4} {2,5,6} 3 2
  | 941 => ordFull t B {0,1,4} {2,5,6} 3 5
  | 942 => ordFull t B {0,1,4} {2,5,6} 3 6
  | 943 => ordFull t A {2,5,6} {0,1,4} 3 0
  | 944 => ordFull t A {2,5,6} {0,1,4} 3 1
  | 945 => endFull t A B {2,5,6} {0,1,4} 3 4
  | 946 => endC1 t B {2,5,6} {0,1,4} 3 4
  | 947 => endC2 t A B {2,5,6} {0,1,4} 3 4 2
  | 948 => endC2 t A B {2,5,6} {0,1,4} 3 4 5
  | 949 => endC2 t A B {2,5,6} {0,1,4} 3 4 6
  | 950 => False
  | 951 => endC3b t A B {2,5,6} {0,1,4} 3 4
  | 952 => ordFull t B {2,5,6} {0,1,4} 3 0
  | 953 => ordFull t B {2,5,6} {0,1,4} 3 1
  | 954 => endFull t B A {2,5,6} {0,1,4} 3 4
  | 955 => endC1 t A {2,5,6} {0,1,4} 3 4
  | 956 => endC2 t B A {2,5,6} {0,1,4} 3 4 2
  | 957 => endC2 t B A {2,5,6} {0,1,4} 3 4 5
  | 958 => endC2 t B A {2,5,6} {0,1,4} 3 4 6
  | 959 => False
  | 960 => endC3b t B A {2,5,6} {0,1,4} 3 4
  | 979 => ordFull t A {3,5,6} {0,1,4} 2 0
  | 980 => ordFull t B {3,5,6} {0,1,4} 2 0
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach36644.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach36644.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach36644.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach36644.val Selector.valuation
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

private theorem aux797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 797 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,6⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 797 (by decide)]
  rfl

private theorem aux798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 798 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 798 (by decide)]
  rfl

private theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,6⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 804 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 804 (by decide)]
  rfl

private theorem aux805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 805 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 805 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,2,5⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

private theorem aux808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 808 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 808 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,4,5⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 810 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 810 (by decide)]
  rfl

private theorem aux811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 811 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 811 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,6⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,4,5⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 816 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 816 (by decide)]
  rfl

private theorem aux817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 817 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 817 (by decide)]
  rfl

private theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,6⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

private theorem aux819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 819 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 819 (by decide)]
  rfl

private theorem aux820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 820 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 820 (by decide)]
  rfl

private theorem aux821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 821 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 821 (by decide)]
  rfl

private theorem aux822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 822 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 822 (by decide)]
  rfl

private theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,5⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 827 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 827 (by decide)]
  rfl

private theorem aux828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 828 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 828 (by decide)]
  rfl

private theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,5⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

private theorem aux834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 834 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 834 (by decide)]
  rfl

private theorem aux835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 835 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 835 (by decide)]
  rfl

private theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

private theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

private theorem aux840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 840 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 840 (by decide)]
  rfl

private theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

private theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

private theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,1⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

private theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,0⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

private theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

private theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

private theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,1⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

private theorem aux854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 854 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,0⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 854 (by decide)]
  rfl

private theorem aux857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 857 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,1⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 857 (by decide)]
  rfl

private theorem aux860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 860 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,0⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 860 (by decide)]
  rfl

private theorem aux861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 861 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 861 (by decide)]
  rfl

private theorem aux862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 862 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 862 (by decide)]
  rfl

private theorem aux863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 863 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,1⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 863 (by decide)]
  rfl

private theorem aux864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 864 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 864 (by decide)]
  rfl

private theorem aux865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 865 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 865 (by decide)]
  rfl

private theorem aux866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 866 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,0⟩ := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 866 (by decide)]
  rfl

private theorem aux869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 869 ↔ endFull t A B {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 869 (by decide)]
  rfl

private theorem aux870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 870 ↔ endC1 t B {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 870 (by decide)]
  rfl

private theorem aux871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 871 ↔ endC2 t A B {0,1,3} {2,5,6} 4 2 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 871 (by decide)]
  rfl

private theorem aux872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 872 ↔ endC2 t A B {0,1,3} {2,5,6} 4 2 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 872 (by decide)]
  rfl

private theorem aux873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 873 ↔ endC2 t A B {0,1,3} {2,5,6} 4 2 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 873 (by decide)]
  rfl

private theorem aux874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 874 ↔ False := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 874 (by decide)]
  rfl

private theorem aux875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 875 ↔ endC3b t A B {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 875 (by decide)]
  rfl

private theorem aux876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 876 ↔ ordFull t A {0,1,3} {2,5,6} 4 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 876 (by decide)]
  rfl

private theorem aux877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 877 ↔ ordFull t A {0,1,3} {2,5,6} 4 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 877 (by decide)]
  rfl

private theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ endFull t B A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

private theorem aux879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 879 ↔ endC1 t A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 879 (by decide)]
  rfl

private theorem aux880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 880 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 880 (by decide)]
  rfl

private theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

private theorem aux882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 882 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 882 (by decide)]
  rfl

private theorem aux883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 883 ↔ False := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 883 (by decide)]
  rfl

private theorem aux884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 884 ↔ endC3b t B A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 884 (by decide)]
  rfl

private theorem aux885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 885 ↔ ordFull t B {0,1,3} {2,5,6} 4 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 885 (by decide)]
  rfl

private theorem aux886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 886 ↔ ordFull t B {0,1,3} {2,5,6} 4 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 886 (by decide)]
  rfl

private theorem aux887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 887 ↔ ordFull t A {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 887 (by decide)]
  rfl

private theorem aux888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 888 ↔ ordFull t A {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 888 (by decide)]
  rfl

private theorem aux889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 889 ↔ endFull t A B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 889 (by decide)]
  rfl

private theorem aux890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 890 ↔ endC1 t B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 890 (by decide)]
  rfl

private theorem aux891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 891 ↔ endC2 t A B {2,5,6} {0,1,3} 4 3 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 891 (by decide)]
  rfl

private theorem aux892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 892 ↔ endC2 t A B {2,5,6} {0,1,3} 4 3 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 892 (by decide)]
  rfl

private theorem aux893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 893 ↔ endC2 t A B {2,5,6} {0,1,3} 4 3 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 893 (by decide)]
  rfl

private theorem aux894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 894 ↔ False := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 894 (by decide)]
  rfl

private theorem aux895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 895 ↔ endC3b t A B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 895 (by decide)]
  rfl

private theorem aux896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 896 ↔ ordFull t B {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 896 (by decide)]
  rfl

private theorem aux897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 897 ↔ ordFull t B {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 897 (by decide)]
  rfl

private theorem aux898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 898 ↔ endFull t B A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 898 (by decide)]
  rfl

private theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ endC1 t A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

private theorem aux900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 900 ↔ endC2 t B A {2,5,6} {0,1,3} 4 3 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 900 (by decide)]
  rfl

private theorem aux901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 901 ↔ endC2 t B A {2,5,6} {0,1,3} 4 3 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 901 (by decide)]
  rfl

private theorem aux902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 902 ↔ endC2 t B A {2,5,6} {0,1,3} 4 3 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 902 (by decide)]
  rfl

private theorem aux903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 903 ↔ False := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 903 (by decide)]
  rfl

private theorem aux904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 904 ↔ endC3b t B A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 904 (by decide)]
  rfl

private theorem aux905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 905 ↔ endFull t A B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 905 (by decide)]
  rfl

private theorem aux906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 906 ↔ endC1 t B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 906 (by decide)]
  rfl

private theorem aux907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 907 ↔ endC2 t A B {0,1,3} {4,5,6} 2 4 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 907 (by decide)]
  rfl

private theorem aux908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 908 ↔ endC2 t A B {0,1,3} {4,5,6} 2 4 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 908 (by decide)]
  rfl

private theorem aux909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 909 ↔ endC2 t A B {0,1,3} {4,5,6} 2 4 3 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 909 (by decide)]
  rfl

private theorem aux910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 910 ↔ False := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 910 (by decide)]
  rfl

private theorem aux911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 911 ↔ endC3b t A B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 911 (by decide)]
  rfl

private theorem aux912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 912 ↔ ordFull t A {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 912 (by decide)]
  rfl

private theorem aux913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 913 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 913 (by decide)]
  rfl

private theorem aux914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 914 ↔ endFull t B A {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 914 (by decide)]
  rfl

private theorem aux921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 921 ↔ ordFull t B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 921 (by decide)]
  rfl

private theorem aux922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 922 ↔ ordFull t B {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 922 (by decide)]
  rfl

private theorem aux923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 923 ↔ ordFull t A {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 923 (by decide)]
  rfl

private theorem aux924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 924 ↔ ordFull t B {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 924 (by decide)]
  rfl

private theorem aux925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 925 ↔ endFull t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 925 (by decide)]
  rfl

private theorem aux926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 926 ↔ endC1 t B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 926 (by decide)]
  rfl

private theorem aux927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 927 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 927 (by decide)]
  rfl

private theorem aux928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 928 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 928 (by decide)]
  rfl

private theorem aux929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 929 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 929 (by decide)]
  rfl

private theorem aux930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 930 ↔ False := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 930 (by decide)]
  rfl

private theorem aux931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 931 ↔ endC3b t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 931 (by decide)]
  rfl

private theorem aux932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 932 ↔ ordFull t A {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 932 (by decide)]
  rfl

private theorem aux933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 933 ↔ ordFull t A {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 933 (by decide)]
  rfl

private theorem aux934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 934 ↔ endFull t B A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 934 (by decide)]
  rfl

private theorem aux935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 935 ↔ endC1 t A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 935 (by decide)]
  rfl

private theorem aux936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 936 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 936 (by decide)]
  rfl

private theorem aux937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 937 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 937 (by decide)]
  rfl

private theorem aux938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 938 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 938 (by decide)]
  rfl

private theorem aux939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 939 ↔ False := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 939 (by decide)]
  rfl

private theorem aux940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 940 ↔ endC3b t B A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 940 (by decide)]
  rfl

private theorem aux941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 941 ↔ ordFull t B {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 941 (by decide)]
  rfl

private theorem aux942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 942 ↔ ordFull t B {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 942 (by decide)]
  rfl

private theorem aux943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 943 ↔ ordFull t A {2,5,6} {0,1,4} 3 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 943 (by decide)]
  rfl

private theorem aux944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 944 ↔ ordFull t A {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 944 (by decide)]
  rfl

private theorem aux945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 945 ↔ endFull t A B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 945 (by decide)]
  rfl

private theorem aux946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 946 ↔ endC1 t B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 946 (by decide)]
  rfl

private theorem aux947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 947 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 947 (by decide)]
  rfl

private theorem aux948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 948 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 948 (by decide)]
  rfl

private theorem aux949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 949 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 949 (by decide)]
  rfl

private theorem aux950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 950 ↔ False := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 950 (by decide)]
  rfl

private theorem aux951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 951 ↔ endC3b t A B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 951 (by decide)]
  rfl

private theorem aux952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 952 ↔ ordFull t B {2,5,6} {0,1,4} 3 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 952 (by decide)]
  rfl

private theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ ordFull t B {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

private theorem aux954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 954 ↔ endFull t B A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 954 (by decide)]
  rfl

private theorem aux955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 955 ↔ endC1 t A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 955 (by decide)]
  rfl

private theorem aux956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 956 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 2 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 956 (by decide)]
  rfl

private theorem aux957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 957 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 5 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 957 (by decide)]
  rfl

private theorem aux958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 958 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 6 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 958 (by decide)]
  rfl

private theorem aux959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 959 ↔ False := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 959 (by decide)]
  rfl

private theorem aux960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 960 ↔ endC3b t B A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 960 (by decide)]
  rfl

private theorem aux979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 979 ↔ ordFull t A {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 979 (by decide)]
  rfl

private theorem aux980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 980 ↔ ordFull t B {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach36644.val Selector.valuation
  rw [Membership.selector 980 (by decide)]
  rfl

private theorem c37266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 797 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux797.mpr h3)

private theorem c37268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.paint ⟨2,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat false 94 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c37270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c37273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,5,4,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux798.mp p).1)

private theorem c37279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux799.mp p).1)

private theorem c37281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 798 → ¬ v t A B 799 → ¬ v t A B 151 → False := by
  intro p n0 n1 nb
  rcases (aux797.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux798.mpr hp)
  · exact n1 (aux799.mpr hq)

private theorem c37297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 152 → ¬ v t A B 158 → ¬ v t A B 153 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 152 → ¬ v t A B 158 → ¬ v t A B 151 → ¬ v t A B 803 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux803.mpr h3)

private theorem c37301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 225 → False := by
  intro p deny
  exact deny ((litPat true 74 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 174 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c37308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,5,4,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux804.mp p).1)

private theorem c37310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux805.mp p).1)

private theorem c37312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 804 → ¬ v t A B 805 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux803.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux804.mpr hp)
  · exact n1 (aux805.mpr hq)

private theorem c37313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 152 → ¬ v t A B 153 → ¬ v t A B 155 → ¬ v t A B 806 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face ⟨4,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux806.mpr h3)

private theorem c37316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 232 → False := by
  intro p deny
  exact deny ((litPat true 81 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.paint ⟨4,6,2,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c37319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 244 → False := by
  intro p deny
  exact deny ((litPat true 93 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 224 → False := by
  intro p deny
  exact deny ((litPat true 73 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨4,6,2,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux807.mp p).1)

private theorem c37325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.armFace ⟨4,6,2,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux808.mp p).1)

private theorem c37327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 807 → ¬ v t A B 808 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux806.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux807.mpr hp)
  · exact n1 (aux808.mpr hq)

private theorem c37328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 809 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux809.mpr h3)

private theorem c37330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨2,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat false 100 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c37332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat false 80 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,4,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c37335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat false 96 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux810.mp p).1)

private theorem c37341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 811 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux811.mp p).1)

private theorem c37343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 810 → ¬ v t A B 811 → ¬ v t A B 151 → False := by
  intro p n0 n1 nb
  rcases (aux809.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux810.mpr hp)
  · exact n1 (aux811.mpr hq)

private theorem c37344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 812 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux812.mpr h3)

private theorem c37350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat false 96 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨4,5,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨4,5,2,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 154 → ¬ v t A B 156 → ¬ v t A B 157 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 154 → ¬ v t A B 156 → ¬ v t A B 151 → ¬ v t A B 815 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux815.mpr h3)

private theorem c37362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 251 → False := by
  intro p deny
  exact deny ((litPat true 100 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c37363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 231 → False := by
  intro p deny
  exact deny ((litPat true 80 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,4,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c37366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat true 96 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 227 → False := by
  intro p deny
  exact deny ((litPat true 76 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 816 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux816.mp p).1)

private theorem c37372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux817.mp p).1)

private theorem c37374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 816 → ¬ v t A B 817 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux815.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux816.mpr hp)
  · exact n1 (aux817.mpr hq)

private theorem c37375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 154 → ¬ v t A B 157 → ¬ v t A B 155 → ¬ v t A B 818 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux818.mpr h3)

private theorem c37376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨4,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux818.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 154 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.paint ⟨4,5,2,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux818.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c37385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨4,5,2,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux819.mp p).1)

private theorem c37387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨4,5,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux820.mp p).1)

private theorem c37389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 819 → ¬ v t A B 820 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux818.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux819.mpr hp)
  · exact n1 (aux820.mpr hq)

private theorem c37390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 12 → ¬ v t A B 18 → ¬ v t A B 13 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 12 → ¬ v t A B 18 → ¬ v t A B 11 → ¬ v t A B 821 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux821.mpr h3)

private theorem c37393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat false 120 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c37394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat false 107 [0, 1, 2, 3, 0, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c37397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat false 119 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 822 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,5,3,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux822.mp p).1)

private theorem c37403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat false 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨2,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux823.mp p).1)

private theorem c37405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 822 → ¬ v t A B 823 → ¬ v t A B 161 → False := by
  intro p n0 n1 nb
  rcases (aux821.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux822.mpr hp)
  · exact n1 (aux823.mpr hq)

private theorem c37406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 12 → ¬ v t A B 13 → ¬ v t A B 15 → ¬ v t A B 824 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face ⟨3,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux824.mpr h3)

private theorem c37407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat false 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨3,6,2,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux824.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 162 → ¬ v t A B 168 → ¬ v t A B 163 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 162 → ¬ v t A B 168 → ¬ v t A B 161 → ¬ v t A B 827 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux827.mpr h3)

private theorem c37426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 174 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux827.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c37432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,5,3,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux828.mp p).1)

private theorem c37434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 167 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨2,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux829.mp p).1)

private theorem c37436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 828 → ¬ v t A B 829 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux827.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux828.mpr hp)
  · exact n1 (aux829.mpr hq)

private theorem c37437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 162 → ¬ v t A B 163 → ¬ v t A B 165 → ¬ v t A B 830 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face ⟨3,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux830.mpr h3)

private theorem c37438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat true 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨3,6,2,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux830.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 14 → ¬ v t A B 16 → ¬ v t A B 17 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide)
    ((litPat false 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 14 → ¬ v t A B 16 → ¬ v t A B 11 → ¬ v t A B 833 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux833.mpr h3)

private theorem c37455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat false 126 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c37456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat false 113 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,3,5⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c37459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat false 122 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat false 109 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 834 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux834.mp p).1)

private theorem c37465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux835.mp p).1)

private theorem c37467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 834 → ¬ v t A B 835 → ¬ v t A B 161 → False := by
  intro p n0 n1 nb
  rcases (aux833.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux834.mpr hp)
  · exact n1 (aux835.mpr hq)

private theorem c37468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 14 → ¬ v t A B 17 → ¬ v t A B 15 → ¬ v t A B 836 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux836.mpr h3)

private theorem c37474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat false 122 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨3,5,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux836.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat false 109 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,2,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux836.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 164 → ¬ v t A B 166 → ¬ v t A B 167 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 164 → ¬ v t A B 166 → ¬ v t A B 161 → ¬ v t A B 839 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux839.mpr h3)

private theorem c37486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 277 → False := by
  intro p deny
  exact deny ((litPat true 126 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c37487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 264 → False := by
  intro p deny
  exact deny ((litPat true 113 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,3,5⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c37490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 273 → False := by
  intro p deny
  exact deny ((litPat true 122 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 260 → False := by
  intro p deny
  exact deny ((litPat true 109 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 840 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux840.mp p).1)

private theorem c37496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 163 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux841.mp p).1)

private theorem c37498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 840 → ¬ v t A B 841 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux839.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux840.mpr hp)
  · exact n1 (aux841.mpr hq)

private theorem c37499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 164 → ¬ v t A B 167 → ¬ v t A B 165 → ¬ v t A B 842 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux842.mpr h3)

private theorem c37500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 166 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux842.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 39 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat false 97 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((litPat false 38 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c37524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 189 → ¬ v t A B 248 → False := by
  intro p deny
  exact deny ((litPat true 97 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((litPat true 38 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c37534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 46 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat false 123 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((litPat false 45 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c37536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 196 → ¬ v t A B 274 → False := by
  intro p deny
  exact deny ((litPat true 123 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((litPat true 45 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c37546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 66 → ¬ v t A B 119 → ¬ v t A B 73 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,4⟩) h (by decide) (by decide)
    ((litPat false 65 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 118 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 72 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 66 → ¬ v t A B 119 → ¬ v t A B 1 → ¬ v t A B 845 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 65 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 118 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux845.mpr h3)

private theorem c37548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.paint ⟨3,0,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat false 82 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨3,0,4,1⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c37550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat false 80 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c37551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨3,0,4,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c37553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 70 → False := by
  intro p deny
  exact deny ((litPat false 69 [0, 1, 2, 0, 1, 3, 3] (TradeIndex.paint ⟨3,0,4,1⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c37554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c37555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨3,0,4,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c37562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 66 → ¬ v t A B 73 → ¬ v t A B 11 → ¬ v t A B 848 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 65 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 72 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux848.mpr h3)

private theorem c37565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat false 126 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨4,1,3,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux848.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c37566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat false 120 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨4,1,3,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux848.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c37569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨4,1,3,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux848.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c37570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨4,1,3,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux848.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c37572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat false 105 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.armFace ⟨4,1,3,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux849.mp p).1)

private theorem c37574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨4,1,3,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux850.mp p).1)

private theorem c37576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 849 → ¬ v t A B 850 → ¬ v t A B 161 → False := by
  intro p n0 n1 nb
  rcases (aux848.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux850.mpr hp)
  · exact n0 (aux849.mpr hq)

private theorem c37577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 216 → ¬ v t A B 269 → ¬ v t A B 223 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide)
    ((litPat true 65 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 118 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 72 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 216 → ¬ v t A B 269 → ¬ v t A B 151 → ¬ v t A B 851 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 65 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 118 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux851.mpr h3)

private theorem c37582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 225 → False := by
  intro p deny
  exact deny ((litPat true 74 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨3,0,4,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux851.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c37585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 219 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux851.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c37593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 216 → ¬ v t A B 223 → ¬ v t A B 161 → ¬ v t A B 854 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 65 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 72 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux854.mpr h3)

private theorem c37595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 279 → False := by
  intro p deny
  exact deny ((litPat true 128 [0, 1, 2, 3, 1, 4, 4] (TradeIndex.paint ⟨4,1,3,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux854.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c37597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 271 → False := by
  intro p deny
  exact deny ((litPat true 120 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨4,1,3,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux854.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c37600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 219 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨4,1,3,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux854.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c37616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 86 → ¬ v t A B 93 → ¬ v t A B 106 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,3⟩) h (by decide) (by decide)
    ((litPat false 85 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 92 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 105 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 86 → ¬ v t A B 93 → ¬ v t A B 11 → ¬ v t A B 857 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 85 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 92 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux857.mpr h3)

private theorem c37618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat false 105 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.paint ⟨4,0,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat false 115 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨4,0,3,1⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c37620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat false 113 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c37623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat false 89 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨4,0,3,1⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c37624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat false 88 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c37625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat false 86 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨4,0,3,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c37632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 86 → ¬ v t A B 106 → ¬ v t A B 1 → ¬ v t A B 860 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 85 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 105 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux860.mpr h3)

private theorem c37634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat false 102 [0, 1, 2, 1, 3, 4, 4] (TradeIndex.paint ⟨3,1,4,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux860.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c37635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat false 100 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨3,1,4,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux860.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c37636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat false 94 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux860.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c37637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.paint ⟨3,1,4,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux860.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c37639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat false 88 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨3,1,4,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux860.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c37640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat false 86 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux860.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c37642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 861 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.armFace ⟨3,1,4,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux861.mp p).1)

private theorem c37644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨3,1,4,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux862.mp p).1)

private theorem c37646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 861 → ¬ v t A B 862 → ¬ v t A B 151 → False := by
  intro p n0 n1 nb
  rcases (aux860.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux862.mpr hp)
  · exact n0 (aux861.mpr hq)

private theorem c37647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 236 → ¬ v t A B 243 → ¬ v t A B 256 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,3⟩) h.flip (by decide) (by decide)
    ((litPat true 85 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 92 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 105 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 236 → ¬ v t A B 243 → ¬ v t A B 161 → ¬ v t A B 863 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 85 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 92 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux863.mpr h3)

private theorem c37649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 256 → False := by
  intro p deny
  exact deny ((litPat true 105 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.paint ⟨4,0,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 258 → False := by
  intro p deny
  exact deny ((litPat true 107 [0, 1, 2, 3, 0, 2, 4] (TradeIndex.paint ⟨4,0,3,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c37653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 236 → False := by
  intro p deny
  exact deny ((litPat true 85 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.paint ⟨4,0,3,1⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c37655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 239 → False := by
  intro p deny
  exact deny ((litPat true 88 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c37658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 269 → False := by
  intro p deny
  exact deny ((litPat true 118 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.armFace ⟨4,0,3,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux864.mp p).1)

private theorem c37660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨4,0,3,1⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux865.mp p).1)

private theorem c37662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 864 → ¬ v t A B 865 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux863.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux865.mpr hp)
  · exact n0 (aux864.mpr hq)

private theorem c37663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 236 → ¬ v t A B 256 → ¬ v t A B 151 → ¬ v t A B 866 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 85 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 105 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux866.mpr h3)

private theorem c37664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 243 → False := by
  intro p deny
  exact deny ((litPat true 92 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.paint ⟨3,1,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 253 → False := by
  intro p deny
  exact deny ((litPat true 102 [0, 1, 2, 1, 3, 4, 4] (TradeIndex.paint ⟨3,1,4,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c37667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 245 → False := by
  intro p deny
  exact deny ((litPat true 94 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c37670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 239 → False := by
  intro p deny
  exact deny ((litPat true 88 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨3,1,4,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c37671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 237 → False := by
  intro p deny
  exact deny ((litPat true 86 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c37678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,3} {2,5,6} 4 2 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 3] rfl (by decide +kernel))

private theorem c37679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 151 → ¬ v t A B 157 → ¬ v t A B 153 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,3} {2,5,6} 4 2 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 3] rfl (by decide +kernel))

private theorem c37680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 1 → ¬ v t A B 93 → ¬ v t A B 73 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 92 72 {2,5,6} {0,1,3} 4 3 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 2, 2] rfl (by decide +kernel))

private theorem c37681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 151 → ¬ v t A B 243 → ¬ v t A B 223 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 92 72 {2,5,6} {0,1,3} 4 3 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 2, 2] rfl (by decide +kernel))

private theorem c37682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 5 → ¬ v t A B 8 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 7 5 {0,1,3} {4,5,6} 2 4 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 3] rfl (by decide +kernel))

private theorem c37684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 11 → ¬ v t A B 17 → ¬ v t A B 13 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 16 12 {0,1,4} {2,5,6} 3 2 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 3] rfl (by decide +kernel))

private theorem c37685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 161 → ¬ v t A B 167 → ¬ v t A B 163 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 16 12 {0,1,4} {2,5,6} 3 2 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 3] rfl (by decide +kernel))

private theorem c37686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 11 → ¬ v t A B 119 → ¬ v t A B 106 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 118 105 {2,5,6} {0,1,4} 3 4 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 2, 2] rfl (by decide +kernel))

private theorem c37687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 161 → ¬ v t A B 269 → ¬ v t A B 256 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 118 105 {2,5,6} {0,1,4} 3 4 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 2, 2] rfl (by decide +kernel))

private theorem c37689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 165 → ¬ v t A B 168 → ¬ v t A B 166 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 14 17 15 {0,1,4} {3,5,6} 2 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 3] rfl (by decide +kernel))

private theorem c37690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux869.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := aux870.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = {4,5,6} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := (aux871.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 871 → ¬ v t A B 155 → ¬ v t A B 189 → ¬ v t A B 248 → False := by
  intro p
  have hw := (aux871.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 0 = Joint.decode 10 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 112 10 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [155, 189, 248] (by decide +kernel) hw

private theorem c37696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := (aux872.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 872 → ¬ v t A B 155 → ¬ v t A B 228 → False := by
  intro p
  have hw := (aux872.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 1 = Joint.decode 9 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 112 9 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [155, 228] (by decide +kernel) hw

private theorem c37699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 873 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux873.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 873 → ¬ v t A B 155 → ¬ v t A B 181 → False := by
  intro p
  have hw := (aux873.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 3 = Joint.decode 3 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 112 3 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 3 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [155, 181] (by decide +kernel) hw

private theorem c37702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 93 → False := by
  intro p; exact (aux874.mp p).elim

private theorem c37704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 73 → False := by
  intro p; exact (aux874.mp p).elim

private theorem c37706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 21 → False := by
  intro p; exact (aux874.mp p).elim

private theorem c37709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := ((aux875.mp p).1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux875.mp p).1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux875.mp p).1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 870 → ¬ v t A B 871 → ¬ v t A B 872 → ¬ v t A B 873 → ¬ v t A B 874 → ¬ v t A B 875 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux869.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux870.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,3} : Finset V), d = 0 ∨ d = 1 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux871.mpr h2)
    · exact n2b (aux872.mpr h2)
    · exact n2c (aux873.mpr h2)
  · exact n3b (aux875.mpr h3)

private theorem c37718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux876.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := ((aux876.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux876.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := ((aux876.mp p).2.1 1 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide,
      show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 80 (by decide) [0, 1, 2, 0, 3, 4, 2] rfl {0,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux876.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → v t A B 4 → ¬ v t A B 132 → False := by
  intro p hd deny
  have htr : triple t A {0,1,3} (({2,5,6} : Finset V).erase 5) {4,5} := by
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
        show ({4,5} : Finset V) = {4,5} by decide]
    exact (litTriple false 3 (by decide) [0, 0, 1, 0, 2, 2, 1] rfl {0,1,3} {2,6} {4,5} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 131 (by decide) [0, 1, 2, 3, 4, 2, 2] rfl {2,5,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux876.mp p).2.2 htr))

private theorem c37726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux877.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := ((aux877.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux877.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux877.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux877.mp p).2.1 3 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide,
      show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {0,1} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → v t A B 2 → ¬ v t A B 132 → False := by
  intro p hd deny
  have htr : triple t A {0,1,3} (({2,5,6} : Finset V).erase 6) {4,6} := by
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
        show ({4,6} : Finset V) = {4,6} by decide]
    exact (litTriple false 1 (by decide) [0, 0, 1, 0, 2, 1, 2] rfl {0,1,3} {2,5} {4,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 131 (by decide) [0, 1, 2, 3, 4, 2, 2] rfl {2,5,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux877.mp p).2.2 htr))

private theorem c37734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 1 → ¬ v t A B 869 → ¬ v t A B 876 → ¬ v t A B 877 → ¬ v t A B 9 → False := by
  intro p na869 na876 na877 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na869 (aux869.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na876 (aux876.mpr hand)
    · exact na877 (aux877.mpr hand)

private theorem c37735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 1 → ¬ v t A B 869 → ¬ v t A B 876 → ¬ v t A B 877 → ¬ v t A B 7 → False := by
  intro p na869 na876 na877 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
    exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na869 (aux869.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na876 (aux876.mpr hand)
    · exact na877 (aux877.mpr hand)

private theorem c37736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 1 → ¬ v t A B 869 → ¬ v t A B 876 → ¬ v t A B 877 → ¬ v t A B 3 → False := by
  intro p na869 na876 na877 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na869 (aux869.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na876 (aux876.mpr hand)
    · exact na877 (aux877.mpr hand)

private theorem c37737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := (aux878.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := aux879.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = {4,5,6} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 880 → ¬ v t A B 5 → ¬ v t A B 39 → ¬ v t A B 98 → False := by
  intro p
  have hw := (aux880.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 0 = Joint.decode 10 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 10 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 39, 98] (by decide +kernel) hw

private theorem c37743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 223 → False := by
  intro p deny
  have mem := (aux881.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 882 → ¬ v t A B 5 → ¬ v t A B 31 → False := by
  intro p
  have hw := (aux882.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 3 = Joint.decode 3 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 3 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 3 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 31] (by decide +kernel) hw

private theorem c37751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 223 → False := by
  intro p; exact (aux883.mp p).elim

private theorem c37758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 223 → False := by
  intro p deny
  have mem := ((aux884.mp p).1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 879 → ¬ v t A B 880 → ¬ v t A B 881 → ¬ v t A B 882 → ¬ v t A B 883 → ¬ v t A B 884 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux878.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux879.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,3} : Finset V), d = 0 ∨ d = 1 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux880.mpr h2)
    · exact n2b (aux881.mpr h2)
    · exact n2c (aux882.mpr h2)
  · exact n3b (aux884.mpr h3)

private theorem c37766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 885 → ¬ v t A B 243 → False := by
  intro p deny
  have mem := ((aux885.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 885 → ¬ v t A B 223 → False := by
  intro p deny
  have mem := ((aux885.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := (aux886.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 243 → False := by
  intro p deny
  have mem := ((aux886.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := ((aux886.mp p).2.1 0 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide,
      show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 94 (by decide) [0, 1, 2, 1, 3, 2, 4] rfl {1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 151 → ¬ v t A B 878 → ¬ v t A B 885 → ¬ v t A B 886 → ¬ v t A B 157 → False := by
  intro p na878 na885 na886 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
    exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na878 (aux878.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na885 (aux885.mpr hand)
    · exact na886 (aux886.mpr hand)

private theorem c37783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 151 → ¬ v t A B 878 → ¬ v t A B 885 → ¬ v t A B 886 → ¬ v t A B 153 → False := by
  intro p na878 na885 na886 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na878 (aux878.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na885 (aux885.mpr hand)
    · exact na886 (aux886.mpr hand)

private theorem c37784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := (aux887.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux887.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux887.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux887.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := (aux888.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {2,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux888.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := ((aux888.mp p).2.1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 80 (by decide) [0, 1, 2, 0, 3, 4, 2] rfl {2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux888.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux889.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := aux890.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = {0,1,4} by decide] at mem
  exact deny ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 891 → ¬ v t A B 161 → ¬ v t A B 165 → ¬ v t A B 169 → False := by
  intro p
  have hw := (aux891.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 96 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [161, 165, 169] (by decide +kernel) hw

private theorem c37805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux892.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux892.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 892 → ¬ v t A B 161 → ¬ v t A B 164 → ¬ v t A B 167 → False := by
  intro p
  have hw := (aux892.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 5 = Joint.decode 68 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 68 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [161, 164, 167] (by decide +kernel) hw

private theorem c37808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 893 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := (aux893.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 893 → ¬ v t A B 161 → ¬ v t A B 162 → ¬ v t A B 163 → False := by
  intro p
  have hw := (aux893.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 6 = Joint.decode 36 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 36 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [161, 162, 163] (by decide +kernel) hw

private theorem c37813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 894 → ¬ v t A B 33 → False := by
  intro p; exact (aux894.mp p).elim

private theorem c37814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 894 → ¬ v t A B 7 → False := by
  intro p; exact (aux894.mp p).elim

private theorem c37815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 894 → ¬ v t A B 24 → False := by
  intro p; exact (aux894.mp p).elim

private theorem c37820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux895.mp p).1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux895.mp p).1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux895.mp p).1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 892 → ¬ v t A B 893 → ¬ v t A B 894 → ¬ v t A B 895 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux889.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux890.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux891.mpr h2)
    · exact n2b (aux892.mpr h2)
    · exact n2c (aux893.mpr h2)
  · exact n3b (aux895.mpr h3)

private theorem c37828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 1 → ¬ v t A B 887 → ¬ v t A B 888 → ¬ v t A B 889 → ¬ v t A B 93 → False := by
  intro p na887 na888 na889 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na889 (aux889.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na887 (aux887.mpr hand)
    · exact na888 (aux888.mpr hand)

private theorem c37829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 1 → ¬ v t A B 887 → ¬ v t A B 888 → ¬ v t A B 889 → ¬ v t A B 73 → False := by
  intro p na887 na888 na889 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {2,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na889 (aux889.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na887 (aux887.mpr hand)
    · exact na888 (aux888.mpr hand)

private theorem c37830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 1 → ¬ v t A B 887 → ¬ v t A B 888 → ¬ v t A B 889 → ¬ v t A B 21 → False := by
  intro p na887 na888 na889 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na889 (aux889.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na887 (aux887.mpr hand)
    · exact na888 (aux888.mpr hand)

private theorem c37831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 243 → False := by
  intro p deny
  have mem := (aux896.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux896.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux896.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux896.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 897 → ¬ v t A B 223 → False := by
  intro p deny
  have mem := (aux897.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {2,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 897 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux897.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 897 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux897.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 897 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux897.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := (aux898.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 11 → False := by
  intro p deny
  have mem := aux899.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = {0,1,4} by decide] at mem
  exact deny ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 900 → ¬ v t A B 11 → ¬ v t A B 15 → ¬ v t A B 19 → False := by
  intro p
  have hw := (aux900.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 19 96 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 15, 19] (by decide +kernel) hw

private theorem c37852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 183 → False := by
  intro p deny
  have mem := (aux901.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 901 → ¬ v t A B 11 → ¬ v t A B 14 → ¬ v t A B 17 → False := by
  intro p
  have hw := (aux901.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 5 = Joint.decode 68 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 19 68 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 14, 17] (by decide +kernel) hw

private theorem c37855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 902 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := (aux902.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 902 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := (aux902.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 902 → ¬ v t A B 11 → ¬ v t A B 12 → ¬ v t A B 13 → False := by
  intro p
  have hw := (aux902.mp p).2.2
  rw [show insert (4 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 19 by decide,
      show ({2,5,6} : Finset V).erase 6 = Joint.decode 36 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 19 36 8)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 12, 13] (by decide +kernel) hw

private theorem c37860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 903 → ¬ v t A B 183 → False := by
  intro p; exact (aux903.mp p).elim

private theorem c37862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 903 → ¬ v t A B 174 → False := by
  intro p; exact (aux903.mp p).elim

private theorem c37863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 903 → ¬ v t A B 153 → False := by
  intro p; exact (aux903.mp p).elim

private theorem c37867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 183 → False := by
  intro p deny
  have mem := ((aux904.mp p).1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := ((aux904.mp p).1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux904.mp p).1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 899 → ¬ v t A B 900 → ¬ v t A B 901 → ¬ v t A B 902 → ¬ v t A B 903 → ¬ v t A B 904 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux898.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux899.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux900.mpr h2)
    · exact n2b (aux901.mpr h2)
    · exact n2c (aux902.mpr h2)
  · exact n3b (aux904.mpr h3)

private theorem c37875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 151 → ¬ v t A B 896 → ¬ v t A B 897 → ¬ v t A B 898 → ¬ v t A B 243 → False := by
  intro p na896 na897 na898 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 92 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na898 (aux898.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na896 (aux896.mpr hand)
    · exact na897 (aux897.mpr hand)

private theorem c37876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 151 → ¬ v t A B 896 → ¬ v t A B 897 → ¬ v t A B 898 → ¬ v t A B 223 → False := by
  intro p na896 na897 na898 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 72 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {2,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na898 (aux898.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na896 (aux896.mpr hand)
    · exact na897 (aux897.mpr hand)

private theorem c37877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 151 → ¬ v t A B 896 → ¬ v t A B 897 → ¬ v t A B 898 → ¬ v t A B 171 → False := by
  intro p na896 na897 na898 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na898 (aux898.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na896 (aux896.mpr hand)
    · exact na897 (aux897.mpr hand)

private theorem c37878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 905 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux905.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 906 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := aux906.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({4,5,6} : Finset V).erase 4) = {2,5,6} by decide] at mem
  exact deny ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 907 → ¬ v t A B 151 → ¬ v t A B 236 → ¬ v t A B 243 → False := by
  intro p
  have hw := (aux907.mp p).2.2
  rw [show insert (2 : V) (({4,5,6} : Finset V).erase 4) = Joint.decode 100 by decide,
      show ({0,1,3} : Finset V).erase 0 = Joint.decode 10 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 100 10 16)
    (fun q => Joint.decode 100 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 100).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [151, 236, 243] (by decide +kernel) hw

private theorem c37884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 908 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := (aux908.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 909 → ¬ v t A B 151 → ¬ v t A B 161 → ¬ v t A B 171 → False := by
  intro p
  have hw := (aux909.mp p).2.2
  rw [show insert (2 : V) (({4,5,6} : Finset V).erase 4) = Joint.decode 100 by decide,
      show ({0,1,3} : Finset V).erase 3 = Joint.decode 3 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 100 3 16)
    (fun q => Joint.decode 100 ∈ q ∧ (∃ s ∈ q, Joint.decode 3 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 100).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [151, 161, 171] (by decide +kernel) hw

private theorem c37892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 78 → False := by
  intro p; exact (aux910.mp p).elim

private theorem c37899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 911 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux911.mp p).1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 905 → ¬ v t A B 906 → ¬ v t A B 907 → ¬ v t A B 908 → ¬ v t A B 909 → ¬ v t A B 910 → ¬ v t A B 911 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux905.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux906.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,3} : Finset V), d = 0 ∨ d = 1 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux907.mpr h2)
    · exact n2b (aux908.mpr h2)
    · exact n2c (aux909.mpr h2)
  · exact n3b (aux911.mpr h3)

private theorem c37909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 912 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux912.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux913.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 5 → ¬ v t A B 905 → ¬ v t A B 912 → ¬ v t A B 913 → ¬ v t A B 9 → False := by
  intro p na905 na912 na913 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 36644 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 36644 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na905 (aux905.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 36644 2 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na912 (aux912.mpr hand)
    · exact na913 (aux913.mpr hand)

private theorem c37924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 5 → ¬ v t A B 905 → ¬ v t A B 912 → ¬ v t A B 913 → ¬ v t A B 6 → False := by
  intro p na905 na912 na913 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth false 5 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 36644 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 36644 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na905 (aux905.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 36644 2 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na912 (aux912.mpr hand)
    · exact na913 (aux913.mpr hand)

private theorem c37925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 914 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := (aux914.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 921 → ¬ v t A B 228 → False := by
  intro p deny
  have mem := ((aux921.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 922 → ¬ v t A B 228 → False := by
  intro p deny
  have mem := ((aux922.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 155 → ¬ v t A B 914 → ¬ v t A B 921 → ¬ v t A B 922 → ¬ v t A B 159 → False := by
  intro p na914 na921 na922 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 36644 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 36644 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na914 (aux914.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 36644 2 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na921 (aux921.mpr hand)
    · exact na922 (aux922.mpr hand)

private theorem c37972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 923 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := (aux923.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 97 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 923 → ¬ v t A B 103 → False := by
  intro p deny
  have mem := ((aux923.mp p).2.1 4 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 102 (by decide) [0, 1, 2, 1, 3, 4, 4] rfl {5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 923 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux923.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 923 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux923.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 5 → ¬ v t A B 923 → ¬ v t A B 98 → False := by
  intro p na923 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 97 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na923 (aux923.mpr hand)

private theorem c37981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 5 → ¬ v t A B 923 → ¬ v t A B 78 → False := by
  intro p na923 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 77 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na923 (aux923.mpr hand)

private theorem c37982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 5 → ¬ v t A B 923 → ¬ v t A B 31 → False := by
  intro p na923 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na923 (aux923.mpr hand)

private theorem c37983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 924 → ¬ v t A B 248 → False := by
  intro p deny
  have mem := (aux924.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 97 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 924 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux924.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 924 → ¬ v t A B 253 → False := by
  intro p deny
  have mem := ((aux924.mp p).2.1 4 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 102 (by decide) [0, 1, 2, 1, 3, 4, 4] rfl {5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 924 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux924.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 924 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := ((aux924.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 155 → ¬ v t A B 924 → ¬ v t A B 248 → False := by
  intro p na924 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 97 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na924 (aux924.mpr hand)

private theorem c37992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 155 → ¬ v t A B 924 → ¬ v t A B 228 → False := by
  intro p na924 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 77 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 36644 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36644 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na924 (aux924.mpr hand)

private theorem c37994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux925.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 165 → False := by
  intro p deny
  have mem := aux926.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = {3,5,6} by decide] at mem
  exact deny ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 927 → ¬ v t A B 165 → ¬ v t A B 196 → ¬ v t A B 274 → False := by
  intro p
  have hw := (aux927.mp p).2.2
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 104 by decide,
      show ({0,1,4} : Finset V).erase 0 = Joint.decode 18 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 18 4)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 18 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [165, 196, 274] (by decide +kernel) hw

private theorem c38000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux928.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 105 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {0,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux929.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 930 → ¬ v t A B 106 → False := by
  intro p; exact (aux930.mp p).elim

private theorem c38010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 930 → ¬ v t A B 21 → False := by
  intro p; exact (aux930.mp p).elim

private theorem c38015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 931 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux931.mp p).1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 105 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {0,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 931 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux931.mp p).1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 926 → ¬ v t A B 927 → ¬ v t A B 928 → ¬ v t A B 929 → ¬ v t A B 930 → ¬ v t A B 931 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux925.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux926.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,4} : Finset V), d = 0 ∨ d = 1 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux927.mpr h2)
    · exact n2b (aux928.mpr h2)
    · exact n2c (aux929.mpr h2)
  · exact n3b (aux931.mpr h3)

private theorem c38023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 119 → False := by
  intro p deny
  have mem := ((aux932.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux932.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 105 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {0,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux932.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux932.mp p).2.1 4 (by decide)).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide,
      show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {0,1} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 933 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux933.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {0,1,4} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 933 → ¬ v t A B 119 → False := by
  intro p deny
  have mem := ((aux933.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 933 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux933.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 105 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {0,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 933 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux933.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 11 → ¬ v t A B 925 → ¬ v t A B 932 → ¬ v t A B 933 → ¬ v t A B 19 → False := by
  intro p na925 na932 na933 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na925 (aux925.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na932 (aux932.mpr hand)
    · exact na933 (aux933.mpr hand)

private theorem c38040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 11 → ¬ v t A B 925 → ¬ v t A B 932 → ¬ v t A B 933 → ¬ v t A B 13 → False := by
  intro p na925 na932 na933 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
    exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {0,1,4} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na925 (aux925.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na932 (aux932.mpr hand)
    · exact na933 (aux933.mpr hand)

private theorem c38041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 169 → False := by
  intro p deny
  have mem := (aux934.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := aux935.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = {3,5,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 269 → False := by
  intro p deny
  have mem := (aux936.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 937 → ¬ v t A B 15 → ¬ v t A B 111 → False := by
  intro p
  have hw := (aux937.mp p).2.2
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 104 by decide,
      show ({0,1,4} : Finset V).erase 1 = Joint.decode 17 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 17 4)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [15, 111] (by decide +kernel) hw

private theorem c38050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := (aux938.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 939 → ¬ v t A B 269 → False := by
  intro p; exact (aux939.mp p).elim

private theorem c38060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 269 → False := by
  intro p deny
  have mem := ((aux940.mp p).1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 935 → ¬ v t A B 936 → ¬ v t A B 937 → ¬ v t A B 938 → ¬ v t A B 939 → ¬ v t A B 940 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux934.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux935.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,4} : Finset V), d = 0 ∨ d = 1 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux936.mpr h2)
    · exact n2b (aux937.mpr h2)
    · exact n2c (aux938.mpr h2)
  · exact n3b (aux940.mpr h3)

private theorem c38069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 941 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := (aux941.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {0,1,4} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 941 → ¬ v t A B 269 → False := by
  intro p deny
  have mem := ((aux941.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 942 → ¬ v t A B 269 → False := by
  intro p deny
  have mem := ((aux942.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 161 → ¬ v t A B 934 → ¬ v t A B 941 → ¬ v t A B 942 → ¬ v t A B 167 → False := by
  intro p na934 na941 na942 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {0,1,4} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na934 (aux934.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na941 (aux941.mpr hand)
    · exact na942 (aux942.mpr hand)

private theorem c38087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 161 → ¬ v t A B 934 → ¬ v t A B 941 → ¬ v t A B 942 → ¬ v t A B 163 → False := by
  intro p na934 na941 na942 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
    exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {0,1,4} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na934 (aux934.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36644 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na941 (aux941.mpr hand)
    · exact na942 (aux942.mpr hand)

private theorem c38088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 119 → False := by
  intro p deny
  have mem := (aux943.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux943.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := ((aux943.mp p).2.1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 126 (by decide) [0, 1, 2, 3, 1, 4, 2] rfl {2,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux943.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → v t A B 66 → ¬ v t A B 20 → False := by
  intro p hd deny
  have htr : triple t A {2,5,6} (({0,1,4} : Finset V).erase 0) {3,0} := by
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide,
        show ({3,0} : Finset V) = {0,3} by decide]
    exact (litTriple false 65 (by decide) [0, 1, 2, 0, 1, 2, 2] rfl {2,5,6} {1,4} {0,3} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 19 (by decide) [0, 0, 1, 2, 0, 3, 4] rfl {0,1,4} (by unfold matchesSingle; decide +kernel)).mpr ((aux943.mp p).2.2 htr))

private theorem c38096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux944.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 105 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 114 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 113 (by decide) [0, 1, 2, 3, 0, 4, 2] rfl {2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux945.mp p).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := aux946.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = {0,1,3} by decide] at mem
  exact deny ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 947 → ¬ v t A B 151 → ¬ v t A B 155 → ¬ v t A B 159 → False := by
  intro p
  have hw := (aux947.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 11 96 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [151, 155, 159] (by decide +kernel) hw

private theorem c38109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 948 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux948.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 948 → ¬ v t A B 151 → ¬ v t A B 154 → ¬ v t A B 157 → False := by
  intro p
  have hw := (aux948.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 5 = Joint.decode 68 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 11 68 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [151, 154, 157] (by decide +kernel) hw

private theorem c38112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := (aux949.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux949.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 949 → ¬ v t A B 151 → ¬ v t A B 152 → ¬ v t A B 153 → False := by
  intro p
  have hw := (aux949.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 6 = Joint.decode 36 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 11 36 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [151, 152, 153] (by decide +kernel) hw

private theorem c38117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 950 → ¬ v t A B 33 → False := by
  intro p; exact (aux950.mp p).elim

private theorem c38119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 950 → ¬ v t A B 24 → False := by
  intro p; exact (aux950.mp p).elim

private theorem c38120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 950 → ¬ v t A B 13 → False := by
  intro p; exact (aux950.mp p).elim

private theorem c38124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 951 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux951.mp p).1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 951 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux951.mp p).1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 951 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux951.mp p).1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 946 → ¬ v t A B 947 → ¬ v t A B 948 → ¬ v t A B 949 → ¬ v t A B 950 → ¬ v t A B 951 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux945.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux946.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux947.mpr h2)
    · exact n2b (aux948.mpr h2)
    · exact n2c (aux949.mpr h2)
  · exact n3b (aux951.mpr h3)

private theorem c38132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 11 → ¬ v t A B 943 → ¬ v t A B 944 → ¬ v t A B 945 → ¬ v t A B 119 → False := by
  intro p na943 na944 na945 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na945 (aux945.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na943 (aux943.mpr hand)
    · exact na944 (aux944.mpr hand)

private theorem c38133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 11 → ¬ v t A B 943 → ¬ v t A B 944 → ¬ v t A B 945 → ¬ v t A B 106 → False := by
  intro p na943 na944 na945 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 105 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na945 (aux945.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na943 (aux943.mpr hand)
    · exact na944 (aux944.mpr hand)

private theorem c38134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 11 → ¬ v t A B 943 → ¬ v t A B 944 → ¬ v t A B 945 → ¬ v t A B 21 → False := by
  intro p na943 na944 na945 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na945 (aux945.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na943 (aux943.mpr hand)
    · exact na944 (aux944.mpr hand)

private theorem c38135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 269 → False := by
  intro p deny
  have mem := (aux952.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 169 → False := by
  intro p deny
  have mem := ((aux952.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux952.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux952.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 271 → False := by
  intro p deny
  have mem := ((aux952.mp p).2.1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 120 (by decide) [0, 1, 2, 3, 1, 2, 4] rfl {2,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 256 → False := by
  intro p deny
  have mem := (aux953.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 105 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 169 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := (aux954.mp p).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 1 → False := by
  intro p deny
  have mem := aux955.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = {0,1,3} by decide] at mem
  exact deny ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 956 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  have hw := (aux956.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 11 96 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 5, 9] (by decide +kernel) hw

private theorem c38156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 957 → ¬ v t A B 183 → False := by
  intro p deny
  have mem := (aux957.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 957 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := (aux957.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 957 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 7 → False := by
  intro p
  have hw := (aux957.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 5 = Joint.decode 68 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 11 68 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 4, 7] (by decide +kernel) hw

private theorem c38159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 958 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := (aux958.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 958 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := (aux958.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 958 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  have hw := (aux958.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 6 = Joint.decode 36 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 11 36 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 2, 3] (by decide +kernel) hw

private theorem c38164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 183 → False := by
  intro p; exact (aux959.mp p).elim

private theorem c38165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 167 → False := by
  intro p; exact (aux959.mp p).elim

private theorem c38166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 174 → False := by
  intro p; exact (aux959.mp p).elim

private theorem c38167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 163 → False := by
  intro p; exact (aux959.mp p).elim

private theorem c38171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 960 → ¬ v t A B 183 → False := by
  intro p deny
  have mem := ((aux960.mp p).1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 960 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux960.mp p).1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 960 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := ((aux960.mp p).1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 960 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux960.mp p).1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 955 → ¬ v t A B 956 → ¬ v t A B 957 → ¬ v t A B 958 → ¬ v t A B 959 → ¬ v t A B 960 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux954.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux955.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux956.mpr h2)
    · exact n2b (aux957.mpr h2)
    · exact n2c (aux958.mpr h2)
  · exact n3b (aux960.mpr h3)

private theorem c38179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 161 → ¬ v t A B 952 → ¬ v t A B 953 → ¬ v t A B 954 → ¬ v t A B 269 → False := by
  intro p na952 na953 na954 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 118 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na954 (aux954.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na952 (aux952.mpr hand)
    · exact na953 (aux953.mpr hand)

private theorem c38180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 161 → ¬ v t A B 952 → ¬ v t A B 953 → ¬ v t A B 954 → ¬ v t A B 256 → False := by
  intro p na952 na953 na954 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 105 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na954 (aux954.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na952 (aux952.mpr hand)
    · exact na953 (aux953.mpr hand)

private theorem c38181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 161 → ¬ v t A B 952 → ¬ v t A B 953 → ¬ v t A B 954 → ¬ v t A B 171 → False := by
  intro p na952 na953 na954 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na954 (aux954.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na952 (aux952.mpr hand)
    · exact na953 (aux953.mpr hand)

private theorem c38276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := (aux979.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 123 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux979.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux979.mp p).2.1 3 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide,
      show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 128 (by decide) [0, 1, 2, 3, 1, 4, 4] rfl {5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 18 → False := by
  intro p deny
  have mem := ((aux979.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 17 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := ((aux979.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {3,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 15 → ¬ v t A B 979 → ¬ v t A B 124 → False := by
  intro p na979 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 123 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na979 (aux979.mpr hand)

private theorem c38285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 15 → ¬ v t A B 979 → ¬ v t A B 111 → False := by
  intro p na979 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 110 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na979 (aux979.mpr hand)

private theorem c38287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 274 → False := by
  intro p deny
  have mem := (aux980.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 123 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 169 → False := by
  intro p deny
  have mem := ((aux980.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := ((aux980.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 17 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 166 → False := by
  intro p deny
  have mem := ((aux980.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {3,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c38295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 165 → ¬ v t A B 980 → ¬ v t A B 274 → False := by
  intro p na980 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 123 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na980 (aux980.mpr hand)

private theorem c38296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36644) : v t A B 165 → ¬ v t A B 980 → ¬ v t A B 261 → False := by
  intro p na980 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 110 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36644 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36644 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na980 (aux980.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 36644 i j = true) : False := by
  have agree : Realizes G t 36644 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 36644 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R36644.unsat (v t A B) (show R36644.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 11 (by decide), no 12 (by decide)⟩⟩, ⟨⟨no 13 (by decide), no 14 (by decide)⟩, ⟨no 15 (by decide), no 16 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 17 (by decide), no 18 (by decide)⟩, ⟨no 19 (by decide), no 20 (by decide)⟩⟩, ⟨⟨no 23 (by decide), no 25 (by decide)⟩, ⟨no 30 (by decide), no 32 (by decide)⟩⟩⟩, ⟨⟨⟨no 65 (by decide), no 66 (by decide)⟩, ⟨no 68 (by decide), no 69 (by decide)⟩⟩, ⟨⟨no 72 (by decide), no 73 (by decide)⟩, ⟨no 74 (by decide), no 76 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 77 (by decide), no 80 (by decide)⟩, ⟨no 81 (by decide), no 82 (by decide)⟩⟩, ⟨⟨no 85 (by decide), no 86 (by decide)⟩, ⟨no 88 (by decide), no 89 (by decide)⟩⟩⟩, ⟨⟨⟨no 92 (by decide), no 93 (by decide)⟩, ⟨no 94 (by decide), no 96 (by decide)⟩⟩, ⟨⟨no 97 (by decide), no 100 (by decide)⟩, ⟨no 102 (by decide), no 105 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 107 (by decide), no 109 (by decide)⟩, ⟨no 110 (by decide), no 113 (by decide)⟩⟩, ⟨⟨no 115 (by decide), no 118 (by decide)⟩, ⟨no 119 (by decide), no 120 (by decide)⟩⟩⟩, ⟨⟨⟨no 122 (by decide), no 123 (by decide)⟩, ⟨no 126 (by decide), no 128 (by decide)⟩⟩, ⟨⟨no 131 (by decide), row712 h.agree (rest t A B)⟩, ⟨row714 h.agree (rest t A B), row715 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row716 h.agree (rest t A B), row717 h.agree (rest t A B)⟩, ⟨row718 h.agree (rest t A B), row719 h.agree (rest t A B)⟩⟩, ⟨⟨row721 h.agree (rest t A B), row722 h.agree (rest t A B)⟩, ⟨row728 h.agree (rest t A B), row729 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row732 h.agree (rest t A B), row838 h.agree (rest t A B)⟩, ⟨row839 h.agree (rest t A B), row848 h.agree (rest t A B)⟩⟩, ⟨⟨row849 h.agree (rest t A B), row850 h.agree (rest t A B)⟩, ⟨row851 h.agree (rest t A B), row867 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row886 h.agree (rest t A B), row890 h.agree (rest t A B)⟩, ⟨row891 h.agree (rest t A B), row996 h.agree (rest t A B)⟩⟩, ⟨⟨row997 h.agree (rest t A B), row998 h.agree (rest t A B)⟩, ⟨row1000 h.agree (rest t A B), row1002 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1003 h.agree (rest t A B), row1006 h.agree (rest t A B)⟩, ⟨row1007 h.agree (rest t A B), row1008 h.agree (rest t A B)⟩⟩, ⟨⟨row1009 h.agree (rest t A B), row1010 h.agree (rest t A B)⟩, ⟨row1012 h.agree (rest t A B), row1014 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1015 h.agree (rest t A B), row1017 h.agree (rest t A B)⟩, ⟨row1022 h.agree (rest t A B), row1032 h.agree (rest t A B)⟩⟩, ⟨⟨row1036 h.agree (rest t A B), row1037 h.agree (rest t A B)⟩, ⟨row1039 h.agree (rest t A B), row1182 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1183 h.agree (rest t A B), row1186 h.agree (rest t A B)⟩, ⟨row1187 h.agree (rest t A B), row1190 h.agree (rest t A B)⟩⟩, ⟨⟨row1192 h.agree (rest t A B), row1193 h.agree (rest t A B)⟩, ⟨row1194 h.agree (rest t A B), row1195 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1203 h.agree (rest t A B), row1213 h.agree (rest t A B)⟩, ⟨row1216 h.agree (rest t A B), row1218 h.agree (rest t A B)⟩⟩, ⟨⟨row1324 h.agree (rest t A B), row1325 h.agree (rest t A B)⟩, ⟨row1326 h.agree (rest t A B), row1328 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1329 h.agree (rest t A B), row1336 h.agree (rest t A B)⟩, ⟨row1337 h.agree (rest t A B), row1344 h.agree (rest t A B)⟩⟩, ⟨⟨row1492 h.agree (rest t A B), row1493 h.agree (rest t A B)⟩, ⟨row1506 h.agree (rest t A B), row1507 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1518 h.agree (rest t A B), row1519 h.agree (rest t A B)⟩, ⟨row1548 h.agree (rest t A B), row1552 h.agree (rest t A B)⟩⟩, ⟨⟨row1561 h.agree (rest t A B), row1684 h.agree (rest t A B)⟩, ⟨row1685 h.agree (rest t A B), row1686 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1687 h.agree (rest t A B), row1690 h.agree (rest t A B)⟩, ⟨row1692 h.agree (rest t A B), row1693 h.agree (rest t A B)⟩⟩, ⟨⟨row1694 h.agree (rest t A B), row1704 h.agree (rest t A B)⟩, ⟨row1705 h.agree (rest t A B), row1708 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1714 h.agree (rest t A B), row1718 h.agree (rest t A B)⟩, ⟨row1832 h.agree (rest t A B), row1833 h.agree (rest t A B)⟩⟩, ⟨⟨row1834 h.agree (rest t A B), row1835 h.agree (rest t A B)⟩, ⟨row1838 h.agree (rest t A B), row1842 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1861 h.agree (rest t A B), row1934 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1935 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1937 h.agree (rest t A B)⟩⟩, ⟨⟨row1940 h.agree (rest t A B), row1953 h.agree (rest t A B)⟩, ⟨row1957 h.agree (rest t A B), row2067 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2070 h.agree (rest t A B), row2071 h.agree (rest t A B)⟩, ⟨row2073 h.agree (rest t A B), row2221 h.agree (rest t A B)⟩⟩, ⟨⟨row2223 h.agree (rest t A B), row2225 h.agree (rest t A B)⟩, ⟨row2227 h.agree (rest t A B), row2254 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2409 h.agree (rest t A B), row2410 h.agree (rest t A B)⟩, ⟨row2413 h.agree (rest t A B), row2447 h.agree (rest t A B)⟩⟩, ⟨⟨row2551 h.agree (rest t A B), row2553 h.agree (rest t A B)⟩, ⟨row2568 h.agree (rest t A B), row2569 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2713 h.agree (rest t A B), row2730 h.agree (rest t A B)⟩, ⟨row2737 h.agree (rest t A B), row2909 h.agree (rest t A B)⟩⟩, ⟨⟨row2911 h.agree (rest t A B), row2913 h.agree (rest t A B)⟩, ⟨row2915 h.agree (rest t A B), row2917 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2923 h.agree (rest t A B), row2938 h.agree (rest t A B)⟩, ⟨row2943 h.agree (rest t A B), row3055 h.agree (rest t A B)⟩⟩, ⟨⟨row3058 h.agree (rest t A B), row3065 h.agree (rest t A B)⟩, ⟨row3158 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3159 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4352 h.agree (rest t A B), row4353 h.agree (rest t A B)⟩, ⟨row4354 h.agree (rest t A B), row4355 h.agree (rest t A B)⟩⟩, ⟨⟨row4478 h.agree (rest t A B), row4479 h.agree (rest t A B)⟩, ⟨row4492 h.agree (rest t A B), row4493 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4638 h.agree (rest t A B), row4639 h.agree (rest t A B)⟩, ⟨row4640 h.agree (rest t A B), row4641 h.agree (rest t A B)⟩⟩, ⟨⟨row4642 h.agree (rest t A B), row4644 h.agree (rest t A B)⟩, ⟨row4645 h.agree (rest t A B), row4758 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4759 h.agree (rest t A B), row4764 h.agree (rest t A B)⟩, ⟨row4765 h.agree (rest t A B), row4874 h.agree (rest t A B)⟩⟩, ⟨⟨row4876 h.agree (rest t A B), row4877 h.agree (rest t A B)⟩, ⟨row4882 h.agree (rest t A B), row4883 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4884 h.agree (rest t A B), row4894 h.agree (rest t A B)⟩, ⟨row4895 h.agree (rest t A B), row4907 h.agree (rest t A B)⟩⟩, ⟨⟨row5048 h.agree (rest t A B), row5049 h.agree (rest t A B)⟩, ⟨row5052 h.agree (rest t A B), row5053 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5218 h.agree (rest t A B), row5220 h.agree (rest t A B)⟩, ⟨row5224 h.agree (rest t A B), row5225 h.agree (rest t A B)⟩⟩, ⟨⟨row5226 h.agree (rest t A B), row5227 h.agree (rest t A B)⟩, ⟨row5238 h.agree (rest t A B), row5239 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5242 h.agree (rest t A B), row5246 h.agree (rest t A B)⟩, ⟨row5256 h.agree (rest t A B), row5257 h.agree (rest t A B)⟩⟩, ⟨⟨row5269 h.agree (rest t A B), row5270 h.agree (rest t A B)⟩, ⟨row5434 h.agree (rest t A B), row5435 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5438 h.agree (rest t A B), row5439 h.agree (rest t A B)⟩, ⟨row5572 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5573 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6754 h.agree (rest t A B), row6755 h.agree (rest t A B)⟩, ⟨row6760 h.agree (rest t A B), row6761 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6762 h.agree (rest t A B), row6763 h.agree (rest t A B)⟩, ⟨row6794 h.agree (rest t A B), row6871 h.agree (rest t A B)⟩⟩, ⟨⟨row6872 h.agree (rest t A B), row6873 h.agree (rest t A B)⟩, ⟨row6874 h.agree (rest t A B), row6875 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row6880 h.agree (rest t A B), row6881 h.agree (rest t A B)⟩, ⟨row6900 h.agree (rest t A B), row6901 h.agree (rest t A B)⟩⟩, ⟨⟨row6999 h.agree (rest t A B), row7003 h.agree (rest t A B)⟩, ⟨row7004 h.agree (rest t A B), row7005 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7018 h.agree (rest t A B), row7019 h.agree (rest t A B)⟩, ⟨row7046 h.agree (rest t A B), row7150 h.agree (rest t A B)⟩⟩, ⟨⟨row7151 h.agree (rest t A B), row7153 h.agree (rest t A B)⟩, ⟨row7154 h.agree (rest t A B), row7155 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7166 h.agree (rest t A B), row7178 h.agree (rest t A B)⟩, ⟨row7180 h.agree (rest t A B), row7254 h.agree (rest t A B)⟩⟩, ⟨⟨row7255 h.agree (rest t A B), row7258 h.agree (rest t A B)⟩, ⟨row7259 h.agree (rest t A B), row7272 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7273 h.agree (rest t A B), row7277 h.agree (rest t A B)⟩, ⟨row7405 h.agree (rest t A B), row7410 h.agree (rest t A B)⟩⟩, ⟨⟨row7411 h.agree (rest t A B), row7416 h.agree (rest t A B)⟩, ⟨row7417 h.agree (rest t A B), row7418 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7422 h.agree (rest t A B), row7424 h.agree (rest t A B)⟩, ⟨row7425 h.agree (rest t A B), row7428 h.agree (rest t A B)⟩⟩, ⟨⟨row7431 h.agree (rest t A B), row7444 h.agree (rest t A B)⟩, ⟨row7448 h.agree (rest t A B), row7449 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7451 h.agree (rest t A B), row7594 h.agree (rest t A B)⟩, ⟨row7595 h.agree (rest t A B), row7598 h.agree (rest t A B)⟩⟩, ⟨⟨row7599 h.agree (rest t A B), row7603 h.agree (rest t A B)⟩, ⟨row7604 h.agree (rest t A B), row7622 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7786 h.agree (rest t A B), row7787 h.agree (rest t A B)⟩, ⟨row7788 h.agree (rest t A B), row7789 h.agree (rest t A B)⟩⟩, ⟨⟨row7791 h.agree (rest t A B), row7795 h.agree (rest t A B)⟩, ⟨row7800 h.agree (rest t A B), row7803 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7813 h.agree (rest t A B), row7820 h.agree (rest t A B)⟩, ⟨row7824 h.agree (rest t A B), row7938 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row7939 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7942 h.agree (rest t A B)⟩, ⟨row7945 h.agree (rest t A B), row7946 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7947 h.agree (rest t A B), row8056 h.agree (rest t A B)⟩, ⟨row8057 h.agree (rest t A B), row8058 h.agree (rest t A B)⟩⟩, ⟨⟨row8059 h.agree (rest t A B), row8060 h.agree (rest t A B)⟩, ⟨row8061 h.agree (rest t A B), row8062 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8063 h.agree (rest t A B), row8218 h.agree (rest t A B)⟩, ⟨row8219 h.agree (rest t A B), row8222 h.agree (rest t A B)⟩⟩, ⟨⟨row8223 h.agree (rest t A B), row8228 h.agree (rest t A B)⟩, ⟨row8229 h.agree (rest t A B), row8364 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8365 h.agree (rest t A B), row8366 h.agree (rest t A B)⟩, ⟨row8367 h.agree (rest t A B), row8369 h.agree (rest t A B)⟩⟩, ⟨⟨row8510 h.agree (rest t A B), row8511 h.agree (rest t A B)⟩, ⟨row8524 h.agree (rest t A B), row8525 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8632 h.agree (rest t A B), row8633 h.agree (rest t A B)⟩, ⟨row8638 h.agree (rest t A B), row8639 h.agree (rest t A B)⟩⟩, ⟨⟨row8644 h.agree (rest t A B), row8645 h.agree (rest t A B)⟩, ⟨row8656 h.agree (rest t A B), row8674 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8678 h.agree (rest t A B), row8680 h.agree (rest t A B)⟩, ⟨row8850 h.agree (rest t A B), row8851 h.agree (rest t A B)⟩⟩, ⟨⟨row8854 h.agree (rest t A B), row8859 h.agree (rest t A B)⟩, ⟨row8872 h.agree (rest t A B), row9014 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9015 h.agree (rest t A B), row9016 h.agree (rest t A B)⟩, ⟨row9017 h.agree (rest t A B), row9028 h.agree (rest t A B)⟩⟩, ⟨⟨row9042 h.agree (rest t A B), row9052 h.agree (rest t A B)⟩, ⟨row9188 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9189 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row10370 h.agree (rest t A B), row10371 h.agree (rest t A B)⟩, ⟨row10372 h.agree (rest t A B), row10373 h.agree (rest t A B)⟩⟩, ⟨⟨row10374 h.agree (rest t A B), row10375 h.agree (rest t A B)⟩, ⟨row10412 h.agree (rest t A B), row10486 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10487 h.agree (rest t A B), row10489 h.agree (rest t A B)⟩, ⟨row10490 h.agree (rest t A B), row10492 h.agree (rest t A B)⟩⟩, ⟨⟨row10493 h.agree (rest t A B), row10520 h.agree (rest t A B)⟩, ⟨row10622 h.agree (rest t A B), row10623 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row10628 h.agree (rest t A B), row10629 h.agree (rest t A B)⟩, ⟨row10668 h.agree (rest t A B), row10766 h.agree (rest t A B)⟩⟩, ⟨⟨row10767 h.agree (rest t A B), row10774 h.agree (rest t A B)⟩, ⟨row10775 h.agree (rest t A B), row10790 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10866 h.agree (rest t A B), row10867 h.agree (rest t A B)⟩, ⟨row10870 h.agree (rest t A B), row10874 h.agree (rest t A B)⟩⟩, ⟨⟨row10888 h.agree (rest t A B), row10892 h.agree (rest t A B)⟩, ⟨row11020 h.agree (rest t A B), row11021 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11023 h.agree (rest t A B), row11024 h.agree (rest t A B)⟩, ⟨row11025 h.agree (rest t A B), row11032 h.agree (rest t A B)⟩⟩, ⟨⟨row11036 h.agree (rest t A B), row11038 h.agree (rest t A B)⟩, ⟨row11046 h.agree (rest t A B), row11056 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11058 h.agree (rest t A B), row11059 h.agree (rest t A B)⟩, ⟨row11070 h.agree (rest t A B), row11210 h.agree (rest t A B)⟩⟩, ⟨⟨row11214 h.agree (rest t A B), row11215 h.agree (rest t A B)⟩, ⟨row11238 h.agree (rest t A B), row11239 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11402 h.agree (rest t A B), row11403 h.agree (rest t A B)⟩, ⟨row11404 h.agree (rest t A B), row11410 h.agree (rest t A B)⟩⟩, ⟨⟨row11411 h.agree (rest t A B), row11416 h.agree (rest t A B)⟩, ⟨row11436 h.agree (rest t A B), row11440 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11441 h.agree (rest t A B), row11554 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11555 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11558 h.agree (rest t A B)⟩⟩, ⟨⟨row11559 h.agree (rest t A B), row11562 h.agree (rest t A B)⟩, ⟨row11563 h.agree (rest t A B), row11577 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11672 h.agree (rest t A B), row11673 h.agree (rest t A B)⟩, ⟨row11674 h.agree (rest t A B), row11675 h.agree (rest t A B)⟩⟩, ⟨⟨row11678 h.agree (rest t A B), row11715 h.agree (rest t A B)⟩, ⟨row11834 h.agree (rest t A B), row11835 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11836 h.agree (rest t A B), row11837 h.agree (rest t A B)⟩, ⟨row11838 h.agree (rest t A B), row11839 h.agree (rest t A B)⟩⟩, ⟨⟨row11841 h.agree (rest t A B), row11850 h.agree (rest t A B)⟩, ⟨row11854 h.agree (rest t A B), row11980 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row11981 h.agree (rest t A B), row11982 h.agree (rest t A B)⟩, ⟨row11983 h.agree (rest t A B), row11985 h.agree (rest t A B)⟩⟩, ⟨⟨row12010 h.agree (rest t A B), row12122 h.agree (rest t A B)⟩, ⟨row12123 h.agree (rest t A B), row12140 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12144 h.agree (rest t A B), row12248 h.agree (rest t A B)⟩, ⟨row12249 h.agree (rest t A B), row12251 h.agree (rest t A B)⟩⟩, ⟨⟨row12252 h.agree (rest t A B), row12253 h.agree (rest t A B)⟩, ⟨row12264 h.agree (rest t A B), row12265 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12266 h.agree (rest t A B), row12290 h.agree (rest t A B)⟩, ⟨row12291 h.agree (rest t A B), row12466 h.agree (rest t A B)⟩⟩, ⟨⟨row12470 h.agree (rest t A B), row12471 h.agree (rest t A B)⟩, ⟨row12475 h.agree (rest t A B), row12488 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12489 h.agree (rest t A B), row12630 h.agree (rest t A B)⟩, ⟨row12632 h.agree (rest t A B), row12644 h.agree (rest t A B)⟩⟩, ⟨⟨row12645 h.agree (rest t A B), row12647 h.agree (rest t A B)⟩, ⟨row12669 h.agree (rest t A B), row12804 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12805 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12809 h.agree (rest t A B)⟩, ⟨row12820 h.agree (rest t A B), row12925 h.agree (rest t A B)⟩⟩, ⟨⟨row12958 h.agree (rest t A B), row13061 h.agree (rest t A B)⟩, ⟨row13062 h.agree (rest t A B), row13193 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13208 h.agree (rest t A B), row13305 h.agree (rest t A B)⟩, ⟨row13308 h.agree (rest t A B), row13439 h.agree (rest t A B)⟩⟩, ⟨⟨row13476 h.agree (rest t A B), row13620 h.agree (rest t A B)⟩, ⟨row13657 h.agree (rest t A B), row13800 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13801 h.agree (rest t A B), row13964 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13965 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15202 h.agree (rest t A B)⟩⟩, ⟨⟨row15203 h.agree (rest t A B), row15204 h.agree (rest t A B)⟩, ⟨row15205 h.agree (rest t A B), row15306 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15307 h.agree (rest t A B), row15310 h.agree (rest t A B)⟩, ⟨row15311 h.agree (rest t A B), row15327 h.agree (rest t A B)⟩⟩, ⟨⟨row15480 h.agree (rest t A B), row15481 h.agree (rest t A B)⟩, ⟨row15482 h.agree (rest t A B), row15483 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row15484 h.agree (rest t A B), row15486 h.agree (rest t A B)⟩, ⟨row15487 h.agree (rest t A B), row15590 h.agree (rest t A B)⟩⟩, ⟨⟨row15591 h.agree (rest t A B), row15592 h.agree (rest t A B)⟩, ⟨row15593 h.agree (rest t A B), row15724 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15725 h.agree (rest t A B), row15726 h.agree (rest t A B)⟩, ⟨row15727 h.agree (rest t A B), row15732 h.agree (rest t A B)⟩⟩, ⟨⟨row15733 h.agree (rest t A B), row15734 h.agree (rest t A B)⟩, ⟨row15735 h.agree (rest t A B), row15737 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15742 h.agree (rest t A B), row15884 h.agree (rest t A B)⟩, ⟨row15885 h.agree (rest t A B), row15892 h.agree (rest t A B)⟩⟩, ⟨⟨row15893 h.agree (rest t A B), row16084 h.agree (rest t A B)⟩, ⟨row16086 h.agree (rest t A B), row16087 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16090 h.agree (rest t A B), row16092 h.agree (rest t A B)⟩, ⟨row16093 h.agree (rest t A B), row16097 h.agree (rest t A B)⟩⟩, ⟨⟨row16104 h.agree (rest t A B), row16106 h.agree (rest t A B)⟩, ⟨row16107 h.agree (rest t A B), row16108 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16111 h.agree (rest t A B), row16112 h.agree (rest t A B)⟩, ⟨row16118 h.agree (rest t A B), row16276 h.agree (rest t A B)⟩⟩, ⟨⟨row16277 h.agree (rest t A B), row16282 h.agree (rest t A B)⟩, ⟨row16283 h.agree (rest t A B), row16294 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16412 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16413 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17574 h.agree (rest t A B), row17575 h.agree (rest t A B)⟩⟩, ⟨⟨row17576 h.agree (rest t A B), row17577 h.agree (rest t A B)⟩, ⟨row17578 h.agree (rest t A B), row17579 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17688 h.agree (rest t A B), row17689 h.agree (rest t A B)⟩, ⟨row17690 h.agree (rest t A B), row17691 h.agree (rest t A B)⟩⟩, ⟨⟨row17692 h.agree (rest t A B), row17693 h.agree (rest t A B)⟩, ⟨row17696 h.agree (rest t A B), row17697 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17813 h.agree (rest t A B), row17815 h.agree (rest t A B)⟩, ⟨row17816 h.agree (rest t A B), row17817 h.agree (rest t A B)⟩⟩, ⟨⟨row17818 h.agree (rest t A B), row17819 h.agree (rest t A B)⟩, ⟨row17980 h.agree (rest t A B), row17981 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row17983 h.agree (rest t A B), row17984 h.agree (rest t A B)⟩, ⟨row17985 h.agree (rest t A B), row17992 h.agree (rest t A B)⟩⟩, ⟨⟨row18102 h.agree (rest t A B), row18106 h.agree (rest t A B)⟩, ⟨row18107 h.agree (rest t A B), row18109 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18122 h.agree (rest t A B), row18123 h.agree (rest t A B)⟩, ⟨row18265 h.agree (rest t A B), row18266 h.agree (rest t A B)⟩⟩, ⟨⟨row18270 h.agree (rest t A B), row18271 h.agree (rest t A B)⟩, ⟨row18277 h.agree (rest t A B), row18281 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18283 h.agree (rest t A B), row18291 h.agree (rest t A B)⟩, ⟨row18304 h.agree (rest t A B), row18305 h.agree (rest t A B)⟩⟩, ⟨⟨row18444 h.agree (rest t A B), row18445 h.agree (rest t A B)⟩, ⟨row18448 h.agree (rest t A B), row18449 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18451 h.agree (rest t A B), row18454 h.agree (rest t A B)⟩, ⟨row18476 h.agree (rest t A B), row18477 h.agree (rest t A B)⟩⟩, ⟨⟨row18634 h.agree (rest t A B), row18635 h.agree (rest t A B)⟩, ⟨row18636 h.agree (rest t A B), row18637 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18639 h.agree (rest t A B), row18642 h.agree (rest t A B)⟩, ⟨row18643 h.agree (rest t A B), row18670 h.agree (rest t A B)⟩⟩, ⟨⟨row18762 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18763 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18768 h.agree (rest t A B), row18769 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18774 h.agree (rest t A B), row18775 h.agree (rest t A B)⟩, ⟨row18884 h.agree (rest t A B), row18885 h.agree (rest t A B)⟩⟩, ⟨⟨row18888 h.agree (rest t A B), row18889 h.agree (rest t A B)⟩, ⟨row18892 h.agree (rest t A B), row18893 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19070 h.agree (rest t A B), row19076 h.agree (rest t A B)⟩, ⟨row19082 h.agree (rest t A B), row19083 h.agree (rest t A B)⟩⟩, ⟨⟨row19103 h.agree (rest t A B), row19228 h.agree (rest t A B)⟩, ⟨row19234 h.agree (rest t A B), row19235 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19392 h.agree (rest t A B), row19396 h.agree (rest t A B)⟩, ⟨row19397 h.agree (rest t A B), row19406 h.agree (rest t A B)⟩⟩, ⟨⟨row19407 h.agree (rest t A B), row19410 h.agree (rest t A B)⟩, ⟨row19514 h.agree (rest t A B), row19518 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row19519 h.agree (rest t A B), row19524 h.agree (rest t A B)⟩, ⟨row19525 h.agree (rest t A B), row19538 h.agree (rest t A B)⟩⟩, ⟨⟨row19548 h.agree (rest t A B), row19549 h.agree (rest t A B)⟩, ⟨row19550 h.agree (rest t A B), row19551 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19702 h.agree (rest t A B), row19703 h.agree (rest t A B)⟩, ⟨row19706 h.agree (rest t A B), row19707 h.agree (rest t A B)⟩⟩, ⟨⟨row19720 h.agree (rest t A B), row19848 h.agree (rest t A B)⟩, ⟨row19849 h.agree (rest t A B), row19850 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19851 h.agree (rest t A B), row19856 h.agree (rest t A B)⟩, ⟨row19857 h.agree (rest t A B), row19872 h.agree (rest t A B)⟩⟩, ⟨⟨row19873 h.agree (rest t A B), row19878 h.agree (rest t A B)⟩, ⟨row19982 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19983 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row21144 h.agree (rest t A B), row21145 h.agree (rest t A B)⟩, ⟨row21146 h.agree (rest t A B), row21147 h.agree (rest t A B)⟩⟩, ⟨⟨row21149 h.agree (rest t A B), row21258 h.agree (rest t A B)⟩, ⟨row21259 h.agree (rest t A B), row21261 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21262 h.agree (rest t A B), row21263 h.agree (rest t A B)⟩, ⟨row21265 h.agree (rest t A B), row21285 h.agree (rest t A B)⟩⟩, ⟨⟨row21383 h.agree (rest t A B), row21385 h.agree (rest t A B)⟩, ⟨row21388 h.agree (rest t A B), row21389 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21550 h.agree (rest t A B), row21551 h.agree (rest t A B)⟩, ⟨row21553 h.agree (rest t A B), row21556 h.agree (rest t A B)⟩⟩, ⟨⟨row21557 h.agree (rest t A B), row21673 h.agree (rest t A B)⟩, ⟨row21675 h.agree (rest t A B), row21677 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21678 h.agree (rest t A B), row21679 h.agree (rest t A B)⟩, ⟨row21696 h.agree (rest t A B), row21700 h.agree (rest t A B)⟩⟩, ⟨⟨row21701 h.agree (rest t A B), row21834 h.agree (rest t A B)⟩, ⟨row21835 h.agree (rest t A B), row21839 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21845 h.agree (rest t A B), row21848 h.agree (rest t A B)⟩, ⟨row21852 h.agree (rest t A B), row21853 h.agree (rest t A B)⟩⟩, ⟨⟨row21856 h.agree (rest t A B), row21857 h.agree (rest t A B)⟩, ⟨row22014 h.agree (rest t A B), row22018 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row22019 h.agree (rest t A B), row22021 h.agree (rest t A B)⟩, ⟨row22027 h.agree (rest t A B), row22043 h.agree (rest t A B)⟩⟩, ⟨⟨row22204 h.agree (rest t A B), row22205 h.agree (rest t A B)⟩, ⟨row22206 h.agree (rest t A B), row22212 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22213 h.agree (rest t A B), row22214 h.agree (rest t A B)⟩, ⟨row22225 h.agree (rest t A B), row22239 h.agree (rest t A B)⟩⟩, ⟨⟨row22332 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22333 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22336 h.agree (rest t A B), row22337 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22342 h.agree (rest t A B), row22343 h.agree (rest t A B)⟩, ⟨row22450 h.agree (rest t A B), row22451 h.agree (rest t A B)⟩⟩, ⟨⟨row22458 h.agree (rest t A B), row22459 h.agree (rest t A B)⟩, ⟨row22460 h.agree (rest t A B), row22642 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22645 h.agree (rest t A B), row22646 h.agree (rest t A B)⟩, ⟨row22647 h.agree (rest t A B), row22666 h.agree (rest t A B)⟩⟩, ⟨⟨row22802 h.agree (rest t A B), row22804 h.agree (rest t A B)⟩, ⟨row22805 h.agree (rest t A B), row22807 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22962 h.agree (rest t A B), row22963 h.agree (rest t A B)⟩, ⟨row22976 h.agree (rest t A B), row22980 h.agree (rest t A B)⟩⟩, ⟨⟨row23082 h.agree (rest t A B), row23083 h.agree (rest t A B)⟩, ⟨row23086 h.agree (rest t A B), row23096 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23097 h.agree (rest t A B), row23100 h.agree (rest t A B)⟩, ⟨row23122 h.agree (rest t A B), row23272 h.agree (rest t A B)⟩⟩, ⟨⟨row23276 h.agree (rest t A B), row23277 h.agree (rest t A B)⟩, ⟨row23279 h.agree (rest t A B), row23290 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23291 h.agree (rest t A B), row23418 h.agree (rest t A B)⟩, ⟨row23420 h.agree (rest t A B), row23428 h.agree (rest t A B)⟩⟩, ⟨⟨row23429 h.agree (rest t A B), row23431 h.agree (rest t A B)⟩, ⟨row23448 h.agree (rest t A B), row23449 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23552 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23553 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row26907 h.agree (rest t A B), row27017 h.agree (rest t A B)⟩⟩, ⟨⟨row27107 h.agree (rest t A B), row27271 h.agree (rest t A B)⟩, ⟨row27421 h.agree (rest t A B), row27581 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row27715 h.agree (rest t A B), row27897 h.agree (rest t A B)⟩, ⟨row28057 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row31514 h.agree (rest t A B)⟩⟩, ⟨⟨row31515 h.agree (rest t A B), row31516 h.agree (rest t A B)⟩, ⟨row31522 h.agree (rest t A B), row31523 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31528 h.agree (rest t A B), row31638 h.agree (rest t A B)⟩, ⟨row31645 h.agree (rest t A B), row31678 h.agree (rest t A B)⟩⟩, ⟨⟨row31679 h.agree (rest t A B), row31816 h.agree (rest t A B)⟩, ⟨row31817 h.agree (rest t A B), row31930 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row31936 h.agree (rest t A B), row31937 h.agree (rest t A B)⟩, ⟨row32110 h.agree (rest t A B), row32111 h.agree (rest t A B)⟩⟩, ⟨⟨row32268 h.agree (rest t A B), row32269 h.agree (rest t A B)⟩, ⟨row32434 h.agree (rest t A B), row32438 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32439 h.agree (rest t A B), row32454 h.agree (rest t A B)⟩, ⟨row32455 h.agree (rest t A B), row32554 h.agree (rest t A B)⟩⟩, ⟨⟨row32555 h.agree (rest t A B), row32558 h.agree (rest t A B)⟩, ⟨row32559 h.agree (rest t A B), row32580 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row32692 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row32693 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row34924 h.agree (rest t A B), row34925 h.agree (rest t A B)⟩⟩, ⟨⟨row34926 h.agree (rest t A B), row34938 h.agree (rest t A B)⟩, ⟨row34958 h.agree (rest t A B), row34959 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row35048 h.agree (rest t A B), row35052 h.agree (rest t A B)⟩, ⟨row35053 h.agree (rest t A B), row35064 h.agree (rest t A B)⟩⟩, ⟨⟨row35224 h.agree (rest t A B), row35225 h.agree (rest t A B)⟩, ⟨row35342 h.agree (rest t A B), row35343 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row35518 h.agree (rest t A B), row35519 h.agree (rest t A B)⟩, ⟨row35674 h.agree (rest t A B), row35675 h.agree (rest t A B)⟩⟩, ⟨⟨row35844 h.agree (rest t A B), row35845 h.agree (rest t A B)⟩, ⟨row35864 h.agree (rest t A B), row35868 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row35964 h.agree (rest t A B), row35968 h.agree (rest t A B)⟩, ⟨row35990 h.agree (rest t A B), row35991 h.agree (rest t A B)⟩⟩, ⟨⟨row36102 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row36103 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row36116 h.agree (rest t A B), row36236 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row36372 h.agree (rest t A B), row36496 h.agree (rest t A B)⟩, ⟨row36660 h.agree (rest t A B), row36820 h.agree (rest t A B)⟩⟩, ⟨⟨row36992 h.agree (rest t A B), row37120 h.agree (rest t A B)⟩, ⟨row37264 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c37266 h⟩⟩⟩, ⟨⟨⟨c37267 h, c37268⟩, ⟨c37269, c37270⟩⟩, ⟨⟨c37271, c37273⟩, ⟨c37277, c37279⟩⟩⟩⟩, ⟨⟨⟨⟨c37281, c37297 h⟩, ⟨c37298 h, c37301⟩⟩, ⟨⟨c37302, c37308⟩, ⟨c37310, c37312⟩⟩⟩, ⟨⟨⟨c37313 h, c37316⟩, ⟨c37318, c37319⟩⟩, ⟨⟨c37320, c37323⟩, ⟨c37325, c37327⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c37328 h, c37329 h⟩, ⟨c37330, c37331⟩⟩, ⟨⟨c37332, c37333⟩, ⟨c37335, c37336⟩⟩⟩, ⟨⟨⟨c37339, c37341⟩, ⟨c37343, c37344 h⟩⟩, ⟨⟨c37350, c37351⟩, ⟨c37359 h, c37360 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37362, c37363⟩, ⟨c37364, c37366⟩⟩, ⟨⟨c37367, c37370⟩, ⟨c37372, c37374⟩⟩⟩, ⟨⟨⟨c37375 h, c37376⟩, ⟨c37380, c37385⟩⟩, ⟨⟨c37387, c37389⟩, ⟨c37390 h, c37391 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c37393, c37394⟩, ⟨c37395, c37397⟩⟩, ⟨⟨c37401, c37403⟩, ⟨c37405, c37406 h⟩⟩⟩, ⟨⟨⟨c37407, c37421 h⟩, ⟨c37422 h, c37426⟩⟩, ⟨⟨c37432, c37434⟩, ⟨c37436, c37437 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37438, c37452 h⟩, ⟨c37453 h, c37455⟩⟩, ⟨⟨c37456, c37457⟩, ⟨c37459, c37460⟩⟩⟩, ⟨⟨⟨c37463, c37465⟩, ⟨c37467, c37468 h⟩⟩, ⟨⟨c37474, c37475⟩, ⟨c37483 h, c37484 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c37486, c37487⟩, ⟨c37488, c37490⟩⟩, ⟨⟨c37491, c37494⟩, ⟨c37496, c37498⟩⟩⟩, ⟨⟨⟨c37499 h, c37500⟩, ⟨c37522 h, c37524 h⟩⟩, ⟨⟨c37534 h, c37536 h⟩, ⟨c37546 h, c37547 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37548, c37549⟩, ⟨c37550, c37551⟩⟩, ⟨⟨c37553, c37554⟩, ⟨c37555, c37562 h⟩⟩⟩, ⟨⟨⟨c37565, c37566⟩, ⟨c37569, c37570⟩⟩, ⟨⟨c37572, c37574⟩, ⟨c37576, c37577 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c37578 h, c37582⟩, ⟨c37585, c37593 h⟩⟩, ⟨⟨c37595, c37597⟩, ⟨c37600, c37616 h⟩⟩⟩, ⟨⟨⟨c37617 h, c37618⟩, ⟨c37619, c37620⟩⟩, ⟨⟨c37623, c37624⟩, ⟨c37625, c37632 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37634, c37635⟩, ⟨c37636, c37637⟩⟩, ⟨⟨c37639, c37640⟩, ⟨c37642, c37644⟩⟩⟩, ⟨⟨⟨c37646, c37647 h⟩, ⟨c37648 h, c37649⟩⟩, ⟨⟨c37652, c37653⟩, ⟨c37655, c37658⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c37660, c37662⟩, ⟨c37663 h, c37664⟩⟩, ⟨⟨c37665, c37667⟩, ⟨c37670, c37671⟩⟩⟩, ⟨⟨⟨c37678 h, c37679 h⟩, ⟨c37680 h, c37681 h⟩⟩, ⟨⟨c37682 h, c37684 h⟩, ⟨c37685 h, c37686 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37687 h, c37689 h⟩, ⟨c37690, c37691⟩⟩, ⟨⟨c37693, c37694 h⟩, ⟨c37696, c37697 h⟩⟩⟩, ⟨⟨⟨c37699, c37700 h⟩, ⟨c37702, c37704⟩⟩, ⟨⟨c37706, c37709⟩, ⟨c37711, c37713⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c37717, c37718⟩, ⟨c37719, c37721⟩⟩, ⟨⟨c37722, c37723⟩, ⟨c37725, c37726⟩⟩⟩, ⟨⟨⟨c37727, c37729⟩, ⟨c37731, c37732⟩⟩, ⟨⟨c37733, c37734 h⟩, ⟨c37735 h, c37736 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37737, c37738⟩, ⟨c37741 h, c37743⟩⟩, ⟨⟨c37747 h, c37751⟩, ⟨c37758, c37764⟩⟩⟩, ⟨⟨⟨c37766, c37768⟩, ⟨c37773, c37774⟩⟩, ⟨⟨c37775, c37782 h⟩, ⟨c37783 h, c37784⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c37785, c37787⟩, ⟨c37789, c37792⟩⟩, ⟨⟨c37795, c37796⟩, ⟨c37797, c37800⟩⟩⟩, ⟨⟨⟨c37801, c37804 h⟩, ⟨c37805, c37806⟩⟩, ⟨⟨c37807 h, c37808⟩, ⟨c37810 h, c37813⟩⟩⟩⟩, ⟨⟨⟨⟨c37814, c37815⟩, ⟨c37820, c37821⟩⟩, ⟨⟨c37822, c37827⟩, ⟨c37828 h, c37829 h⟩⟩⟩, ⟨⟨⟨c37830 h, c37831⟩, ⟨c37832, c37834⟩⟩, ⟨⟨c37836, c37839⟩, ⟨c37840, c37842⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c37844, c37847⟩, ⟨c37848, c37851 h⟩⟩, ⟨⟨c37852, c37854 h⟩, ⟨c37855, c37856⟩⟩⟩, ⟨⟨⟨c37857 h, c37860⟩, ⟨c37862, c37863⟩⟩, ⟨⟨c37867, c37869⟩, ⟨c37870, c37874⟩⟩⟩⟩, ⟨⟨⟨⟨c37875 h, c37876 h⟩, ⟨c37877 h, c37878⟩⟩, ⟨⟨c37879, c37882 h⟩, ⟨c37884, c37888 h⟩⟩⟩, ⟨⟨⟨c37892, c37899⟩, ⟨c37905, c37909⟩⟩, ⟨⟨c37917, c37922 h⟩, ⟨c37924 h, c37925⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c37956, c37964⟩, ⟨c37969 h, c37972⟩⟩, ⟨⟨c37974, c37975⟩, ⟨c37977, c37980 h⟩⟩⟩, ⟨⟨⟨c37981 h, c37982 h⟩, ⟨c37983, c37984⟩⟩, ⟨⟨c37985, c37986⟩, ⟨c37988, c37991 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37992 h, c37994⟩, ⟨c37995, c37998 h⟩⟩, ⟨⟨c38000, c38003⟩, ⟨c38008, c38010⟩⟩⟩, ⟨⟨⟨c38015, c38017⟩, ⟨c38021, c38023⟩⟩, ⟨⟨c38025, c38027⟩, ⟨c38028, c38030⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c38031, c38033⟩, ⟨c38035, c38038 h⟩⟩, ⟨⟨c38040 h, c38041⟩, ⟨c38042, c38044⟩⟩⟩, ⟨⟨⟨c38048 h, c38050⟩, ⟨c38053, c38060⟩⟩, ⟨⟨c38068, c38069⟩, ⟨c38070, c38078⟩⟩⟩⟩, ⟨⟨⟨⟨c38086 h, c38087 h⟩, ⟨c38088, c38091⟩⟩, ⟨⟨c38092, c38093⟩, ⟨c38095, c38096⟩⟩⟩, ⟨⟨⟨c38099, c38100⟩, ⟨c38101, c38104⟩⟩, ⟨⟨c38105, c38108 h⟩, ⟨c38109, c38111 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c38112, c38113⟩, ⟨c38114 h, c38117⟩⟩, ⟨⟨c38119, c38120⟩, ⟨c38124, c38126⟩⟩⟩, ⟨⟨⟨c38127, c38131⟩, ⟨c38132 h, c38133 h⟩⟩, ⟨⟨c38134 h, c38135⟩, ⟨c38136, c38138⟩⟩⟩⟩, ⟨⟨⟨⟨c38140, c38141⟩, ⟨c38143, c38144⟩⟩, ⟨⟨c38146, c38148⟩, ⟨c38151, c38152⟩⟩⟩, ⟨⟨⟨c38155 h, c38156⟩, ⟨c38157, c38158 h⟩⟩, ⟨⟨c38159, c38160⟩, ⟨c38161 h, c38164⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c38165, c38166⟩, ⟨c38167, c38171⟩⟩, ⟨⟨c38172, c38173⟩, ⟨c38174, c38178⟩⟩⟩, ⟨⟨⟨c38179 h, c38180 h⟩, ⟨c38181 h, c38276⟩⟩, ⟨⟨c38277, c38278⟩, ⟨c38279, c38281⟩⟩⟩⟩, ⟨⟨⟨c38284 h, c38285 h⟩, ⟨c38287, c38288⟩⟩, ⟨⟨c38290, c38292⟩, ⟨c38295 h, c38296 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble36644
