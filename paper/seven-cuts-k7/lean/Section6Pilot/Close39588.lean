import Section6Pilot.Attach39588
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch24
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39588
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39588 Attach39588 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 803 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩
  | 806 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩
  | 809 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩
  | 812 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩
  | 815 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩
  | 818 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩
  | 819 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 4
  | 820 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 5
  | 824 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩
  | 827 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,0,5,3⟩
  | 830 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,1,0⟩
  | 831 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,0⟩ 3
  | 832 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,0⟩ 5
  | 833 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,0,5,3⟩
  | 839 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,5,6⟩
  | 840 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,6⟩ 1
  | 841 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,6⟩ 3
  | 842 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,1,3⟩
  | 843 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,1,3⟩ 5
  | 844 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,1,3⟩ 6
  | 845 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,5,6⟩
  | 851 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,5,4⟩
  | 854 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,0⟩
  | 855 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 4
  | 856 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 5
  | 857 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,5,4⟩
  | 860 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,0⟩
  | 861 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,0⟩ 4
  | 862 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,0⟩ 5
  | 863 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,5,3⟩
  | 866 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,1,6⟩
  | 867 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 3
  | 868 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 5
  | 872 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,3,1,6⟩
  | 873 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 3
  | 874 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 5
  | 875 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,2,4⟩
  | 876 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 0
  | 877 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 5
  | 878 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,0⟩
  | 881 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,2,4⟩
  | 882 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 0
  | 883 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 5
  | 884 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,0⟩
  | 887 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,1,3⟩
  | 890 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,5,0⟩
  | 891 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,0⟩ 1
  | 892 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,0⟩ 3
  | 893 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,1,3⟩
  | 894 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,1,3⟩ 0
  | 895 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,1,3⟩ 5
  | 896 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,5,0⟩
  | 897 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,0⟩ 1
  | 898 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,0⟩ 3
  | 899 => endFull t A B {0,1,3} {2,4,6} 5 2
  | 906 => ordFull t A {0,1,3} {2,4,6} 5 4
  | 907 => ordFull t A {0,1,3} {2,4,6} 5 6
  | 908 => endFull t B A {0,1,3} {2,4,6} 5 2
  | 915 => ordFull t B {0,1,3} {2,4,6} 5 4
  | 916 => ordFull t B {0,1,3} {2,4,6} 5 6
  | 917 => ordFull t A {2,4,6} {0,1,3} 5 0
  | 918 => endFull t A B {2,4,6} {0,1,3} 5 1
  | 925 => ordFull t A {2,4,6} {0,1,3} 5 3
  | 926 => ordFull t B {2,4,6} {0,1,3} 5 0
  | 927 => endFull t B A {2,4,6} {0,1,3} 5 1
  | 928 => endC1 t A {2,4,6} {0,1,3} 5 1
  | 929 => endC2 t B A {2,4,6} {0,1,3} 5 1 2
  | 930 => endC2 t B A {2,4,6} {0,1,3} 5 1 4
  | 931 => endC2 t B A {2,4,6} {0,1,3} 5 1 6
  | 932 => False
  | 933 => endC3b t B A {2,4,6} {0,1,3} 5 1
  | 934 => ordFull t B {2,4,6} {0,1,3} 5 3
  | 935 => ordFull t A {0,1,3} {4,5,6} 2 4
  | 936 => endFull t A B {0,1,3} {4,5,6} 2 5
  | 943 => ordFull t A {0,1,3} {4,5,6} 2 6
  | 944 => ordFull t B {0,1,3} {4,5,6} 2 4
  | 945 => endFull t B A {0,1,3} {4,5,6} 2 5
  | 952 => ordFull t B {0,1,3} {4,5,6} 2 6
  | 953 => ordFull t A {4,5,6} {0,1,3} 2 0
  | 954 => ordFull t B {4,5,6} {0,1,3} 2 0
  | 955 => endFull t A B {0,2,4} {1,3,6} 5 1
  | 962 => ordFull t A {0,2,4} {1,3,6} 5 3
  | 963 => ordFull t A {0,2,4} {1,3,6} 5 6
  | 964 => endFull t B A {0,2,4} {1,3,6} 5 1
  | 965 => endC1 t A {0,2,4} {1,3,6} 5 1
  | 966 => endC2 t B A {0,2,4} {1,3,6} 5 1 0
  | 967 => endC2 t B A {0,2,4} {1,3,6} 5 1 2
  | 968 => endC2 t B A {0,2,4} {1,3,6} 5 1 4
  | 969 => False
  | 970 => endC3b t B A {0,2,4} {1,3,6} 5 1
  | 971 => ordFull t B {0,2,4} {1,3,6} 5 3
  | 972 => ordFull t B {0,2,4} {1,3,6} 5 6
  | 973 => ordFull t A {1,3,6} {0,2,4} 5 0
  | 974 => endFull t A B {1,3,6} {0,2,4} 5 2
  | 981 => ordFull t A {1,3,6} {0,2,4} 5 4
  | 982 => ordFull t B {1,3,6} {0,2,4} 5 0
  | 983 => endFull t B A {1,3,6} {0,2,4} 5 2
  | 990 => ordFull t B {1,3,6} {0,2,4} 5 4
  | 991 => ordFull t A {0,2,4} {3,5,6} 1 3
  | 992 => endFull t A B {0,2,4} {3,5,6} 1 5
  | 999 => ordFull t A {0,2,4} {3,5,6} 1 6
  | 1000 => ordFull t B {0,2,4} {3,5,6} 1 3
  | 1001 => endFull t B A {0,2,4} {3,5,6} 1 5
  | 1008 => ordFull t B {0,2,4} {3,5,6} 1 6
  | 1009 => ordFull t A {3,5,6} {0,2,4} 1 0
  | 1010 => ordFull t B {3,5,6} {0,2,4} 1 0
  | 1011 => ordFull t A {0,3,5} {2,4,6} 1 6
  | 1012 => ordFull t B {0,3,5} {2,4,6} 1 6
  | 1013 => ordFull t A {2,4,6} {0,3,5} 1 0
  | 1014 => ordFull t A {2,4,6} {0,3,5} 1 3
  | 1015 => endFull t A B {2,4,6} {0,3,5} 1 5
  | 1022 => ordFull t B {2,4,6} {0,3,5} 1 0
  | 1023 => ordFull t B {2,4,6} {0,3,5} 1 3
  | 1024 => endFull t B A {2,4,6} {0,3,5} 1 5
  | 1031 => ordFull t A {0,4,5} {1,3,6} 2 6
  | 1032 => ordFull t B {0,4,5} {1,3,6} 2 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39588.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach39588.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach39588.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach39588.val Selector.valuation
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

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

private theorem aux819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 819 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 819 (by decide)]
  rfl

private theorem aux820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 820 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 820 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 827 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,0,5,3⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 827 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,1,0⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 831 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,0⟩ 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 831 (by decide)]
  rfl

private theorem aux832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 832 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,0⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 832 (by decide)]
  rfl

private theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,0,5,3⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

private theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,5,6⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

private theorem aux840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 840 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,6⟩ 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 840 (by decide)]
  rfl

private theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,6⟩ 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

private theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,1,3⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

private theorem aux843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 843 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,1,3⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 843 (by decide)]
  rfl

private theorem aux844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 844 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,1,3⟩ 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 844 (by decide)]
  rfl

private theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,5,6⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

private theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,5,4⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

private theorem aux854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 854 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,0⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 854 (by decide)]
  rfl

private theorem aux855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 855 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 855 (by decide)]
  rfl

private theorem aux856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 856 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 856 (by decide)]
  rfl

private theorem aux857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 857 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,5,4⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 857 (by decide)]
  rfl

private theorem aux860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 860 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,0⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 860 (by decide)]
  rfl

private theorem aux861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 861 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,0⟩ 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 861 (by decide)]
  rfl

private theorem aux862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 862 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,0⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 862 (by decide)]
  rfl

private theorem aux863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 863 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,5,3⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 863 (by decide)]
  rfl

private theorem aux866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 866 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,1,6⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 866 (by decide)]
  rfl

private theorem aux867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 867 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 867 (by decide)]
  rfl

private theorem aux868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 868 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 868 (by decide)]
  rfl

private theorem aux872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 872 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,3,1,6⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 872 (by decide)]
  rfl

private theorem aux873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 873 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 873 (by decide)]
  rfl

private theorem aux874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 874 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 874 (by decide)]
  rfl

private theorem aux875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 875 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,2,4⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 875 (by decide)]
  rfl

private theorem aux876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 876 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 876 (by decide)]
  rfl

private theorem aux877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 877 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 877 (by decide)]
  rfl

private theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,0⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

private theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,2,4⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

private theorem aux882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 882 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 882 (by decide)]
  rfl

private theorem aux883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 883 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 883 (by decide)]
  rfl

private theorem aux884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 884 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,0⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 884 (by decide)]
  rfl

private theorem aux887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 887 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,1,3⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 887 (by decide)]
  rfl

private theorem aux890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 890 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,5,0⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 890 (by decide)]
  rfl

private theorem aux891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 891 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,0⟩ 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 891 (by decide)]
  rfl

private theorem aux892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 892 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,5,0⟩ 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 892 (by decide)]
  rfl

private theorem aux893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 893 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,1,3⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 893 (by decide)]
  rfl

private theorem aux894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 894 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,1,3⟩ 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 894 (by decide)]
  rfl

private theorem aux895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 895 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,1,3⟩ 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 895 (by decide)]
  rfl

private theorem aux896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 896 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,5,0⟩ := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 896 (by decide)]
  rfl

private theorem aux897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 897 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,0⟩ 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 897 (by decide)]
  rfl

private theorem aux898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 898 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,0⟩ 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 898 (by decide)]
  rfl

private theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ endFull t A B {0,1,3} {2,4,6} 5 2 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

private theorem aux906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 906 ↔ ordFull t A {0,1,3} {2,4,6} 5 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 906 (by decide)]
  rfl

private theorem aux907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 907 ↔ ordFull t A {0,1,3} {2,4,6} 5 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 907 (by decide)]
  rfl

private theorem aux908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 908 ↔ endFull t B A {0,1,3} {2,4,6} 5 2 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 908 (by decide)]
  rfl

private theorem aux915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 915 ↔ ordFull t B {0,1,3} {2,4,6} 5 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 915 (by decide)]
  rfl

private theorem aux916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 916 ↔ ordFull t B {0,1,3} {2,4,6} 5 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 916 (by decide)]
  rfl

private theorem aux917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 917 ↔ ordFull t A {2,4,6} {0,1,3} 5 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 917 (by decide)]
  rfl

private theorem aux918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 918 ↔ endFull t A B {2,4,6} {0,1,3} 5 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 918 (by decide)]
  rfl

private theorem aux925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 925 ↔ ordFull t A {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 925 (by decide)]
  rfl

private theorem aux926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 926 ↔ ordFull t B {2,4,6} {0,1,3} 5 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 926 (by decide)]
  rfl

private theorem aux927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 927 ↔ endFull t B A {2,4,6} {0,1,3} 5 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 927 (by decide)]
  rfl

private theorem aux928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 928 ↔ endC1 t A {2,4,6} {0,1,3} 5 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 928 (by decide)]
  rfl

private theorem aux929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 929 ↔ endC2 t B A {2,4,6} {0,1,3} 5 1 2 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 929 (by decide)]
  rfl

private theorem aux930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 930 ↔ endC2 t B A {2,4,6} {0,1,3} 5 1 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 930 (by decide)]
  rfl

private theorem aux931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 931 ↔ endC2 t B A {2,4,6} {0,1,3} 5 1 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 931 (by decide)]
  rfl

private theorem aux932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 932 ↔ False := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 932 (by decide)]
  rfl

private theorem aux933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 933 ↔ endC3b t B A {2,4,6} {0,1,3} 5 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 933 (by decide)]
  rfl

private theorem aux934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 934 ↔ ordFull t B {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 934 (by decide)]
  rfl

private theorem aux935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 935 ↔ ordFull t A {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 935 (by decide)]
  rfl

private theorem aux936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 936 ↔ endFull t A B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 936 (by decide)]
  rfl

private theorem aux943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 943 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 943 (by decide)]
  rfl

private theorem aux944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 944 ↔ ordFull t B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 944 (by decide)]
  rfl

private theorem aux945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 945 ↔ endFull t B A {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 945 (by decide)]
  rfl

private theorem aux952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 952 ↔ ordFull t B {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 952 (by decide)]
  rfl

private theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ ordFull t A {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

private theorem aux954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 954 ↔ ordFull t B {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 954 (by decide)]
  rfl

private theorem aux955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 955 ↔ endFull t A B {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 955 (by decide)]
  rfl

private theorem aux962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 962 ↔ ordFull t A {0,2,4} {1,3,6} 5 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 962 (by decide)]
  rfl

private theorem aux963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 963 ↔ ordFull t A {0,2,4} {1,3,6} 5 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 963 (by decide)]
  rfl

private theorem aux964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 964 ↔ endFull t B A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 964 (by decide)]
  rfl

private theorem aux965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 965 ↔ endC1 t A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 965 (by decide)]
  rfl

private theorem aux966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 966 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 966 (by decide)]
  rfl

private theorem aux967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 967 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 2 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 967 (by decide)]
  rfl

private theorem aux968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 968 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 968 (by decide)]
  rfl

private theorem aux969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 969 ↔ False := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 969 (by decide)]
  rfl

private theorem aux970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 970 ↔ endC3b t B A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 970 (by decide)]
  rfl

private theorem aux971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 971 ↔ ordFull t B {0,2,4} {1,3,6} 5 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 971 (by decide)]
  rfl

private theorem aux972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 972 ↔ ordFull t B {0,2,4} {1,3,6} 5 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 972 (by decide)]
  rfl

private theorem aux973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 973 ↔ ordFull t A {1,3,6} {0,2,4} 5 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 973 (by decide)]
  rfl

private theorem aux974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 974 ↔ endFull t A B {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 974 (by decide)]
  rfl

private theorem aux981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 981 ↔ ordFull t A {1,3,6} {0,2,4} 5 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 981 (by decide)]
  rfl

private theorem aux982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 982 ↔ ordFull t B {1,3,6} {0,2,4} 5 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 982 (by decide)]
  rfl

private theorem aux983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 983 ↔ endFull t B A {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 983 (by decide)]
  rfl

private theorem aux990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 990 ↔ ordFull t B {1,3,6} {0,2,4} 5 4 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 990 (by decide)]
  rfl

private theorem aux991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 991 ↔ ordFull t A {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 991 (by decide)]
  rfl

private theorem aux992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 992 ↔ endFull t A B {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 992 (by decide)]
  rfl

private theorem aux999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 999 ↔ ordFull t A {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 999 (by decide)]
  rfl

private theorem aux1000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1000 ↔ ordFull t B {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1000 (by decide)]
  rfl

private theorem aux1001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1001 ↔ endFull t B A {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1001 (by decide)]
  rfl

private theorem aux1008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1008 ↔ ordFull t B {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1008 (by decide)]
  rfl

private theorem aux1009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1009 ↔ ordFull t A {3,5,6} {0,2,4} 1 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1009 (by decide)]
  rfl

private theorem aux1010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1010 ↔ ordFull t B {3,5,6} {0,2,4} 1 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1010 (by decide)]
  rfl

private theorem aux1011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1011 ↔ ordFull t A {0,3,5} {2,4,6} 1 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1011 (by decide)]
  rfl

private theorem aux1012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1012 ↔ ordFull t B {0,3,5} {2,4,6} 1 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1012 (by decide)]
  rfl

private theorem aux1013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1013 ↔ ordFull t A {2,4,6} {0,3,5} 1 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1013 (by decide)]
  rfl

private theorem aux1014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1014 ↔ ordFull t A {2,4,6} {0,3,5} 1 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1014 (by decide)]
  rfl

private theorem aux1015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1015 ↔ endFull t A B {2,4,6} {0,3,5} 1 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1015 (by decide)]
  rfl

private theorem aux1022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1022 ↔ ordFull t B {2,4,6} {0,3,5} 1 0 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1022 (by decide)]
  rfl

private theorem aux1023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1023 ↔ ordFull t B {2,4,6} {0,3,5} 1 3 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1023 (by decide)]
  rfl

private theorem aux1024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1024 ↔ endFull t B A {2,4,6} {0,3,5} 1 5 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1024 (by decide)]
  rfl

private theorem aux1031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1031 ↔ ordFull t A {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1031 (by decide)]
  rfl

private theorem aux1032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1032 ↔ ordFull t B {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach39588.val Selector.valuation
  rw [Membership.selector 1032 (by decide)]
  rfl

private theorem c35425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 1 → ¬ v t A B 803 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux803.mpr h3)

private theorem c35428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 0, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c35430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat false 16 [0, 0, 1, 2, 1, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c35432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat false 92 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c35433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c35434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c35441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 806 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux806.mpr h3)

private theorem c35442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 155 → ¬ v t A B 162 → ¬ v t A B 156 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 155 → ¬ v t A B 162 → ¬ v t A B 154 → ¬ v t A B 809 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux809.mpr h3)

private theorem c35459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat true 93 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 155 → ¬ v t A B 156 → ¬ v t A B 158 → ¬ v t A B 812 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux812.mpr h3)

private theorem c35473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 162 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 815 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,5,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux815.mpr h3)

private theorem c35489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨2,6,5,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c35495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c35503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 818 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux818.mpr h3)

private theorem c35505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat false 101 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux818.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat false 99 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux818.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c35513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨5,4,2,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux819.mp p).1)

private theorem c35515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,4,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux820.mp p).1)

private theorem c35517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 819 → ¬ v t A B 820 → ¬ v t A B 158 → False := by
  intro p n0 n1 nb
  rcases (aux818.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux820.mpr hp)
  · exact n0 (aux819.mpr hq)

private theorem c35518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 157 → ¬ v t A B 159 → ¬ v t A B 160 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 157 → ¬ v t A B 160 → ¬ v t A B 158 → ¬ v t A B 824 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux824.mpr h3)

private theorem c35536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 255 → False := by
  intro p deny
  exact deny ((litPat true 101 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux824.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 11 → ¬ v t A B 126 → ¬ v t A B 14 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,1,3,5⟩) h (by decide) (by decide)
    ((litPat false 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 125 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 11 → ¬ v t A B 126 → ¬ v t A B 1 → ¬ v t A B 827 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,0,5,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨1,0,5,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 125 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨1,0,5,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨1,0,5,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux827.mpr h3)

private theorem c35551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.paint ⟨1,0,5,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux827.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 11 → ¬ v t A B 14 → ¬ v t A B 62 → ¬ v t A B 830 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,3,1,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨5,3,1,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨5,3,1,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 61 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨5,3,1,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux830.mpr h3)

private theorem c35566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat false 125 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.paint ⟨5,3,1,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux830.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat false 127 [0, 1, 2, 3, 2, 3, 4] (TradeIndex.paint ⟨5,3,1,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux830.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c35573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 1, 2, 3] (TradeIndex.paint ⟨5,3,1,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux830.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c35575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 831 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat false 121 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.armFace ⟨5,3,1,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux831.mp p).1)

private theorem c35577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat false 64 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,3,1,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux832.mp p).1)

private theorem c35579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 831 → ¬ v t A B 832 → ¬ v t A B 215 → False := by
  intro p n0 n1 nb
  rcases (aux830.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 61 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨5,3,1,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux832.mpr hp)
  · exact n0 (aux831.mpr hq)

private theorem c35580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 164 → ¬ v t A B 279 → ¬ v t A B 167 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 125 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 164 → ¬ v t A B 279 → ¬ v t A B 154 → ¬ v t A B 833 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,0,5,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨1,0,5,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 125 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨1,0,5,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨1,0,5,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux833.mpr h3)

private theorem c35585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 170 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 0, 1, 2, 1, 3, 4] (TradeIndex.paint ⟨1,0,5,3⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c35611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 12 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat false 126 [0, 1, 2, 3, 2, 3, 3] (TradeIndex.face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((litPat false 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 165 → ¬ v t A B 280 → False := by
  intro p deny
  exact deny ((litPat true 126 [0, 1, 2, 3, 2, 3, 3] (TradeIndex.face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((litPat true 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 165 → ¬ v t A B 280 → ¬ v t A B 172 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide)
    ((litPat true 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 126 [0, 1, 2, 3, 2, 3, 3] (TradeIndex.face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,1,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 32 → ¬ v t A B 46 → ¬ v t A B 33 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide)
    ((litPat false 31 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 45 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 32 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 32 → ¬ v t A B 46 → ¬ v t A B 31 → ¬ v t A B 839 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,5,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 31 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 45 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 30 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux839.mpr h3)

private theorem c35617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,5,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat false 86 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c35622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat false 92 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c35623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨1,3,5,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c35624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,5,6⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c35626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 840 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨1,3,5,6⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux840.mp p).1)

private theorem c35628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.armFace ⟨1,3,5,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux841.mp p).1)

private theorem c35630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 840 → ¬ v t A B 841 → ¬ v t A B 184 → False := by
  intro p n0 n1 nb
  rcases (aux839.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 30 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux840.mpr hp)
  · exact n1 (aux841.mpr hq)

private theorem c35631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 32 → ¬ v t A B 33 → ¬ v t A B 42 → ¬ v t A B 842 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,1,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 31 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 32 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨5,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 41 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux842.mpr h3)

private theorem c35635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux842.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c35639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux842.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c35641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨5,6,1,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux843.mp p).1)

private theorem c35643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨5,6,1,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux844.mp p).1)

private theorem c35645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 843 → ¬ v t A B 844 → ¬ v t A B 195 → False := by
  intro p n0 n1 nb
  rcases (aux842.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 41 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux843.mpr hp)
  · exact n1 (aux844.mpr hq)

private theorem c35646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 185 → ¬ v t A B 199 → ¬ v t A B 186 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 31 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 45 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 32 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 185 → ¬ v t A B 199 → ¬ v t A B 184 → ¬ v t A B 845 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 31 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 45 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 30 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux845.mpr h3)

private theorem c35648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 186 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,5,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat true 93 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 240 → False := by
  intro p deny
  exact deny ((litPat true 86 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c35651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 193 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c35653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 246 → False := by
  intro p deny
  exact deny ((litPat true 92 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c35677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 34 → ¬ v t A B 99 → ¬ v t A B 37 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide)
    ((litPat false 33 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 98 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 36 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 34 → ¬ v t A B 99 → ¬ v t A B 31 → ¬ v t A B 851 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,5,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 33 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 98 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 30 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux851.mpr h3)

private theorem c35680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux851.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c35682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨2,0,5,4⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux851.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c35684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux851.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c35693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 34 → ¬ v t A B 37 → ¬ v t A B 81 → ¬ v t A B 854 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 33 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 36 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 80 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux854.mpr h3)

private theorem c35697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat false 101 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux854.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c35701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨5,4,2,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux854.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c35703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 855 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat false 94 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨5,4,2,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux855.mp p).1)

private theorem c35705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨5,4,2,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux856.mp p).1)

private theorem c35707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 855 → ¬ v t A B 856 → ¬ v t A B 234 → False := by
  intro p n0 n1 nb
  rcases (aux854.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 80 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux856.mpr hp)
  · exact n0 (aux855.mpr hq)

private theorem c35708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 187 → ¬ v t A B 252 → ¬ v t A B 190 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 33 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 98 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 36 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 187 → ¬ v t A B 252 → ¬ v t A B 184 → ¬ v t A B 857 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,5,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 33 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 98 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 30 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux857.mpr h3)

private theorem c35711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 210 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c35715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 206 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c35724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 187 → ¬ v t A B 190 → ¬ v t A B 234 → ¬ v t A B 860 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 33 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 36 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 80 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux860.mpr h3)

private theorem c35725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 252 → False := by
  intro p deny
  exact deny ((litPat true 98 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.paint ⟨5,4,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux860.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 255 → False := by
  intro p deny
  exact deny ((litPat true 101 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux860.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c35734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 861 → ¬ v t A B 248 → False := by
  intro p deny
  exact deny ((litPat true 94 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨5,4,2,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux861.mp p).1)

private theorem c35736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 237 → False := by
  intro p deny
  exact deny ((litPat true 83 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨5,4,2,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux862.mp p).1)

private theorem c35738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 861 → ¬ v t A B 862 → ¬ v t A B 81 → False := by
  intro p n0 n1 nb
  rcases (aux860.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 80 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux862.mpr hp)
  · exact n0 (aux861.mpr hq)

private theorem c35739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 35 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat false 100 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((litPat false 34 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 188 → ¬ v t A B 254 → False := by
  intro p deny
  exact deny ((litPat true 100 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((litPat true 34 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 41 → ¬ v t A B 43 → ¬ v t A B 44 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,3,5⟩) h (by decide) (by decide)
    ((litPat false 40 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 42 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 43 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 41 → ¬ v t A B 43 → ¬ v t A B 31 → ¬ v t A B 863 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,5,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 40 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 42 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,5,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 30 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux863.mpr h3)

private theorem c35745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat false 115 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c35751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat false 111 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c35759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 41 → ¬ v t A B 44 → ¬ v t A B 42 → ¬ v t A B 866 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,3,1,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 40 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 43 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 41 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux866.mpr h3)

private theorem c35760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.paint ⟨5,3,1,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat false 127 [0, 1, 2, 3, 2, 3, 4] (TradeIndex.paint ⟨5,3,1,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.paint ⟨5,3,1,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c35765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat false 124 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨5,3,1,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c35769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 867 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨5,3,1,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux867.mp p).1)

private theorem c35771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 868 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨5,3,1,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux868.mp p).1)

private theorem c35773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 867 → ¬ v t A B 868 → ¬ v t A B 195 → False := by
  intro p n0 n1 nb
  rcases (aux866.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 41 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux868.mpr hp)
  · exact n0 (aux867.mpr hq)

private theorem c35774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 194 → ¬ v t A B 196 → ¬ v t A B 197 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 40 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 42 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 43 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 194 → ¬ v t A B 197 → ¬ v t A B 195 → ¬ v t A B 872 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,3,1,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 40 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 43 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 41 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux872.mpr h3)

private theorem c35800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 873 → ¬ v t A B 199 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨5,3,1,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux873.mp p).1)

private theorem c35802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 198 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨5,3,1,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux874.mp p).1)

private theorem c35804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 873 → ¬ v t A B 874 → ¬ v t A B 42 → False := by
  intro p n0 n1 nb
  rcases (aux872.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 41 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux874.mpr hp)
  · exact n0 (aux873.mpr hq)

private theorem c35805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 61 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,6,2,4⟩) h (by decide) (by decide) ((litPat false 60 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 214 → ¬ v t A B 216 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide) ((litPat true 60 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 82 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat false 82 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((litPat false 81 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 235 → ¬ v t A B 236 → False := by
  intro p deny
  exact deny ((litPat true 82 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((litPat true 81 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 88 → ¬ v t A B 91 → ¬ v t A B 95 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,2,4⟩) h (by decide) (by decide)
    ((litPat false 87 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 90 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 94 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 88 → ¬ v t A B 91 → ¬ v t A B 81 → ¬ v t A B 875 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,2,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 87 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 90 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 80 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux875.mpr h3)

private theorem c35815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat false 94 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux875.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat false 98 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux876.mp p).1)

private theorem c35826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux877.mp p).1)

private theorem c35828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 876 → ¬ v t A B 877 → ¬ v t A B 234 → False := by
  intro p n0 n1 nb
  rcases (aux875.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 80 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux877.mpr hp)
  · exact n0 (aux876.mpr hq)

private theorem c35829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 88 → ¬ v t A B 95 → ¬ v t A B 31 → ¬ v t A B 878 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 87 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 94 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 30 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux878.mpr h3)

private theorem c35830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat false 90 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.paint ⟨2,4,5,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux878.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux878.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c35837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat false 89 [0, 1, 2, 1, 2, 0, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux878.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c35844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 241 → ¬ v t A B 244 → ¬ v t A B 248 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,2,4⟩) h.flip (by decide) (by decide)
    ((litPat true 87 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 90 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 94 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 241 → ¬ v t A B 244 → ¬ v t A B 234 → ¬ v t A B 881 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,2,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 87 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 90 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 80 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux881.mpr h3)

private theorem c35855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 252 → False := by
  intro p deny
  exact deny ((litPat true 98 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux882.mp p).1)

private theorem c35857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 237 → False := by
  intro p deny
  exact deny ((litPat true 83 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux883.mp p).1)

private theorem c35859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 882 → ¬ v t A B 883 → ¬ v t A B 81 → False := by
  intro p n0 n1 nb
  rcases (aux881.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 80 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux883.mpr hp)
  · exact n0 (aux882.mpr hq)

private theorem c35860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 241 → ¬ v t A B 248 → ¬ v t A B 184 → ¬ v t A B 884 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 87 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 94 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 30 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux884.mpr h3)

private theorem c35861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 244 → False := by
  intro p deny
  exact deny ((litPat true 90 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.paint ⟨2,4,5,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 284 → False := by
  intro p deny
  exact deny ((litPat true 130 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c35864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat true 93 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c35865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 241 → False := by
  intro p deny
  exact deny ((litPat true 87 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.paint ⟨2,4,5,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c35866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 276 → False := by
  intro p deny
  exact deny ((litPat true 122 [0, 1, 2, 3, 2, 0, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c35867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 274 → False := by
  intro p deny
  exact deny ((litPat true 120 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨2,4,5,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c35868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 243 → False := by
  intro p deny
  exact deny ((litPat true 89 [0, 1, 2, 1, 2, 0, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c35875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 89 → ¬ v t A B 92 → ¬ v t A B 122 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,1,3⟩) h (by decide) (by decide)
    ((litPat false 88 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨0,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 91 [0, 1, 2, 1, 2, 3, 2] (TradeIndex.face ⟨0,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 121 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.face (TradeIndex.rev ⟨0,5,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 89 → ¬ v t A B 92 → ¬ v t A B 62 → ¬ v t A B 887 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,1,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 88 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨5,0,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 91 [0, 1, 2, 1, 2, 3, 2] (TradeIndex.face ⟨5,0,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 61 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨5,0,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux887.mpr h3)

private theorem c35877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat false 121 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.paint ⟨5,0,1,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux887.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat false 136 [0, 1, 2, 3, 4, 0, 4] (TradeIndex.paint ⟨5,0,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux887.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c35879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat false 134 [0, 1, 2, 3, 4, 0, 2] (TradeIndex.paint ⟨5,0,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux887.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c35881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat false 88 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.paint ⟨5,0,1,3⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux887.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c35882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat false 96 [0, 1, 2, 1, 3, 0, 3] (TradeIndex.paint ⟨5,0,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux887.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c35883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat false 95 [0, 1, 2, 1, 3, 0, 2] (TradeIndex.paint ⟨5,0,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux887.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c35884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat false 89 [0, 1, 2, 1, 2, 0, 3] (TradeIndex.paint ⟨5,0,1,3⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux887.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c35891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 89 → ¬ v t A B 122 → ¬ v t A B 1 → ¬ v t A B 890 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,5,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 88 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,5,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 121 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.face ⟨1,3,5,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨1,3,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux890.mpr h3)

private theorem c35892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat false 91 [0, 1, 2, 1, 2, 3, 2] (TradeIndex.paint ⟨1,3,5,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux890.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat false 104 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨1,3,5,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux890.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c35895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux890.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c35896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat false 88 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.paint ⟨1,3,5,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux890.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c35897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat false 96 [0, 1, 2, 1, 3, 0, 3] (TradeIndex.paint ⟨1,3,5,0⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux890.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c35898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat false 95 [0, 1, 2, 1, 3, 0, 2] (TradeIndex.paint ⟨1,3,5,0⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux890.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c35899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat false 89 [0, 1, 2, 1, 2, 0, 3] (TradeIndex.paint ⟨1,3,5,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux890.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c35901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat false 64 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.armFace ⟨1,3,5,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux891.mp p).1)

private theorem c35903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.armFace ⟨1,3,5,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux892.mp p).1)

private theorem c35905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 891 → ¬ v t A B 892 → ¬ v t A B 154 → False := by
  intro p n0 n1 nb
  rcases (aux890.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨1,3,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux891.mpr hp)
  · exact n1 (aux892.mpr hq)

private theorem c35906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 242 → ¬ v t A B 245 → ¬ v t A B 275 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,1,3⟩) h.flip (by decide) (by decide)
    ((litPat true 88 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨0,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 91 [0, 1, 2, 1, 2, 3, 2] (TradeIndex.face ⟨0,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 121 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.face (TradeIndex.rev ⟨0,5,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 242 → ¬ v t A B 245 → ¬ v t A B 215 → ¬ v t A B 893 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,1,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 88 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨5,0,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 91 [0, 1, 2, 1, 2, 3, 2] (TradeIndex.face ⟨5,0,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 61 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨5,0,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux893.mpr h3)

private theorem c35917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 894 → ¬ v t A B 279 → False := by
  intro p deny
  exact deny ((litPat true 125 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.armFace ⟨5,0,1,3⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux894.mp p).1)

private theorem c35919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 218 → False := by
  intro p deny
  exact deny ((litPat true 64 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,0,1,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux895.mp p).1)

private theorem c35921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 893 → ¬ v t A B 894 → ¬ v t A B 895 → ¬ v t A B 62 → False := by
  intro p n0 n1 nb
  rcases (aux893.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 61 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨5,0,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux895.mpr hp)
  · exact n0 (aux894.mpr hq)

private theorem c35922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 242 → ¬ v t A B 275 → ¬ v t A B 154 → ¬ v t A B 896 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,5,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 88 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,5,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 121 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.face ⟨1,3,5,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨1,3,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux896.mpr h3)

private theorem c35924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 258 → False := by
  intro p deny
  exact deny ((litPat true 104 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨1,3,5,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux896.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c35926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat true 93 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux896.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c35927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 242 → False := by
  intro p deny
  exact deny ((litPat true 88 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.paint ⟨1,3,5,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux896.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c35932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 897 → ¬ v t A B 218 → False := by
  intro p deny
  exact deny ((litPat true 64 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.armFace ⟨1,3,5,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux897.mp p).1)

private theorem c35934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 167 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.armFace ⟨1,3,5,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux898.mp p).1)

private theorem c35936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 897 → ¬ v t A B 898 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux896.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨1,3,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux897.mpr hp)
  · exact n1 (aux898.mpr hq)

private theorem c35937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,3} {2,4,6} 5 2 4 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c35938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 154 → ¬ v t A B 160 → ¬ v t A B 156 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,3} {2,4,6} 5 2 4 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c35939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 1 → ¬ v t A B 92 → ¬ v t A B 14 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 91 13 {2,4,6} {0,1,3} 5 1 0 3
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 1, 3, 1] rfl (by decide +kernel))

private theorem c35940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 154 → ¬ v t A B 245 → ¬ v t A B 167 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 91 13 {2,4,6} {0,1,3} 5 1 0 3
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 1, 3, 1] rfl (by decide +kernel))

private theorem c35943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 31 → ¬ v t A B 44 → ¬ v t A B 33 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 30 43 32 {0,2,4} {1,3,6} 5 1 3 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c35944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 184 → ¬ v t A B 197 → ¬ v t A B 186 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 30 43 32 {0,2,4} {1,3,6} 5 1 3 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c35945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 31 → ¬ v t A B 91 → ¬ v t A B 37 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 30 90 36 {1,3,6} {0,2,4} 5 2 0 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c35946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 184 → ¬ v t A B 244 → ¬ v t A B 190 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 30 90 36 {1,3,6} {0,2,4} 5 2 0 4
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c35950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 215 → ¬ v t A B 279 → ¬ v t A B 275 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 61 125 121 {2,4,6} {0,3,5} 1 5 0 3
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 0, 2, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 2, 0, 2] rfl (by decide +kernel))

private theorem c35953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := (aux899.mp p).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c35984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 906 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux906.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c35992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux907.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c35997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 1 → ¬ v t A B 899 → ¬ v t A B 906 → ¬ v t A B 907 → ¬ v t A B 8 → False := by
  intro p na899 na906 na907 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na899 (aux899.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na906 (aux906.mpr hand)
    · exact na907 (aux907.mpr hand)

private theorem c36000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 908 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := (aux908.mp p).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 915 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := (aux915.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 915 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := ((aux915.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 91 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 915 → ¬ v t A B 218 → False := by
  intro p deny
  have mem := ((aux915.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 915 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux915.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {0,1} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 247 → False := by
  intro p deny
  have mem := ((aux916.mp p).2.1 0 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 93 (by decide) [0, 1, 2, 1, 2, 3, 4] rfl {1,3} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 218 → False := by
  intro p deny
  have mem := ((aux916.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux916.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {0,1} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 154 → ¬ v t A B 908 → ¬ v t A B 915 → ¬ v t A B 916 → ¬ v t A B 161 → False := by
  intro p na908 na915 na916 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na908 (aux908.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na915 (aux915.mpr hand)
    · exact na916 (aux916.mpr hand)

private theorem c36046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 154 → ¬ v t A B 908 → ¬ v t A B 915 → ¬ v t A B 916 → ¬ v t A B 156 → False := by
  intro p na908 na915 na916 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 1, 2, 3] rfl {0,1,3} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na908 (aux908.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na915 (aux915.mpr hand)
    · exact na916 (aux916.mpr hand)

private theorem c36048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 917 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux917.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 917 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux917.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 917 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux917.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 918 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := (aux918.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux925.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux925.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux925.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 1 → ¬ v t A B 917 → ¬ v t A B 918 → ¬ v t A B 925 → ¬ v t A B 65 → False := by
  intro p na917 na918 na925 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na918 (aux918.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j ≠ true → j = 0 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na917 (aux917.mpr hand)
    · exact na925 (aux925.mpr hand)

private theorem c36093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 1 → ¬ v t A B 917 → ¬ v t A B 918 → ¬ v t A B 925 → ¬ v t A B 14 → False := by
  intro p na917 na918 na925 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na918 (aux918.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j ≠ true → j = 0 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na917 (aux917.mpr hand)
    · exact na925 (aux925.mpr hand)

private theorem c36097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 247 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 6 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 93 (by decide) [0, 1, 2, 1, 2, 3, 4] rfl {2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 218 → False := by
  intro p deny
  have mem := (aux927.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := aux928.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({0,1,3} : Finset V).erase 1) = {0,3,5} by decide] at mem
  exact deny ((litBoth false 61 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 929 → ¬ v t A B 62 → ¬ v t A B 70 → False := by
  intro p
  have hw := (aux929.mp p).2.2
  rw [show insert (5 : V) (({0,1,3} : Finset V).erase 1) = Joint.decode 41 by decide,
      show ({2,4,6} : Finset V).erase 2 = Joint.decode 80 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 80 2)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 80 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [62, 70] (by decide +kernel) hw

private theorem c36108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 930 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := (aux930.mp p).2.1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 931 → ¬ v t A B 61 → ¬ v t A B 62 → ¬ v t A B 63 → False := by
  intro p
  have hw := (aux931.mp p).2.2
  rw [show insert (5 : V) (({0,1,3} : Finset V).erase 1) = Joint.decode 41 by decide,
      show ({2,4,6} : Finset V).erase 6 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 20 2)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [61, 62, 63] (by decide +kernel) hw

private theorem c36116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 160 → False := by
  intro p; exact (aux932.mp p).elim

private theorem c36123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 933 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux933.mp p).1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 928 → ¬ v t A B 929 → ¬ v t A B 930 → ¬ v t A B 931 → ¬ v t A B 932 → ¬ v t A B 933 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux927.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux928.mpr h1)
  · have hcases : ∀ d ∈ ({2,4,6} : Finset V), d = 2 ∨ d = 4 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux929.mpr h2)
    · exact n2b (aux930.mpr h2)
    · exact n2c (aux931.mpr h2)
  · exact n3b (aux933.mpr h3)

private theorem c36131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux934.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux934.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 154 → ¬ v t A B 926 → ¬ v t A B 927 → ¬ v t A B 934 → ¬ v t A B 245 → False := by
  intro p na926 na927 na934 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 91 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na927 (aux927.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j ≠ true → j = 0 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na926 (aux926.mpr hand)
    · exact na934 (aux934.mpr hand)

private theorem c36139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 154 → ¬ v t A B 926 → ¬ v t A B 927 → ¬ v t A B 934 → ¬ v t A B 218 → False := by
  intro p na926 na927 na934 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na927 (aux927.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j ≠ true → j = 0 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na926 (aux926.mpr hand)
    · exact na934 (aux934.mpr hand)

private theorem c36140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 154 → ¬ v t A B 926 → ¬ v t A B 927 → ¬ v t A B 934 → ¬ v t A B 167 → False := by
  intro p na926 na927 na934 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na927 (aux927.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 5 j ≠ true → j = 0 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na926 (aux926.mpr hand)
    · exact na934 (aux934.mpr hand)

private theorem c36144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 74 → False := by
  intro p deny
  have mem := ((aux935.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 73 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := (aux936.mp p).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 74 → False := by
  intro p deny
  have mem := ((aux943.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 73 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 5 → ¬ v t A B 935 → ¬ v t A B 936 → ¬ v t A B 943 → ¬ v t A B 8 → False := by
  intro p na935 na936 na943 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39588 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 39588 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na936 (aux936.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39588 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na935 (aux935.mpr hand)
    · exact na943 (aux943.mpr hand)

private theorem c36191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 227 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 73 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := (aux945.mp p).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 227 → False := by
  intro p deny
  have mem := ((aux952.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 73 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 158 → ¬ v t A B 944 → ¬ v t A B 945 → ¬ v t A B 952 → ¬ v t A B 161 → False := by
  intro p na944 na945 na952 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39588 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 39588 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na945 (aux945.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39588 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na944 (aux944.mpr hand)
    · exact na952 (aux952.mpr hand)

private theorem c36235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := (aux953.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 100 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 4 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 105 (by decide) [0, 1, 2, 1, 3, 4, 4] rfl {5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 105 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 5 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 104 (by decide) [0, 1, 2, 1, 3, 4, 3] rfl {4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 102 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 6 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 101 (by decide) [0, 1, 2, 1, 3, 3, 4] rfl {4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 5 → ¬ v t A B 953 → ¬ v t A B 101 → False := by
  intro p na953 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 100 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na953 (aux953.mpr hand)

private theorem c36244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 5 → ¬ v t A B 953 → ¬ v t A B 74 → False := by
  intro p na953 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 73 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na953 (aux953.mpr hand)

private theorem c36245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 5 → ¬ v t A B 953 → ¬ v t A B 24 → False := by
  intro p na953 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na953 (aux953.mpr hand)

private theorem c36246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 254 → False := by
  intro p deny
  have mem := (aux954.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 100 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 258 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 5 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 104 (by decide) [0, 1, 2, 1, 3, 4, 3] rfl {4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 255 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 6 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 101 (by decide) [0, 1, 2, 1, 3, 3, 4] rfl {4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 158 → ¬ v t A B 954 → ¬ v t A B 254 → False := by
  intro p na954 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 100 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na954 (aux954.mpr hand)

private theorem c36255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 158 → ¬ v t A B 954 → ¬ v t A B 227 → False := by
  intro p na954 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 73 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na954 (aux954.mpr hand)

private theorem c36256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 158 → ¬ v t A B 954 → ¬ v t A B 177 → False := by
  intro p na954 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 39588 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na954 (aux954.mpr hand)

private theorem c36257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := (aux955.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 962 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux962.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 90 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 962 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := ((aux962.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 962 → ¬ v t A B 37 → False := by
  intro p deny
  have mem := ((aux962.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 36 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux963.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux963.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 90 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := ((aux963.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 37 → False := by
  intro p deny
  have mem := ((aux963.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 36 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 31 → ¬ v t A B 955 → ¬ v t A B 962 → ¬ v t A B 963 → ¬ v t A B 45 → False := by
  intro p na955 na962 na963 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 30 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na955 (aux955.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na962 (aux962.mpr hand)
    · exact na963 (aux963.mpr hand)

private theorem c36304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := (aux964.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 965 → ¬ v t A B 42 → False := by
  intro p deny
  have mem := aux965.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth false 41 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 966 → ¬ v t A B 12 → ¬ v t A B 42 → ¬ v t A B 127 → False := by
  intro p
  have hw := (aux966.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [12, 42, 127] (by decide +kernel) hw

private theorem c36311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 967 → ¬ v t A B 42 → ¬ v t A B 114 → False := by
  intro p
  have hw := (aux967.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 2 = Joint.decode 17 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 17 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [42, 114] (by decide +kernel) hw

private theorem c36313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 968 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := (aux968.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 969 → ¬ v t A B 190 → False := by
  intro p; exact (aux969.mp p).elim

private theorem c36327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 970 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := ((aux970.mp p).1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 965 → ¬ v t A B 966 → ¬ v t A B 967 → ¬ v t A B 968 → ¬ v t A B 969 → ¬ v t A B 970 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux964.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux965.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux966.mpr h2)
    · exact n2b (aux967.mpr h2)
    · exact n2c (aux968.mpr h2)
  · exact n3b (aux970.mpr h3)

private theorem c36333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 971 → ¬ v t A B 244 → False := by
  intro p deny
  have mem := ((aux971.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 90 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 971 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := ((aux971.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 971 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := ((aux971.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 972 → ¬ v t A B 186 → False := by
  intro p deny
  have mem := (aux972.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 972 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := ((aux972.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 972 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := ((aux972.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 184 → ¬ v t A B 964 → ¬ v t A B 971 → ¬ v t A B 972 → ¬ v t A B 198 → False := by
  intro p na964 na971 na972 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 30 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na964 (aux964.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na971 (aux971.mpr hand)
    · exact na972 (aux972.mpr hand)

private theorem c36350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 184 → ¬ v t A B 964 → ¬ v t A B 971 → ¬ v t A B 972 → ¬ v t A B 186 → False := by
  intro p na964 na971 na972 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 30 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth true 32 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na964 (aux964.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na971 (aux971.mpr hand)
    · exact na972 (aux972.mpr hand)

private theorem c36352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := ((aux973.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux973.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 43 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux973.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := (aux974.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 981 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := ((aux981.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 981 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux981.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 43 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 981 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux981.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 31 → ¬ v t A B 973 → ¬ v t A B 974 → ¬ v t A B 981 → ¬ v t A B 84 → False := by
  intro p na973 na974 na981 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 30 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na974 (aux974.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na973 (aux973.mpr hand)
    · exact na981 (aux981.mpr hand)

private theorem c36398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 244 → False := by
  intro p deny
  have mem := (aux982.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 90 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {1,3,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := ((aux982.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 186 → False := by
  intro p deny
  have mem := ((aux982.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := (aux983.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 990 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := ((aux990.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 990 → ¬ v t A B 197 → False := by
  intro p deny
  have mem := ((aux990.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 43 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 990 → ¬ v t A B 186 → False := by
  intro p deny
  have mem := ((aux990.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 184 → ¬ v t A B 982 → ¬ v t A B 983 → ¬ v t A B 990 → ¬ v t A B 244 → False := by
  intro p na982 na983 na990 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 30 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 90 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {1,3,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na983 (aux983.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na982 (aux982.mpr hand)
    · exact na990 (aux990.mpr hand)

private theorem c36443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 184 → ¬ v t A B 982 → ¬ v t A B 983 → ¬ v t A B 990 → ¬ v t A B 237 → False := by
  intro p na982 na983 na990 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 30 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39588 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na983 (aux983.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na982 (aux982.mpr hand)
    · exact na990 (aux990.mpr hand)

private theorem c36450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 49 → False := by
  intro p deny
  have mem := ((aux991.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 48 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 992 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := (aux992.mp p).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 999 → ¬ v t A B 49 → False := by
  intro p deny
  have mem := ((aux999.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 48 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 42 → ¬ v t A B 991 → ¬ v t A B 992 → ¬ v t A B 999 → ¬ v t A B 45 → False := by
  intro p na991 na992 na999 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 41 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39588 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 39588 1 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na992 (aux992.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39588 1 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na991 (aux991.mpr hand)
    · exact na999 (aux999.mpr hand)

private theorem c36495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 267 → False := by
  intro p deny
  have mem := ((aux1000.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 113 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1001 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := (aux1001.mp p).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1008 → ¬ v t A B 267 → False := by
  intro p deny
  have mem := ((aux1008.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 113 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 195 → ¬ v t A B 1000 → ¬ v t A B 1001 → ¬ v t A B 1008 → ¬ v t A B 198 → False := by
  intro p na1000 na1001 na1008 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 41 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39588 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 39588 1 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1001 (aux1001.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39588 1 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1000 (aux1000.mpr hand)
    · exact na1008 (aux1008.mpr hand)

private theorem c36539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := (aux1009.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 126 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 3 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 131 (by decide) [0, 1, 2, 3, 2, 4, 4] rfl {5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 5 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 130 (by decide) [0, 1, 2, 3, 2, 4, 3] rfl {3,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 42 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 128 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 6 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 127 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 42 → ¬ v t A B 1009 → ¬ v t A B 127 → False := by
  intro p na1009 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 41 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 126 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1009 (aux1009.mpr hand)

private theorem c36548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 42 → ¬ v t A B 1009 → ¬ v t A B 114 → False := by
  intro p na1009 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 41 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 113 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1009 (aux1009.mpr hand)

private theorem c36549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 42 → ¬ v t A B 1009 → ¬ v t A B 49 → False := by
  intro p na1009 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 41 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 48 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1009 (aux1009.mpr hand)

private theorem c36550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 280 → False := by
  intro p deny
  have mem := (aux1010.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 126 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 199 → False := by
  intro p deny
  have mem := ((aux1010.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := ((aux1010.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 196 → False := by
  intro p deny
  have mem := ((aux1010.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 281 → False := by
  intro p deny
  have mem := ((aux1010.mp p).2.1 6 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 127 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 195 → ¬ v t A B 1010 → ¬ v t A B 280 → False := by
  intro p na1010 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 41 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 126 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1010 (aux1010.mpr hand)

private theorem c36559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 195 → ¬ v t A B 1010 → ¬ v t A B 267 → False := by
  intro p na1010 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 41 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 113 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1010 (aux1010.mpr hand)

private theorem c36560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 195 → ¬ v t A B 1010 → ¬ v t A B 202 → False := by
  intro p na1010 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 41 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 48 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39588 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1010 (aux1010.mpr hand)

private theorem c36561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1011 → ¬ v t A B 63 → False := by
  intro p deny
  have mem := (aux1011.mp p).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 62 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {0,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1011 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux1011.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 125 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1011 → ¬ v t A B 128 → False := by
  intro p deny
  have mem := ((aux1011.mp p).2.1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 127 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1011 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := ((aux1011.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 121 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {0,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1011 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux1011.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1011 → v t A B 61 → ¬ v t A B 130 → False := by
  intro p hd deny
  have htr : triple t A {0,3,5} (({2,4,6} : Finset V).erase 6) {1,6} := by
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
        show ({1,6} : Finset V) = {1,6} by decide]
    exact (litTriple false 60 (by decide) [0, 1, 2, 0, 2, 0, 1] rfl {0,3,5} {2,4} {1,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 129 (by decide) [0, 1, 2, 3, 2, 4, 2] rfl {2,4,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1011.mp p).2.2 htr))

private theorem c36569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 62 → ¬ v t A B 1011 → ¬ v t A B 70 → False := by
  intro p na1011 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 61 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth false 69 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {0,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1011 (aux1011.mpr hand)

private theorem c36570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 62 → ¬ v t A B 1011 → ¬ v t A B 69 → False := by
  intro p na1011 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 61 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth false 68 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1011 (aux1011.mpr hand)

private theorem c36571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 62 → ¬ v t A B 1011 → ¬ v t A B 63 → False := by
  intro p na1011 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 61 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth false 62 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {0,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1011 (aux1011.mpr hand)

private theorem c36572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 216 → False := by
  intro p deny
  have mem := (aux1012.mp p).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 62 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {0,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 279 → False := by
  intro p deny
  have mem := ((aux1012.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 125 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 281 → False := by
  intro p deny
  have mem := ((aux1012.mp p).2.1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 127 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := ((aux1012.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 121 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {0,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 277 → False := by
  intro p deny
  have mem := ((aux1012.mp p).2.1 3 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 123 (by decide) [0, 1, 2, 3, 2, 0, 4] rfl {0,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 218 → False := by
  intro p deny
  have mem := ((aux1012.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 220 → False := by
  intro p deny
  have mem := ((aux1012.mp p).2.1 5 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 0, 2, 3, 4] rfl {0,3} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → v t A B 214 → ¬ v t A B 283 → False := by
  intro p hd deny
  have htr : triple t B {0,3,5} (({2,4,6} : Finset V).erase 6) {1,6} := by
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
        show ({1,6} : Finset V) = {1,6} by decide]
    exact (litTriple true 60 (by decide) [0, 1, 2, 0, 2, 0, 1] rfl {0,3,5} {2,4} {1,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle true 129 (by decide) [0, 1, 2, 3, 2, 4, 2] rfl {2,4,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1012.mp p).2.2 htr))

private theorem c36580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 215 → ¬ v t A B 1012 → ¬ v t A B 223 → False := by
  intro p na1012 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 61 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth true 69 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {0,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1012 (aux1012.mpr hand)

private theorem c36581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 215 → ¬ v t A B 1012 → ¬ v t A B 222 → False := by
  intro p na1012 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 61 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth true 68 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1012 (aux1012.mpr hand)

private theorem c36582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 215 → ¬ v t A B 1012 → ¬ v t A B 216 → False := by
  intro p na1012 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 61 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth true 62 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {0,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39588 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39588 1 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1012 (aux1012.mpr hand)

private theorem c36586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1013 → ¬ v t A B 69 → False := by
  intro p deny
  have mem := ((aux1013.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 68 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1014 → ¬ v t A B 69 → False := by
  intro p deny
  have mem := ((aux1014.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 68 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1015 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := (aux1015.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 62 → ¬ v t A B 1013 → ¬ v t A B 1014 → ¬ v t A B 1015 → ¬ v t A B 65 → False := by
  intro p na1013 na1014 na1015 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 61 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth false 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39588 1 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39588 1 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1015 (aux1015.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39588 1 j ≠ true → j = 0 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1013 (aux1013.mpr hand)
    · exact na1014 (aux1014.mpr hand)

private theorem c36633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1022 → ¬ v t A B 222 → False := by
  intro p deny
  have mem := ((aux1022.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 68 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1023 → ¬ v t A B 222 → False := by
  intro p deny
  have mem := ((aux1023.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 68 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1024 → ¬ v t A B 218 → False := by
  intro p deny
  have mem := (aux1024.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 215 → ¬ v t A B 1022 → ¬ v t A B 1023 → ¬ v t A B 1024 → ¬ v t A B 218 → False := by
  intro p na1022 na1023 na1024 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 61 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth true 64 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39588 1 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39588 1 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1024 (aux1024.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39588 1 j ≠ true → j = 0 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1022 (aux1022.mpr hand)
    · exact na1023 (aux1023.mpr hand)

private theorem c36677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := (aux1031.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 82 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 99 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 98 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 102 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 0 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 101 (by decide) [0, 1, 2, 1, 3, 3, 4] rfl {4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 95 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 94 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 97 (by decide) [0, 1, 2, 1, 3, 0, 4] rfl {0,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 5 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 86 (by decide) [0, 1, 2, 1, 0, 3, 4] rfl {0,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 81 → ¬ v t A B 1031 → ¬ v t A B 110 → False := by
  intro p na1031 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 80 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth false 109 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1031 (aux1031.mpr hand)

private theorem c36686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 81 → ¬ v t A B 1031 → ¬ v t A B 108 → False := by
  intro p na1031 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 80 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth false 107 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1031 (aux1031.mpr hand)

private theorem c36687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 81 → ¬ v t A B 1031 → ¬ v t A B 83 → False := by
  intro p na1031 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 80 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth false 82 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1031 (aux1031.mpr hand)

private theorem c36688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 236 → False := by
  intro p deny
  have mem := (aux1032.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 82 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 252 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 98 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 255 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 0 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 101 (by decide) [0, 1, 2, 1, 3, 3, 4] rfl {4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 248 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 94 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 240 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 5 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 86 (by decide) [0, 1, 2, 1, 0, 3, 4] rfl {0,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 234 → ¬ v t A B 1032 → ¬ v t A B 263 → False := by
  intro p na1032 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 80 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth true 109 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1032 (aux1032.mpr hand)

private theorem c36697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 234 → ¬ v t A B 1032 → ¬ v t A B 261 → False := by
  intro p na1032 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 80 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth true 107 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1032 (aux1032.mpr hand)

private theorem c36698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39588) : v t A B 234 → ¬ v t A B 1032 → ¬ v t A B 236 → False := by
  intro p na1032 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 80 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth true 82 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39588 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39588 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1032 (aux1032.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39588 i j = true) : False := by
  have agree : Realizes G t 39588 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39588 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39588.unsat (v t A B) (show R39588.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 11 (by decide), no 12 (by decide)⟩⟩, ⟨⟨no 13 (by decide), no 15 (by decide)⟩, ⟨no 16 (by decide), no 18 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 23 (by decide), no 30 (by decide)⟩, ⟨no 31 (by decide), no 32 (by decide)⟩⟩, ⟨⟨no 33 (by decide), no 35 (by decide)⟩, ⟨no 36 (by decide), no 38 (by decide)⟩⟩⟩, ⟨⟨⟨no 39 (by decide), no 40 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩, ⟨⟨no 43 (by decide), no 44 (by decide)⟩, ⟨no 45 (by decide), no 48 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 52 (by decide), no 56 (by decide)⟩, ⟨no 58 (by decide), no 61 (by decide)⟩⟩, ⟨⟨no 62 (by decide), no 64 (by decide)⟩, ⟨no 65 (by decide), no 66 (by decide)⟩⟩⟩, ⟨⟨⟨no 67 (by decide), no 68 (by decide)⟩, ⟨no 69 (by decide), no 72 (by decide)⟩⟩, ⟨⟨no 73 (by decide), no 76 (by decide)⟩, ⟨no 77 (by decide), no 80 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 82 (by decide), no 83 (by decide)⟩, ⟨no 85 (by decide), no 86 (by decide)⟩⟩, ⟨⟨no 87 (by decide), no 88 (by decide)⟩, ⟨no 89 (by decide), no 90 (by decide)⟩⟩⟩, ⟨⟨⟨no 91 (by decide), no 92 (by decide)⟩, ⟨no 93 (by decide), no 94 (by decide)⟩⟩, ⟨⟨no 95 (by decide), no 96 (by decide)⟩, ⟨no 97 (by decide), no 98 (by decide)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨no 99 (by decide), no 100 (by decide)⟩, ⟨no 101 (by decide), no 104 (by decide)⟩⟩, ⟨⟨no 105 (by decide), no 107 (by decide)⟩, ⟨no 109 (by decide), no 111 (by decide)⟩⟩⟩, ⟨⟨⟨no 113 (by decide), no 115 (by decide)⟩, ⟨no 117 (by decide), no 120 (by decide)⟩⟩, ⟨⟨no 121 (by decide), no 122 (by decide)⟩, ⟨no 123 (by decide), no 124 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 125 (by decide), no 126 (by decide)⟩, ⟨no 127 (by decide), no 129 (by decide)⟩⟩, ⟨⟨no 130 (by decide), no 131 (by decide)⟩, ⟨no 134 (by decide), no 136 (by decide)⟩⟩⟩, ⟨⟨⟨row705 h.agree (rest t A B), row706 h.agree (rest t A B)⟩, ⟨row707 h.agree (rest t A B), row708 h.agree (rest t A B)⟩⟩, ⟨⟨row709 h.agree (rest t A B), row710 h.agree (rest t A B)⟩, ⟨row713 h.agree (rest t A B), row714 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row726 h.agree (rest t A B), row732 h.agree (rest t A B)⟩, ⟨row739 h.agree (rest t A B), row747 h.agree (rest t A B)⟩⟩, ⟨⟨row821 h.agree (rest t A B), row823 h.agree (rest t A B)⟩, ⟨row824 h.agree (rest t A B), row825 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row826 h.agree (rest t A B), row827 h.agree (rest t A B)⟩, ⟨row828 h.agree (rest t A B), row829 h.agree (rest t A B)⟩⟩, ⟨⟨row830 h.agree (rest t A B), row831 h.agree (rest t A B)⟩, ⟨row832 h.agree (rest t A B), row849 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row850 h.agree (rest t A B), row855 h.agree (rest t A B)⟩, ⟨row943 h.agree (rest t A B), row944 h.agree (rest t A B)⟩⟩, ⟨⟨row945 h.agree (rest t A B), row946 h.agree (rest t A B)⟩, ⟨row947 h.agree (rest t A B), row948 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row949 h.agree (rest t A B), row950 h.agree (rest t A B)⟩, ⟨row951 h.agree (rest t A B), row953 h.agree (rest t A B)⟩⟩, ⟨⟨row954 h.agree (rest t A B), row955 h.agree (rest t A B)⟩, ⟨row956 h.agree (rest t A B), row958 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row959 h.agree (rest t A B), row960 h.agree (rest t A B)⟩, ⟨row961 h.agree (rest t A B), row962 h.agree (rest t A B)⟩⟩, ⟨⟨row984 h.agree (rest t A B), row1009 h.agree (rest t A B)⟩, ⟨row1015 h.agree (rest t A B), row1016 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1131 h.agree (rest t A B), row1132 h.agree (rest t A B)⟩, ⟨row1133 h.agree (rest t A B), row1134 h.agree (rest t A B)⟩⟩, ⟨⟨row1135 h.agree (rest t A B), row1136 h.agree (rest t A B)⟩, ⟨row1139 h.agree (rest t A B), row1140 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1145 h.agree (rest t A B), row1146 h.agree (rest t A B)⟩, ⟨row1149 h.agree (rest t A B), row1150 h.agree (rest t A B)⟩⟩, ⟨⟨row1167 h.agree (rest t A B), row1168 h.agree (rest t A B)⟩, ⟨row1269 h.agree (rest t A B), row1270 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1271 h.agree (rest t A B), row1272 h.agree (rest t A B)⟩, ⟨row1273 h.agree (rest t A B), row1274 h.agree (rest t A B)⟩⟩, ⟨⟨row1277 h.agree (rest t A B), row1278 h.agree (rest t A B)⟩, ⟨row1279 h.agree (rest t A B), row1281 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1289 h.agree (rest t A B), row1290 h.agree (rest t A B)⟩, ⟨row1307 h.agree (rest t A B), row1421 h.agree (rest t A B)⟩⟩, ⟨⟨row1422 h.agree (rest t A B), row1423 h.agree (rest t A B)⟩, ⟨row1424 h.agree (rest t A B), row1425 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1427 h.agree (rest t A B), row1428 h.agree (rest t A B)⟩, ⟨row1429 h.agree (rest t A B), row1430 h.agree (rest t A B)⟩⟩, ⟨⟨row1431 h.agree (rest t A B), row1432 h.agree (rest t A B)⟩, ⟨row1433 h.agree (rest t A B), row1434 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1436 h.agree (rest t A B), row1437 h.agree (rest t A B)⟩, ⟨row1438 h.agree (rest t A B), row1458 h.agree (rest t A B)⟩⟩, ⟨⟨row1463 h.agree (rest t A B), row1495 h.agree (rest t A B)⟩, ⟨row1615 h.agree (rest t A B), row1616 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1619 h.agree (rest t A B), row1620 h.agree (rest t A B)⟩, ⟨row1621 h.agree (rest t A B), row1622 h.agree (rest t A B)⟩⟩, ⟨⟨row1623 h.agree (rest t A B), row1624 h.agree (rest t A B)⟩, ⟨row1633 h.agree (rest t A B), row1634 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1643 h.agree (rest t A B), row1668 h.agree (rest t A B)⟩, ⟨row1759 h.agree (rest t A B), row1760 h.agree (rest t A B)⟩⟩, ⟨⟨row1761 h.agree (rest t A B), row1762 h.agree (rest t A B)⟩, ⟨row1763 h.agree (rest t A B), row1764 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1766 h.agree (rest t A B), row1771 h.agree (rest t A B)⟩, ⟨row1777 h.agree (rest t A B), row1778 h.agree (rest t A B)⟩⟩, ⟨⟨row1783 h.agree (rest t A B), row1784 h.agree (rest t A B)⟩, ⟨row1787 h.agree (rest t A B), row1881 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row1882 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1883 h.agree (rest t A B)⟩, ⟨row1884 h.agree (rest t A B), row1885 h.agree (rest t A B)⟩⟩, ⟨⟨row1886 h.agree (rest t A B), row1887 h.agree (rest t A B)⟩, ⟨row1888 h.agree (rest t A B), row1898 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1904 h.agree (rest t A B), row1997 h.agree (rest t A B)⟩, ⟨row1998 h.agree (rest t A B), row1999 h.agree (rest t A B)⟩⟩, ⟨⟨row2000 h.agree (rest t A B), row2001 h.agree (rest t A B)⟩, ⟨row2002 h.agree (rest t A B), row2003 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2004 h.agree (rest t A B), row2005 h.agree (rest t A B)⟩, ⟨row2006 h.agree (rest t A B), row2007 h.agree (rest t A B)⟩⟩, ⟨⟨row2008 h.agree (rest t A B), row2009 h.agree (rest t A B)⟩, ⟨row2010 h.agree (rest t A B), row2011 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2013 h.agree (rest t A B), row2014 h.agree (rest t A B)⟩, ⟨row2037 h.agree (rest t A B), row2044 h.agree (rest t A B)⟩⟩, ⟨⟨row2063 h.agree (rest t A B), row2064 h.agree (rest t A B)⟩, ⟨row2187 h.agree (rest t A B), row2188 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2191 h.agree (rest t A B), row2192 h.agree (rest t A B)⟩, ⟨row2193 h.agree (rest t A B), row2194 h.agree (rest t A B)⟩⟩, ⟨⟨row2195 h.agree (rest t A B), row2196 h.agree (rest t A B)⟩, ⟨row2197 h.agree (rest t A B), row2198 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2243 h.agree (rest t A B), row2309 h.agree (rest t A B)⟩, ⟨row2310 h.agree (rest t A B), row2311 h.agree (rest t A B)⟩⟩, ⟨⟨row2312 h.agree (rest t A B), row2313 h.agree (rest t A B)⟩, ⟨row2314 h.agree (rest t A B), row2317 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row2318 h.agree (rest t A B), row2322 h.agree (rest t A B)⟩, ⟨row2325 h.agree (rest t A B), row2331 h.agree (rest t A B)⟩⟩, ⟨⟨row2332 h.agree (rest t A B), row2343 h.agree (rest t A B)⟩, ⟨row2344 h.agree (rest t A B), row2447 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2448 h.agree (rest t A B), row2449 h.agree (rest t A B)⟩, ⟨row2450 h.agree (rest t A B), row2451 h.agree (rest t A B)⟩⟩, ⟨⟨row2452 h.agree (rest t A B), row2460 h.agree (rest t A B)⟩, ⟨row2463 h.agree (rest t A B), row2464 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2467 h.agree (rest t A B), row2468 h.agree (rest t A B)⟩, ⟨row2485 h.agree (rest t A B), row2599 h.agree (rest t A B)⟩⟩, ⟨⟨row2600 h.agree (rest t A B), row2605 h.agree (rest t A B)⟩, ⟨row2606 h.agree (rest t A B), row2607 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2608 h.agree (rest t A B), row2609 h.agree (rest t A B)⟩, ⟨row2610 h.agree (rest t A B), row2619 h.agree (rest t A B)⟩⟩, ⟨⟨row2620 h.agree (rest t A B), row2630 h.agree (rest t A B)⟩, ⟨row2746 h.agree (rest t A B), row2747 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2748 h.agree (rest t A B), row2751 h.agree (rest t A B)⟩, ⟨row2752 h.agree (rest t A B), row2753 h.agree (rest t A B)⟩⟩, ⟨⟨row2754 h.agree (rest t A B), row2757 h.agree (rest t A B)⟩, ⟨row2758 h.agree (rest t A B), row2759 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2760 h.agree (rest t A B), row2761 h.agree (rest t A B)⟩, ⟨row2762 h.agree (rest t A B), row2766 h.agree (rest t A B)⟩⟩, ⟨⟨row2781 h.agree (rest t A B), row2812 h.agree (rest t A B)⟩, ⟨row2813 h.agree (rest t A B), row2818 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2937 h.agree (rest t A B), row2938 h.agree (rest t A B)⟩, ⟨row2939 h.agree (rest t A B), row2940 h.agree (rest t A B)⟩⟩, ⟨⟨row2941 h.agree (rest t A B), row2942 h.agree (rest t A B)⟩, ⟨row2943 h.agree (rest t A B), row2945 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2946 h.agree (rest t A B), row2951 h.agree (rest t A B)⟩, ⟨row2965 h.agree (rest t A B), row2966 h.agree (rest t A B)⟩⟩, ⟨⟨row3021 h.agree (rest t A B), row3059 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3060 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3061 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3069 h.agree (rest t A B), row3070 h.agree (rest t A B)⟩, ⟨row3167 h.agree (rest t A B), row3169 h.agree (rest t A B)⟩⟩, ⟨⟨row3170 h.agree (rest t A B), row3277 h.agree (rest t A B)⟩, ⟨row3278 h.agree (rest t A B), row3279 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3280 h.agree (rest t A B), row3285 h.agree (rest t A B)⟩, ⟨row3293 h.agree (rest t A B), row3403 h.agree (rest t A B)⟩⟩, ⟨⟨row3405 h.agree (rest t A B), row3407 h.agree (rest t A B)⟩, ⟨row3408 h.agree (rest t A B), row3410 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3411 h.agree (rest t A B), row3413 h.agree (rest t A B)⟩, ⟨row3441 h.agree (rest t A B), row3585 h.agree (rest t A B)⟩⟩, ⟨⟨row3587 h.agree (rest t A B), row3589 h.agree (rest t A B)⟩, ⟨row3593 h.agree (rest t A B), row3594 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3597 h.agree (rest t A B), row3600 h.agree (rest t A B)⟩, ⟨row3601 h.agree (rest t A B), row3653 h.agree (rest t A B)⟩⟩, ⟨⟨row3775 h.agree (rest t A B), row3776 h.agree (rest t A B)⟩, ⟨row3777 h.agree (rest t A B), row3780 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3795 h.agree (rest t A B), row3835 h.agree (rest t A B)⟩, ⟨row3913 h.agree (rest t A B), row3915 h.agree (rest t A B)⟩⟩, ⟨⟨row3916 h.agree (rest t A B), row3927 h.agree (rest t A B)⟩, ⟨row4069 h.agree (rest t A B), row4070 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4079 h.agree (rest t A B), row4081 h.agree (rest t A B)⟩, ⟨row4201 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4202 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4205 h.agree (rest t A B), row4206 h.agree (rest t A B)⟩, ⟨row4207 h.agree (rest t A B), row4208 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4309 h.agree (rest t A B), row4310 h.agree (rest t A B)⟩, ⟨row4311 h.agree (rest t A B), row4312 h.agree (rest t A B)⟩⟩, ⟨⟨row4318 h.agree (rest t A B), row4419 h.agree (rest t A B)⟩, ⟨row4420 h.agree (rest t A B), row4421 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4422 h.agree (rest t A B), row4424 h.agree (rest t A B)⟩, ⟨row4426 h.agree (rest t A B), row4427 h.agree (rest t A B)⟩⟩, ⟨⟨row4428 h.agree (rest t A B), row4429 h.agree (rest t A B)⟩, ⟨row4430 h.agree (rest t A B), row4432 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row4443 h.agree (rest t A B), row4459 h.agree (rest t A B)⟩, ⟨row4609 h.agree (rest t A B), row4610 h.agree (rest t A B)⟩⟩, ⟨⟨row4612 h.agree (rest t A B), row4620 h.agree (rest t A B)⟩, ⟨row4623 h.agree (rest t A B), row4745 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4746 h.agree (rest t A B), row4749 h.agree (rest t A B)⟩, ⟨row4750 h.agree (rest t A B), row4756 h.agree (rest t A B)⟩⟩, ⟨⟨row4762 h.agree (rest t A B), row4781 h.agree (rest t A B)⟩, ⟨row4873 h.agree (rest t A B), row4874 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4879 h.agree (rest t A B), row4880 h.agree (rest t A B)⟩, ⟨row4884 h.agree (rest t A B), row4886 h.agree (rest t A B)⟩⟩, ⟨⟨row4887 h.agree (rest t A B), row4888 h.agree (rest t A B)⟩, ⟨row4941 h.agree (rest t A B), row4946 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5054 h.agree (rest t A B), row5055 h.agree (rest t A B)⟩, ⟨row5056 h.agree (rest t A B), row5057 h.agree (rest t A B)⟩⟩, ⟨⟨row5058 h.agree (rest t A B), row5070 h.agree (rest t A B)⟩, ⟨row5212 h.agree (rest t A B), row5213 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5214 h.agree (rest t A B), row5221 h.agree (rest t A B)⟩, ⟨row5222 h.agree (rest t A B), row5343 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row5344 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5345 h.agree (rest t A B)⟩, ⟨row5355 h.agree (rest t A B), row5457 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5481 h.agree (rest t A B), row5597 h.agree (rest t A B)⟩, ⟨row5599 h.agree (rest t A B), row5603 h.agree (rest t A B)⟩⟩, ⟨⟨row5761 h.agree (rest t A B), row5763 h.agree (rest t A B)⟩, ⟨row5791 h.agree (rest t A B), row5885 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5889 h.agree (rest t A B), row5891 h.agree (rest t A B)⟩, ⟨row6057 h.agree (rest t A B), row6061 h.agree (rest t A B)⟩⟩, ⟨⟨row6083 h.agree (rest t A B), row6283 h.agree (rest t A B)⟩, ⟨row6285 h.agree (rest t A B), row6291 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6293 h.agree (rest t A B), row6443 h.agree (rest t A B)⟩, ⟨row6447 h.agree (rest t A B), row6591 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6593 h.agree (rest t A B), row6594 h.agree (rest t A B)⟩, ⟨row6595 h.agree (rest t A B), row6596 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6597 h.agree (rest t A B), row6598 h.agree (rest t A B)⟩, ⟨row6599 h.agree (rest t A B), row6600 h.agree (rest t A B)⟩⟩, ⟨⟨row6601 h.agree (rest t A B), row6602 h.agree (rest t A B)⟩, ⟨row6604 h.agree (rest t A B), row6612 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6639 h.agree (rest t A B), row6640 h.agree (rest t A B)⟩, ⟨row6719 h.agree (rest t A B), row6720 h.agree (rest t A B)⟩⟩, ⟨⟨row6721 h.agree (rest t A B), row6722 h.agree (rest t A B)⟩, ⟨row6723 h.agree (rest t A B), row6724 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6726 h.agree (rest t A B), row6727 h.agree (rest t A B)⟩, ⟨row6728 h.agree (rest t A B), row6733 h.agree (rest t A B)⟩⟩, ⟨⟨row6755 h.agree (rest t A B), row6756 h.agree (rest t A B)⟩, ⟨row6855 h.agree (rest t A B), row6856 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6857 h.agree (rest t A B), row6858 h.agree (rest t A B)⟩, ⟨row6859 h.agree (rest t A B), row6860 h.agree (rest t A B)⟩⟩, ⟨⟨row6867 h.agree (rest t A B), row6873 h.agree (rest t A B)⟩, ⟨row6969 h.agree (rest t A B), row6970 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6971 h.agree (rest t A B), row6972 h.agree (rest t A B)⟩, ⟨row6973 h.agree (rest t A B), row6974 h.agree (rest t A B)⟩⟩, ⟨⟨row6975 h.agree (rest t A B), row6978 h.agree (rest t A B)⟩, ⟨row6985 h.agree (rest t A B), row6986 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6990 h.agree (rest t A B), row6993 h.agree (rest t A B)⟩, ⟨row7011 h.agree (rest t A B), row7012 h.agree (rest t A B)⟩⟩, ⟨⟨row7013 h.agree (rest t A B), row7014 h.agree (rest t A B)⟩, ⟨row7068 h.agree (rest t A B), row7121 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7122 h.agree (rest t A B), row7123 h.agree (rest t A B)⟩, ⟨row7124 h.agree (rest t A B), row7127 h.agree (rest t A B)⟩⟩, ⟨⟨row7128 h.agree (rest t A B), row7129 h.agree (rest t A B)⟩, ⟨row7130 h.agree (rest t A B), row7145 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7146 h.agree (rest t A B), row7147 h.agree (rest t A B)⟩, ⟨row7165 h.agree (rest t A B), row7166 h.agree (rest t A B)⟩⟩, ⟨⟨row7176 h.agree (rest t A B), row7177 h.agree (rest t A B)⟩, ⟨row7293 h.agree (rest t A B), row7294 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row7296 h.agree (rest t A B), row7297 h.agree (rest t A B)⟩, ⟨row7298 h.agree (rest t A B), row7303 h.agree (rest t A B)⟩⟩, ⟨⟨row7304 h.agree (rest t A B), row7305 h.agree (rest t A B)⟩, ⟨row7339 h.agree (rest t A B), row7413 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7414 h.agree (rest t A B), row7415 h.agree (rest t A B)⟩, ⟨row7416 h.agree (rest t A B), row7418 h.agree (rest t A B)⟩⟩, ⟨⟨row7423 h.agree (rest t A B), row7439 h.agree (rest t A B)⟩, ⟨row7440 h.agree (rest t A B), row7571 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7572 h.agree (rest t A B), row7573 h.agree (rest t A B)⟩, ⟨row7574 h.agree (rest t A B), row7575 h.agree (rest t A B)⟩⟩, ⟨⟨row7576 h.agree (rest t A B), row7577 h.agree (rest t A B)⟩, ⟨row7578 h.agree (rest t A B), row7580 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7583 h.agree (rest t A B), row7585 h.agree (rest t A B)⟩, ⟨row7597 h.agree (rest t A B), row7598 h.agree (rest t A B)⟩⟩, ⟨⟨row7618 h.agree (rest t A B), row7628 h.agree (rest t A B)⟩, ⟨row7717 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7718 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7720 h.agree (rest t A B), row7721 h.agree (rest t A B)⟩, ⟨row7722 h.agree (rest t A B), row7723 h.agree (rest t A B)⟩⟩, ⟨⟨row7724 h.agree (rest t A B), row7725 h.agree (rest t A B)⟩, ⟨row7726 h.agree (rest t A B), row7728 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7734 h.agree (rest t A B), row7825 h.agree (rest t A B)⟩, ⟨row7826 h.agree (rest t A B), row7827 h.agree (rest t A B)⟩⟩, ⟨⟨row7828 h.agree (rest t A B), row7831 h.agree (rest t A B)⟩, ⟨row7832 h.agree (rest t A B), row7833 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7834 h.agree (rest t A B), row7839 h.agree (rest t A B)⟩, ⟨row7840 h.agree (rest t A B), row7844 h.agree (rest t A B)⟩⟩, ⟨⟨row7855 h.agree (rest t A B), row7856 h.agree (rest t A B)⟩, ⟨row7881 h.agree (rest t A B), row7882 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7983 h.agree (rest t A B), row7984 h.agree (rest t A B)⟩, ⟨row7985 h.agree (rest t A B), row7986 h.agree (rest t A B)⟩⟩, ⟨⟨row7987 h.agree (rest t A B), row7989 h.agree (rest t A B)⟩, ⟨row7990 h.agree (rest t A B), row7992 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7998 h.agree (rest t A B), row8021 h.agree (rest t A B)⟩, ⟨row8023 h.agree (rest t A B), row8024 h.agree (rest t A B)⟩⟩, ⟨⟨row8121 h.agree (rest t A B), row8122 h.agree (rest t A B)⟩, ⟨row8123 h.agree (rest t A B), row8124 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8125 h.agree (rest t A B), row8126 h.agree (rest t A B)⟩, ⟨row8130 h.agree (rest t A B), row8143 h.agree (rest t A B)⟩⟩, ⟨⟨row8144 h.agree (rest t A B), row8253 h.agree (rest t A B)⟩, ⟨row8254 h.agree (rest t A B), row8256 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8257 h.agree (rest t A B), row8258 h.agree (rest t A B)⟩, ⟨row8380 h.agree (rest t A B), row8381 h.agree (rest t A B)⟩⟩, ⟨⟨row8382 h.agree (rest t A B), row8384 h.agree (rest t A B)⟩, ⟨row8386 h.agree (rest t A B), row8387 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8388 h.agree (rest t A B), row8403 h.agree (rest t A B)⟩, ⟨row8533 h.agree (rest t A B), row8534 h.agree (rest t A B)⟩⟩, ⟨⟨row8535 h.agree (rest t A B), row8536 h.agree (rest t A B)⟩, ⟨row8538 h.agree (rest t A B), row8539 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8540 h.agree (rest t A B), row8541 h.agree (rest t A B)⟩, ⟨row8542 h.agree (rest t A B), row8545 h.agree (rest t A B)⟩⟩, ⟨⟨row8546 h.agree (rest t A B), row8547 h.agree (rest t A B)⟩, ⟨row8563 h.agree (rest t A B), row8564 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8723 h.agree (rest t A B), row8724 h.agree (rest t A B)⟩, ⟨row8725 h.agree (rest t A B), row8726 h.agree (rest t A B)⟩⟩, ⟨⟨row8728 h.agree (rest t A B), row8733 h.agree (rest t A B)⟩, ⟨row8734 h.agree (rest t A B), row8751 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8859 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8860 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8862 h.agree (rest t A B), row8865 h.agree (rest t A B)⟩⟩, ⟨⟨row8866 h.agree (rest t A B), row8868 h.agree (rest t A B)⟩, ⟨row8869 h.agree (rest t A B), row8870 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8887 h.agree (rest t A B), row8888 h.agree (rest t A B)⟩, ⟨row8967 h.agree (rest t A B), row8968 h.agree (rest t A B)⟩⟩, ⟨⟨row8969 h.agree (rest t A B), row8971 h.agree (rest t A B)⟩, ⟨row8972 h.agree (rest t A B), row8973 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row8974 h.agree (rest t A B), row8975 h.agree (rest t A B)⟩, ⟨row8979 h.agree (rest t A B), row8980 h.agree (rest t A B)⟩⟩, ⟨⟨row8984 h.agree (rest t A B), row8988 h.agree (rest t A B)⟩, ⟨row8992 h.agree (rest t A B), row9125 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9126 h.agree (rest t A B), row9127 h.agree (rest t A B)⟩, ⟨row9128 h.agree (rest t A B), row9129 h.agree (rest t A B)⟩⟩, ⟨⟨row9131 h.agree (rest t A B), row9132 h.agree (rest t A B)⟩, ⟨row9134 h.agree (rest t A B), row9136 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9139 h.agree (rest t A B), row9163 h.agree (rest t A B)⟩, ⟨row9164 h.agree (rest t A B), row9165 h.agree (rest t A B)⟩⟩, ⟨⟨row9166 h.agree (rest t A B), row9263 h.agree (rest t A B)⟩, ⟨row9264 h.agree (rest t A B), row9265 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9266 h.agree (rest t A B), row9268 h.agree (rest t A B)⟩, ⟨row9283 h.agree (rest t A B), row9284 h.agree (rest t A B)⟩⟩, ⟨⟨row9289 h.agree (rest t A B), row9290 h.agree (rest t A B)⟩, ⟨row9395 h.agree (rest t A B), row9396 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9397 h.agree (rest t A B), row9398 h.agree (rest t A B)⟩, ⟨row9399 h.agree (rest t A B), row9403 h.agree (rest t A B)⟩⟩, ⟨⟨row9404 h.agree (rest t A B), row9408 h.agree (rest t A B)⟩, ⟨row9521 h.agree (rest t A B), row9522 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9523 h.agree (rest t A B), row9524 h.agree (rest t A B)⟩, ⟨row9526 h.agree (rest t A B), row9527 h.agree (rest t A B)⟩⟩, ⟨⟨row9528 h.agree (rest t A B), row9533 h.agree (rest t A B)⟩, ⟨row9535 h.agree (rest t A B), row9541 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9543 h.agree (rest t A B), row9544 h.agree (rest t A B)⟩, ⟨row9675 h.agree (rest t A B), row9676 h.agree (rest t A B)⟩⟩, ⟨⟨row9677 h.agree (rest t A B), row9678 h.agree (rest t A B)⟩, ⟨row9679 h.agree (rest t A B), row9681 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9684 h.agree (rest t A B), row9686 h.agree (rest t A B)⟩, ⟨row9701 h.agree (rest t A B), row9702 h.agree (rest t A B)⟩⟩, ⟨⟨row9705 h.agree (rest t A B), row9706 h.agree (rest t A B)⟩, ⟨row9734 h.agree (rest t A B), row9863 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9864 h.agree (rest t A B), row9867 h.agree (rest t A B)⟩, ⟨row9868 h.agree (rest t A B), row9869 h.agree (rest t A B)⟩⟩, ⟨⟨row9870 h.agree (rest t A B), row9875 h.agree (rest t A B)⟩, ⟨row9876 h.agree (rest t A B), row10001 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row10002 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10005 h.agree (rest t A B)⟩, ⟨row10006 h.agree (rest t A B), row10007 h.agree (rest t A B)⟩⟩, ⟨⟨row10008 h.agree (rest t A B), row10009 h.agree (rest t A B)⟩, ⟨row10010 h.agree (rest t A B), row10012 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10016 h.agree (rest t A B), row10020 h.agree (rest t A B)⟩, ⟨row10027 h.agree (rest t A B), row10049 h.agree (rest t A B)⟩⟩, ⟨⟨row10050 h.agree (rest t A B), row10129 h.agree (rest t A B)⟩, ⟨row10130 h.agree (rest t A B), row10131 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10132 h.agree (rest t A B), row10134 h.agree (rest t A B)⟩, ⟨row10142 h.agree (rest t A B), row10143 h.agree (rest t A B)⟩⟩, ⟨⟨row10163 h.agree (rest t A B), row10164 h.agree (rest t A B)⟩, ⟨row10264 h.agree (rest t A B), row10265 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10266 h.agree (rest t A B), row10267 h.agree (rest t A B)⟩, ⟨row10268 h.agree (rest t A B), row10269 h.agree (rest t A B)⟩⟩, ⟨⟨row10270 h.agree (rest t A B), row10276 h.agree (rest t A B)⟩, ⟨row10277 h.agree (rest t A B), row10278 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10380 h.agree (rest t A B), row10381 h.agree (rest t A B)⟩, ⟨row10382 h.agree (rest t A B), row10386 h.agree (rest t A B)⟩⟩, ⟨⟨row10387 h.agree (rest t A B), row10388 h.agree (rest t A B)⟩, ⟨row10393 h.agree (rest t A B), row10425 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10427 h.agree (rest t A B), row10428 h.agree (rest t A B)⟩, ⟨row10531 h.agree (rest t A B), row10533 h.agree (rest t A B)⟩⟩, ⟨⟨row10534 h.agree (rest t A B), row10535 h.agree (rest t A B)⟩, ⟨row10536 h.agree (rest t A B), row10537 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10538 h.agree (rest t A B), row10539 h.agree (rest t A B)⟩, ⟨row10540 h.agree (rest t A B), row10543 h.agree (rest t A B)⟩⟩, ⟨⟨row10555 h.agree (rest t A B), row10556 h.agree (rest t A B)⟩, ⟨row10703 h.agree (rest t A B), row10704 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row10705 h.agree (rest t A B), row10707 h.agree (rest t A B)⟩, ⟨row10708 h.agree (rest t A B), row10715 h.agree (rest t A B)⟩⟩, ⟨⟨row10716 h.agree (rest t A B), row10749 h.agree (rest t A B)⟩, ⟨row10823 h.agree (rest t A B), row10824 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10826 h.agree (rest t A B), row10827 h.agree (rest t A B)⟩, ⟨row10828 h.agree (rest t A B), row10831 h.agree (rest t A B)⟩⟩, ⟨⟨row10836 h.agree (rest t A B), row10839 h.agree (rest t A B)⟩, ⟨row10840 h.agree (rest t A B), row10846 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10854 h.agree (rest t A B), row10982 h.agree (rest t A B)⟩, ⟨row10983 h.agree (rest t A B), row10984 h.agree (rest t A B)⟩⟩, ⟨⟨row10986 h.agree (rest t A B), row10988 h.agree (rest t A B)⟩, ⟨row10989 h.agree (rest t A B), row10990 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11002 h.agree (rest t A B), row11008 h.agree (rest t A B)⟩, ⟨row11009 h.agree (rest t A B), row11016 h.agree (rest t A B)⟩⟩, ⟨⟨row11032 h.agree (rest t A B), row11127 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11128 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11134 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11236 h.agree (rest t A B), row11382 h.agree (rest t A B)⟩, ⟨row11526 h.agree (rest t A B), row11646 h.agree (rest t A B)⟩⟩, ⟨⟨row11734 h.agree (rest t A B), row11894 h.agree (rest t A B)⟩, ⟨row11902 h.agree (rest t A B), row12058 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12202 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12208 h.agree (rest t A B)⟩, ⟨row12213 h.agree (rest t A B), row12318 h.agree (rest t A B)⟩⟩, ⟨⟨row12319 h.agree (rest t A B), row12453 h.agree (rest t A B)⟩, ⟨row12496 h.agree (rest t A B), row12626 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12627 h.agree (rest t A B), row12768 h.agree (rest t A B)⟩, ⟨row12771 h.agree (rest t A B), row12905 h.agree (rest t A B)⟩⟩, ⟨⟨row12910 h.agree (rest t A B), row13063 h.agree (rest t A B)⟩, ⟨row13072 h.agree (rest t A B), row13268 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13269 h.agree (rest t A B), row13278 h.agree (rest t A B)⟩, ⟨row13433 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13434 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13438 h.agree (rest t A B), row13546 h.agree (rest t A B)⟩, ⟨row13726 h.agree (rest t A B), row13860 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14000 h.agree (rest t A B), row14140 h.agree (rest t A B)⟩, ⟨row14142 h.agree (rest t A B), row14348 h.agree (rest t A B)⟩⟩, ⟨⟨row14502 h.agree (rest t A B), row14666 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14667 h.agree (rest t A B), row14668 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14669 h.agree (rest t A B), row14670 h.agree (rest t A B)⟩, ⟨row14671 h.agree (rest t A B), row14672 h.agree (rest t A B)⟩⟩, ⟨⟨row14673 h.agree (rest t A B), row14674 h.agree (rest t A B)⟩, ⟨row14782 h.agree (rest t A B), row14783 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14784 h.agree (rest t A B), row14785 h.agree (rest t A B)⟩, ⟨row14786 h.agree (rest t A B), row14787 h.agree (rest t A B)⟩⟩, ⟨⟨row14788 h.agree (rest t A B), row14789 h.agree (rest t A B)⟩, ⟨row14790 h.agree (rest t A B), row14791 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14920 h.agree (rest t A B), row14921 h.agree (rest t A B)⟩, ⟨row14922 h.agree (rest t A B), row14923 h.agree (rest t A B)⟩⟩, ⟨⟨row14924 h.agree (rest t A B), row14925 h.agree (rest t A B)⟩, ⟨row14927 h.agree (rest t A B), row14929 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14930 h.agree (rest t A B), row15057 h.agree (rest t A B)⟩, ⟨row15058 h.agree (rest t A B), row15059 h.agree (rest t A B)⟩⟩, ⟨⟨row15061 h.agree (rest t A B), row15062 h.agree (rest t A B)⟩, ⟨row15063 h.agree (rest t A B), row15064 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15091 h.agree (rest t A B), row15189 h.agree (rest t A B)⟩, ⟨row15190 h.agree (rest t A B), row15193 h.agree (rest t A B)⟩⟩, ⟨⟨row15194 h.agree (rest t A B), row15198 h.agree (rest t A B)⟩, ⟨row15211 h.agree (rest t A B), row15222 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15331 h.agree (rest t A B), row15332 h.agree (rest t A B)⟩, ⟨row15333 h.agree (rest t A B), row15334 h.agree (rest t A B)⟩⟩, ⟨⟨row15335 h.agree (rest t A B), row15336 h.agree (rest t A B)⟩, ⟨row15337 h.agree (rest t A B), row15339 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15340 h.agree (rest t A B), row15341 h.agree (rest t A B)⟩, ⟨row15342 h.agree (rest t A B), row15344 h.agree (rest t A B)⟩⟩, ⟨⟨row15350 h.agree (rest t A B), row15370 h.agree (rest t A B)⟩, ⟨row15372 h.agree (rest t A B), row15379 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row15514 h.agree (rest t A B), row15515 h.agree (rest t A B)⟩, ⟨row15516 h.agree (rest t A B), row15517 h.agree (rest t A B)⟩⟩, ⟨⟨row15521 h.agree (rest t A B), row15522 h.agree (rest t A B)⟩, ⟨row15525 h.agree (rest t A B), row15529 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15530 h.agree (rest t A B), row15562 h.agree (rest t A B)⟩, ⟨row15695 h.agree (rest t A B), row15696 h.agree (rest t A B)⟩⟩, ⟨⟨row15697 h.agree (rest t A B), row15701 h.agree (rest t A B)⟩, ⟨row15702 h.agree (rest t A B), row15704 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15706 h.agree (rest t A B), row15708 h.agree (rest t A B)⟩, ⟨row15716 h.agree (rest t A B), row15725 h.agree (rest t A B)⟩⟩, ⟨⟨row15837 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15838 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15843 h.agree (rest t A B), row15959 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16055 h.agree (rest t A B), row16189 h.agree (rest t A B)⟩, ⟨row16317 h.agree (rest t A B), row16321 h.agree (rest t A B)⟩⟩, ⟨⟨row16477 h.agree (rest t A B), row16617 h.agree (rest t A B)⟩, ⟨row16757 h.agree (rest t A B), row16921 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17975 h.agree (rest t A B), row17976 h.agree (rest t A B)⟩, ⟨row17977 h.agree (rest t A B), row17978 h.agree (rest t A B)⟩⟩, ⟨⟨row17979 h.agree (rest t A B), row17980 h.agree (rest t A B)⟩, ⟨row17983 h.agree (rest t A B), row17987 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17993 h.agree (rest t A B), row18090 h.agree (rest t A B)⟩, ⟨row18091 h.agree (rest t A B), row18092 h.agree (rest t A B)⟩⟩, ⟨⟨row18094 h.agree (rest t A B), row18095 h.agree (rest t A B)⟩, ⟨row18097 h.agree (rest t A B), row18098 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18099 h.agree (rest t A B), row18100 h.agree (rest t A B)⟩, ⟨row18101 h.agree (rest t A B), row18102 h.agree (rest t A B)⟩⟩, ⟨⟨row18105 h.agree (rest t A B), row18108 h.agree (rest t A B)⟩, ⟨row18277 h.agree (rest t A B), row18278 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18279 h.agree (rest t A B), row18280 h.agree (rest t A B)⟩, ⟨row18281 h.agree (rest t A B), row18282 h.agree (rest t A B)⟩⟩, ⟨⟨row18295 h.agree (rest t A B), row18296 h.agree (rest t A B)⟩, ⟨row18434 h.agree (rest t A B), row18435 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row18436 h.agree (rest t A B), row18437 h.agree (rest t A B)⟩, ⟨row18438 h.agree (rest t A B), row18439 h.agree (rest t A B)⟩⟩, ⟨⟨row18442 h.agree (rest t A B), row18460 h.agree (rest t A B)⟩, ⟨row18575 h.agree (rest t A B), row18576 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18577 h.agree (rest t A B), row18578 h.agree (rest t A B)⟩, ⟨row18579 h.agree (rest t A B), row18580 h.agree (rest t A B)⟩⟩, ⟨⟨row18609 h.agree (rest t A B), row18610 h.agree (rest t A B)⟩, ⟨row18697 h.agree (rest t A B), row18698 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18699 h.agree (rest t A B), row18700 h.agree (rest t A B)⟩, ⟨row18701 h.agree (rest t A B), row18703 h.agree (rest t A B)⟩⟩, ⟨⟨row18704 h.agree (rest t A B), row18705 h.agree (rest t A B)⟩, ⟨row18706 h.agree (rest t A B), row18707 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18708 h.agree (rest t A B), row18709 h.agree (rest t A B)⟩, ⟨row18710 h.agree (rest t A B), row18711 h.agree (rest t A B)⟩⟩, ⟨⟨row18712 h.agree (rest t A B), row18714 h.agree (rest t A B)⟩, ⟨row18715 h.agree (rest t A B), row18718 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18757 h.agree (rest t A B), row18765 h.agree (rest t A B)⟩, ⟨row18766 h.agree (rest t A B), row18889 h.agree (rest t A B)⟩⟩, ⟨⟨row18890 h.agree (rest t A B), row18891 h.agree (rest t A B)⟩, ⟨row18892 h.agree (rest t A B), row18893 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18894 h.agree (rest t A B), row18897 h.agree (rest t A B)⟩, ⟨row18898 h.agree (rest t A B), row18901 h.agree (rest t A B)⟩⟩, ⟨⟨row18909 h.agree (rest t A B), row18910 h.agree (rest t A B)⟩, ⟨row18925 h.agree (rest t A B), row18926 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19029 h.agree (rest t A B), row19030 h.agree (rest t A B)⟩, ⟨row19033 h.agree (rest t A B), row19034 h.agree (rest t A B)⟩⟩, ⟨⟨row19035 h.agree (rest t A B), row19036 h.agree (rest t A B)⟩, ⟨row19037 h.agree (rest t A B), row19038 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19048 h.agree (rest t A B), row19057 h.agree (rest t A B)⟩, ⟨row19062 h.agree (rest t A B), row19151 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19152 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19153 h.agree (rest t A B)⟩, ⟨row19241 h.agree (rest t A B), row19355 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row19481 h.agree (rest t A B), row19615 h.agree (rest t A B)⟩, ⟨row19733 h.agree (rest t A B), row19735 h.agree (rest t A B)⟩⟩, ⟨⟨row19739 h.agree (rest t A B), row19907 h.agree (rest t A B)⟩, ⟨row19913 h.agree (rest t A B), row19917 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20079 h.agree (rest t A B), row20081 h.agree (rest t A B)⟩, ⟨row20085 h.agree (rest t A B), row20203 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21289 h.agree (rest t A B), row21290 h.agree (rest t A B)⟩, ⟨row21291 h.agree (rest t A B), row21293 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21294 h.agree (rest t A B), row21295 h.agree (rest t A B)⟩, ⟨row21313 h.agree (rest t A B), row21403 h.agree (rest t A B)⟩⟩, ⟨⟨row21404 h.agree (rest t A B), row21407 h.agree (rest t A B)⟩, ⟨row21409 h.agree (rest t A B), row21410 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21411 h.agree (rest t A B), row21413 h.agree (rest t A B)⟩, ⟨row21423 h.agree (rest t A B), row21439 h.agree (rest t A B)⟩⟩, ⟨⟨row21459 h.agree (rest t A B), row21527 h.agree (rest t A B)⟩, ⟨row21528 h.agree (rest t A B), row21529 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21530 h.agree (rest t A B), row21532 h.agree (rest t A B)⟩, ⟨row21549 h.agree (rest t A B), row21679 h.agree (rest t A B)⟩⟩, ⟨⟨row21681 h.agree (rest t A B), row21682 h.agree (rest t A B)⟩, ⟨row21685 h.agree (rest t A B), row21687 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21688 h.agree (rest t A B), row21691 h.agree (rest t A B)⟩, ⟨row21692 h.agree (rest t A B), row21695 h.agree (rest t A B)⟩⟩, ⟨⟨row21871 h.agree (rest t A B), row21872 h.agree (rest t A B)⟩, ⟨row21873 h.agree (rest t A B), row21874 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21875 h.agree (rest t A B), row21904 h.agree (rest t A B)⟩, ⟨row21993 h.agree (rest t A B), row21995 h.agree (rest t A B)⟩⟩, ⟨⟨row21996 h.agree (rest t A B), row21999 h.agree (rest t A B)⟩, ⟨row22000 h.agree (rest t A B), row22001 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22003 h.agree (rest t A B), row22005 h.agree (rest t A B)⟩, ⟨row22006 h.agree (rest t A B), row22139 h.agree (rest t A B)⟩⟩, ⟨⟨row22140 h.agree (rest t A B), row22141 h.agree (rest t A B)⟩, ⟨row22143 h.agree (rest t A B), row22144 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row22155 h.agree (rest t A B), row22277 h.agree (rest t A B)⟩, ⟨row22278 h.agree (rest t A B), row22279 h.agree (rest t A B)⟩⟩, ⟨⟨row22280 h.agree (rest t A B), row22283 h.agree (rest t A B)⟩, ⟨row22285 h.agree (rest t A B), row22286 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22289 h.agree (rest t A B), row22291 h.agree (rest t A B)⟩, ⟨row22293 h.agree (rest t A B), row22465 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row22466 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25687 h.agree (rest t A B)⟩, ⟨row25688 h.agree (rest t A B), row25689 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25690 h.agree (rest t A B), row25691 h.agree (rest t A B)⟩, ⟨row25692 h.agree (rest t A B), row25693 h.agree (rest t A B)⟩⟩, ⟨⟨row25694 h.agree (rest t A B), row25779 h.agree (rest t A B)⟩, ⟨row25780 h.agree (rest t A B), row25781 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25782 h.agree (rest t A B), row25785 h.agree (rest t A B)⟩, ⟨row25786 h.agree (rest t A B), row25789 h.agree (rest t A B)⟩⟩, ⟨⟨row25790 h.agree (rest t A B), row25809 h.agree (rest t A B)⟩, ⟨row25897 h.agree (rest t A B), row25898 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25901 h.agree (rest t A B), row25902 h.agree (rest t A B)⟩, ⟨row25903 h.agree (rest t A B), row25904 h.agree (rest t A B)⟩⟩, ⟨⟨row25905 h.agree (rest t A B), row25906 h.agree (rest t A B)⟩, ⟨row25907 h.agree (rest t A B), row25908 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26031 h.agree (rest t A B), row26032 h.agree (rest t A B)⟩, ⟨row26033 h.agree (rest t A B), row26035 h.agree (rest t A B)⟩⟩, ⟨⟨row26036 h.agree (rest t A B), row26037 h.agree (rest t A B)⟩, ⟨row26038 h.agree (rest t A B), row26046 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26166 h.agree (rest t A B), row26167 h.agree (rest t A B)⟩, ⟨row26168 h.agree (rest t A B), row26170 h.agree (rest t A B)⟩⟩, ⟨⟨row26171 h.agree (rest t A B), row26172 h.agree (rest t A B)⟩, ⟨row26173 h.agree (rest t A B), row26174 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26175 h.agree (rest t A B), row26176 h.agree (rest t A B)⟩, ⟨row26183 h.agree (rest t A B), row26193 h.agree (rest t A B)⟩⟩, ⟨⟨row26194 h.agree (rest t A B), row26197 h.agree (rest t A B)⟩, ⟨row26207 h.agree (rest t A B), row26301 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row26302 h.agree (rest t A B), row26304 h.agree (rest t A B)⟩, ⟨row26305 h.agree (rest t A B), row26308 h.agree (rest t A B)⟩⟩, ⟨⟨row26309 h.agree (rest t A B), row26310 h.agree (rest t A B)⟩, ⟨row26312 h.agree (rest t A B), row26323 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26328 h.agree (rest t A B), row26351 h.agree (rest t A B)⟩, ⟨row26462 h.agree (rest t A B), row26463 h.agree (rest t A B)⟩⟩, ⟨⟨row26464 h.agree (rest t A B), row26467 h.agree (rest t A B)⟩, ⟨row26469 h.agree (rest t A B), row26470 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26472 h.agree (rest t A B), row26473 h.agree (rest t A B)⟩, ⟨row26474 h.agree (rest t A B), row26475 h.agree (rest t A B)⟩⟩, ⟨⟨row26478 h.agree (rest t A B), row26504 h.agree (rest t A B)⟩, ⟨row26621 h.agree (rest t A B), row26622 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26623 h.agree (rest t A B), row26624 h.agree (rest t A B)⟩, ⟨row26625 h.agree (rest t A B), row26626 h.agree (rest t A B)⟩⟩, ⟨⟨row26627 h.agree (rest t A B), row26628 h.agree (rest t A B)⟩, ⟨row26629 h.agree (rest t A B), row26630 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26648 h.agree (rest t A B), row26650 h.agree (rest t A B)⟩, ⟨row26652 h.agree (rest t A B), row26757 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row26758 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26759 h.agree (rest t A B)⟩, ⟨row26760 h.agree (rest t A B), row26761 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26762 h.agree (rest t A B), row26763 h.agree (rest t A B)⟩, ⟨row26785 h.agree (rest t A B), row26851 h.agree (rest t A B)⟩⟩, ⟨⟨row26855 h.agree (rest t A B), row26856 h.agree (rest t A B)⟩, ⟨row26857 h.agree (rest t A B), row26858 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26862 h.agree (rest t A B), row26969 h.agree (rest t A B)⟩, ⟨row26971 h.agree (rest t A B), row26972 h.agree (rest t A B)⟩⟩, ⟨⟨row26973 h.agree (rest t A B), row26975 h.agree (rest t A B)⟩, ⟨row26977 h.agree (rest t A B), row26978 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26979 h.agree (rest t A B), row27103 h.agree (rest t A B)⟩, ⟨row27107 h.agree (rest t A B), row27108 h.agree (rest t A B)⟩⟩, ⟨⟨row27109 h.agree (rest t A B), row27110 h.agree (rest t A B)⟩, ⟨row27237 h.agree (rest t A B), row27238 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row27239 h.agree (rest t A B), row27240 h.agree (rest t A B)⟩, ⟨row27241 h.agree (rest t A B), row27265 h.agree (rest t A B)⟩⟩, ⟨⟨row27266 h.agree (rest t A B), row27373 h.agree (rest t A B)⟩, ⟨row27375 h.agree (rest t A B), row27383 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27384 h.agree (rest t A B), row27393 h.agree (rest t A B)⟩, ⟨row27409 h.agree (rest t A B), row27415 h.agree (rest t A B)⟩⟩, ⟨⟨row27416 h.agree (rest t A B), row27533 h.agree (rest t A B)⟩, ⟨row27534 h.agree (rest t A B), row27536 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27537 h.agree (rest t A B), row27538 h.agree (rest t A B)⟩, ⟨row27539 h.agree (rest t A B), row27545 h.agree (rest t A B)⟩⟩, ⟨⟨row27547 h.agree (rest t A B), row27559 h.agree (rest t A B)⟩, ⟨row27563 h.agree (rest t A B), row27577 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27578 h.agree (rest t A B), row27693 h.agree (rest t A B)⟩, ⟨row27694 h.agree (rest t A B), row27695 h.agree (rest t A B)⟩⟩, ⟨⟨row27696 h.agree (rest t A B), row27697 h.agree (rest t A B)⟩, ⟨row27698 h.agree (rest t A B), row27700 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row27701 h.agree (rest t A B), row27702 h.agree (rest t A B)⟩, ⟨row27745 h.agree (rest t A B), row27746 h.agree (rest t A B)⟩⟩, ⟨⟨row27796 h.agree (rest t A B), row27829 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row27830 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row28824 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28825 h.agree (rest t A B), row28850 h.agree (rest t A B)⟩, ⟨row28871 h.agree (rest t A B), row28872 h.agree (rest t A B)⟩⟩, ⟨⟨row28952 h.agree (rest t A B), row28956 h.agree (rest t A B)⟩, ⟨row28961 h.agree (rest t A B), row28962 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29066 h.agree (rest t A B), row29070 h.agree (rest t A B)⟩, ⟨row29072 h.agree (rest t A B), row29235 h.agree (rest t A B)⟩⟩, ⟨⟨row29236 h.agree (rest t A B), row29238 h.agree (rest t A B)⟩, ⟨row29242 h.agree (rest t A B), row29243 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29244 h.agree (rest t A B), row29393 h.agree (rest t A B)⟩, ⟨row29394 h.agree (rest t A B), row29396 h.agree (rest t A B)⟩⟩, ⟨⟨row29397 h.agree (rest t A B), row29400 h.agree (rest t A B)⟩, ⟨row29542 h.agree (rest t A B), row29544 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row29554 h.agree (rest t A B), row29570 h.agree (rest t A B)⟩, ⟨row29661 h.agree (rest t A B), row29662 h.agree (rest t A B)⟩⟩, ⟨⟨row29670 h.agree (rest t A B), row29685 h.agree (rest t A B)⟩, ⟨row29706 h.agree (rest t A B), row29813 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29814 h.agree (rest t A B), row29849 h.agree (rest t A B)⟩, ⟨row29850 h.agree (rest t A B), row29948 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row29961 h.agree (rest t A B), row30057 h.agree (rest t A B)⟩, ⟨row30077 h.agree (rest t A B), row30079 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30095 h.agree (rest t A B), row30101 h.agree (rest t A B)⟩, ⟨row30193 h.agree (rest t A B), row30195 h.agree (rest t A B)⟩⟩, ⟨⟨row30201 h.agree (rest t A B), row30321 h.agree (rest t A B)⟩, ⟨row30327 h.agree (rest t A B), row30349 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30365 h.agree (rest t A B), row30511 h.agree (rest t A B)⟩, ⟨row30647 h.agree (rest t A B), row30649 h.agree (rest t A B)⟩⟩, ⟨⟨row30651 h.agree (rest t A B), row30661 h.agree (rest t A B)⟩, ⟨row30799 h.agree (rest t A B), row30803 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row30831 h.agree (rest t A B), row30935 h.agree (rest t A B)⟩, ⟨row30939 h.agree (rest t A B), row30945 h.agree (rest t A B)⟩⟩, ⟨⟨row30961 h.agree (rest t A B), row30987 h.agree (rest t A B)⟩, ⟨row31089 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row32083 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32084 h.agree (rest t A B), row32089 h.agree (rest t A B)⟩, ⟨row32090 h.agree (rest t A B), row32095 h.agree (rest t A B)⟩⟩, ⟨⟨row32115 h.agree (rest t A B), row32189 h.agree (rest t A B)⟩, ⟨row32191 h.agree (rest t A B), row32192 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row32193 h.agree (rest t A B), row32194 h.agree (rest t A B)⟩, ⟨row32196 h.agree (rest t A B), row32197 h.agree (rest t A B)⟩⟩, ⟨⟨row32198 h.agree (rest t A B), row32221 h.agree (rest t A B)⟩, ⟨row32232 h.agree (rest t A B), row32327 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32328 h.agree (rest t A B), row32329 h.agree (rest t A B)⟩, ⟨row32330 h.agree (rest t A B), row32332 h.agree (rest t A B)⟩⟩, ⟨⟨row32347 h.agree (rest t A B), row32348 h.agree (rest t A B)⟩, ⟨row32349 h.agree (rest t A B), row32453 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row32455 h.agree (rest t A B), row32456 h.agree (rest t A B)⟩, ⟨row32460 h.agree (rest t A B), row32465 h.agree (rest t A B)⟩⟩, ⟨⟨row32469 h.agree (rest t A B), row32470 h.agree (rest t A B)⟩, ⟨row32478 h.agree (rest t A B), row32645 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32646 h.agree (rest t A B), row32647 h.agree (rest t A B)⟩, ⟨row32649 h.agree (rest t A B), row32650 h.agree (rest t A B)⟩⟩, ⟨⟨row32668 h.agree (rest t A B), row32780 h.agree (rest t A B)⟩, ⟨row32781 h.agree (rest t A B), row32782 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row32785 h.agree (rest t A B), row32786 h.agree (rest t A B)⟩, ⟨row32788 h.agree (rest t A B), row32815 h.agree (rest t A B)⟩⟩, ⟨⟨row32817 h.agree (rest t A B), row32933 h.agree (rest t A B)⟩, ⟨row32934 h.agree (rest t A B), row32936 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32937 h.agree (rest t A B), row32938 h.agree (rest t A B)⟩, ⟨row32953 h.agree (rest t A B), row32964 h.agree (rest t A B)⟩⟩, ⟨⟨row33066 h.agree (rest t A B), row33067 h.agree (rest t A B)⟩, ⟨row33071 h.agree (rest t A B), row33074 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row33091 h.agree (rest t A B), row33092 h.agree (rest t A B)⟩, ⟨row33223 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row33224 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row33226 h.agree (rest t A B), row33227 h.agree (rest t A B)⟩, ⟨row33271 h.agree (rest t A B), row33277 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row33278 h.agree (rest t A B), row33353 h.agree (rest t A B)⟩, ⟨row33354 h.agree (rest t A B), row33365 h.agree (rest t A B)⟩⟩, ⟨⟨row33366 h.agree (rest t A B), row33468 h.agree (rest t A B)⟩, ⟨row33469 h.agree (rest t A B), row33473 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row33507 h.agree (rest t A B), row33637 h.agree (rest t A B)⟩, ⟨row33638 h.agree (rest t A B), row33639 h.agree (rest t A B)⟩⟩, ⟨⟨row33649 h.agree (rest t A B), row33795 h.agree (rest t A B)⟩, ⟨row33797 h.agree (rest t A B), row33798 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row33799 h.agree (rest t A B), row33801 h.agree (rest t A B)⟩, ⟨row33945 h.agree (rest t A B), row33955 h.agree (rest t A B)⟩⟩, ⟨⟨row33956 h.agree (rest t A B), row34063 h.agree (rest t A B)⟩, ⟨row34065 h.agree (rest t A B), row34066 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row34069 h.agree (rest t A B), row34071 h.agree (rest t A B)⟩, ⟨row34075 h.agree (rest t A B), row34088 h.agree (rest t A B)⟩⟩, ⟨⟨row34215 h.agree (rest t A B), row34253 h.agree (rest t A B)⟩, ⟨row34254 h.agree (rest t A B), row34349 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row34350 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c35425 h⟩, ⟨c35426 h, c35428⟩⟩, ⟨⟨c35429, c35430⟩, ⟨c35432, c35433⟩⟩⟩⟩, ⟨⟨⟨⟨c35434, c35441 h⟩, ⟨c35442, c35456 h⟩⟩, ⟨⟨c35457 h, c35459⟩, ⟨c35472 h, c35473⟩⟩⟩, ⟨⟨⟨c35487 h, c35488 h⟩, ⟨c35489, c35491⟩⟩, ⟨⟨c35495, c35503 h⟩, ⟨c35505, c35509⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c35513, c35515⟩, ⟨c35517, c35518 h⟩⟩, ⟨⟨c35534 h, c35536⟩, ⟨c35549 h, c35550 h⟩⟩⟩, ⟨⟨⟨c35551, c35565 h⟩, ⟨c35566, c35569⟩⟩, ⟨⟨c35573, c35575⟩, ⟨c35577, c35579⟩⟩⟩⟩, ⟨⟨⟨⟨c35580 h, c35581 h⟩, ⟨c35585, c35611 h⟩⟩, ⟨⟨c35613 h, c35614 h⟩, ⟨c35615 h, c35616 h⟩⟩⟩, ⟨⟨⟨c35617, c35618⟩, ⟨c35619, c35622⟩⟩, ⟨⟨c35623, c35624⟩, ⟨c35626, c35628⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c35630, c35631 h⟩, ⟨c35635, c35639⟩⟩, ⟨⟨c35641, c35643⟩, ⟨c35645, c35646 h⟩⟩⟩, ⟨⟨⟨c35647 h, c35648⟩, ⟨c35649, c35650⟩⟩, ⟨⟨c35651, c35653⟩, ⟨c35677 h, c35678 h⟩⟩⟩⟩, ⟨⟨⟨⟨c35680, c35682⟩, ⟨c35684, c35693 h⟩⟩, ⟨⟨c35697, c35701⟩, ⟨c35703, c35705⟩⟩⟩, ⟨⟨⟨c35707, c35708 h⟩, ⟨c35709 h, c35711⟩⟩, ⟨⟨c35715, c35724 h⟩, ⟨c35725, c35728⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c35734, c35736⟩, ⟨c35738, c35739 h⟩⟩, ⟨⟨c35741 h, c35743 h⟩, ⟨c35744 h, c35745⟩⟩⟩, ⟨⟨⟨c35747, c35751⟩, ⟨c35759 h, c35760⟩⟩, ⟨⟨c35761, c35764⟩, ⟨c35765, c35769⟩⟩⟩⟩, ⟨⟨⟨⟨c35771, c35773⟩, ⟨c35774 h, c35790 h⟩⟩, ⟨⟨c35800, c35802⟩, ⟨c35804, c35805 h⟩⟩⟩, ⟨⟨⟨c35807 h, c35809 h⟩, ⟨c35811 h, c35813 h⟩⟩, ⟨⟨c35814 h, c35815⟩, ⟨c35824, c35826⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c35828, c35829 h⟩, ⟨c35830, c35833⟩⟩, ⟨⟨c35837, c35844 h⟩, ⟨c35845 h, c35855⟩⟩⟩, ⟨⟨⟨c35857, c35859⟩, ⟨c35860 h, c35861⟩⟩, ⟨⟨c35862, c35864⟩, ⟨c35865, c35866⟩⟩⟩⟩, ⟨⟨⟨⟨c35867, c35868⟩, ⟨c35875 h, c35876 h⟩⟩, ⟨⟨c35877, c35878⟩, ⟨c35879, c35881⟩⟩⟩, ⟨⟨⟨c35882, c35883⟩, ⟨c35884, c35891 h⟩⟩, ⟨⟨c35892, c35893⟩, ⟨c35895, c35896⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c35897, c35898⟩, ⟨c35899, c35901⟩⟩, ⟨⟨c35903, c35905⟩, ⟨c35906 h, c35907 h⟩⟩⟩, ⟨⟨⟨c35917, c35919⟩, ⟨c35921, c35922 h⟩⟩, ⟨⟨c35924, c35926⟩, ⟨c35927, c35932⟩⟩⟩⟩, ⟨⟨⟨⟨c35934, c35936⟩, ⟨c35937 h, c35938 h⟩⟩, ⟨⟨c35939 h, c35940 h⟩, ⟨c35943 h, c35944 h⟩⟩⟩, ⟨⟨⟨c35945 h, c35946 h⟩, ⟨c35950 h, c35953⟩⟩, ⟨⟨c35984, c35992⟩, ⟨c35997 h, c36000⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c36028, c36029⟩, ⟨c36031, c36033⟩⟩, ⟨⟨c36038, c36039⟩, ⟨c36041, c36044 h⟩⟩⟩, ⟨⟨⟨c36046 h, c36048⟩, ⟨c36050, c36052⟩⟩, ⟨⟨c36055, c36084⟩, ⟨c36086, c36088⟩⟩⟩⟩, ⟨⟨⟨⟨c36092 h, c36093 h⟩, ⟨c36097, c36100⟩⟩, ⟨⟨c36102, c36103⟩, ⟨c36106 h, c36108⟩⟩⟩, ⟨⟨⟨c36112 h, c36116⟩, ⟨c36123, c36129⟩⟩, ⟨⟨c36131, c36133⟩, ⟨c36138 h, c36139 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36140 h, c36144⟩, ⟨c36149, c36180⟩⟩, ⟨⟨c36186 h, c36191⟩, ⟨c36196, c36227⟩⟩⟩, ⟨⟨⟨c36233 h, c36235⟩, ⟨c36236, c36237⟩⟩, ⟨⟨c36238, c36239⟩, ⟨c36240, c36241⟩⟩⟩⟩, ⟨⟨⟨⟨c36243 h, c36244 h⟩, ⟨c36245 h, c36246⟩⟩, ⟨⟨c36247, c36249⟩, ⟨c36250, c36251⟩⟩⟩, ⟨⟨⟨c36252, c36254 h⟩, ⟨c36255 h, c36256 h⟩⟩, ⟨⟨c36257, c36286⟩, ⟨c36288, c36290⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c36293, c36294⟩, ⟨c36296, c36298⟩⟩, ⟨⟨c36301 h, c36304⟩, ⟨c36305, c36308 h⟩⟩⟩, ⟨⟨⟨c36311 h, c36313⟩, ⟨c36320, c36327⟩⟩, ⟨⟨c36331, c36333⟩, ⟨c36335, c36337⟩⟩⟩⟩, ⟨⟨⟨⟨c36340, c36343⟩, ⟨c36345, c36348 h⟩⟩, ⟨⟨c36350 h, c36352⟩, ⟨c36354, c36356⟩⟩⟩, ⟨⟨⟨c36359, c36388⟩, ⟨c36390, c36392⟩⟩, ⟨⟨c36396 h, c36398⟩, ⟨c36399, c36403⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36406, c36435⟩, ⟨c36437, c36439⟩⟩, ⟨⟨c36442 h, c36443 h⟩, ⟨c36450, c36453⟩⟩⟩, ⟨⟨⟨c36486, c36490 h⟩, ⟨c36495, c36500⟩⟩, ⟨⟨c36531, c36537 h⟩, ⟨c36539, c36540⟩⟩⟩⟩, ⟨⟨⟨⟨c36541, c36542⟩, ⟨c36543, c36544⟩⟩, ⟨⟨c36545, c36547 h⟩, ⟨c36548 h, c36549 h⟩⟩⟩, ⟨⟨⟨c36550, c36551⟩, ⟨c36553, c36555⟩⟩, ⟨⟨c36556, c36558 h⟩, ⟨c36559 h, c36560 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c36561, c36562⟩, ⟨c36563, c36564⟩⟩, ⟨⟨c36566, c36568⟩, ⟨c36569 h, c36570 h⟩⟩⟩, ⟨⟨⟨c36571 h, c36572⟩, ⟨c36573, c36574⟩⟩, ⟨⟨c36575, c36576⟩, ⟨c36577, c36578⟩⟩⟩⟩, ⟨⟨⟨⟨c36579, c36580 h⟩, ⟨c36581 h, c36582 h⟩⟩, ⟨⟨c36586, c36594⟩, ⟨c36599, c36629 h⟩⟩⟩, ⟨⟨⟨c36633, c36641⟩, ⟨c36646, c36676 h⟩⟩, ⟨⟨c36677, c36678⟩, ⟨c36679, c36680⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c36681, c36682⟩, ⟨c36683, c36685 h⟩⟩, ⟨⟨c36686 h, c36687 h⟩, ⟨c36688, c36689⟩⟩⟩, ⟨⟨⟨c36690, c36691⟩, ⟨c36693, c36694⟩⟩, ⟨⟨c36696 h, c36697 h⟩, c36698 h⟩⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39588
