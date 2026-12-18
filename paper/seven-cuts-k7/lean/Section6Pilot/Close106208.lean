import Section6Pilot.Attach106208
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch21
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106208
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106208 Attach106208 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 779 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 780 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3
  | 781 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5
  | 782 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 785 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 786 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3
  | 787 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5
  | 788 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 789 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4
  | 790 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6
  | 791 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 794 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 795 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4
  | 796 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5
  | 797 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 800 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 801 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4
  | 802 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5
  | 803 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩
  | 806 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩
  | 809 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩
  | 812 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩
  | 813 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,2,4⟩ 5
  | 814 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,2,4⟩ 6
  | 815 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩
  | 818 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩
  | 819 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 4
  | 820 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 5
  | 821 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,5,4⟩
  | 824 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩
  | 825 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 4
  | 826 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 5
  | 827 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,3,1⟩
  | 830 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,0⟩
  | 833 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,3,1⟩
  | 836 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,0⟩
  | 839 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,2,1⟩
  | 840 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 0
  | 841 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 3
  | 842 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,3,0⟩
  | 845 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,2,1⟩
  | 848 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,3,0⟩
  | 851 => endFull t A B {0,1,2} {3,5,6} 4 3
  | 858 => ordFull t A {0,1,2} {3,5,6} 4 5
  | 859 => ordFull t A {0,1,2} {3,5,6} 4 6
  | 860 => endFull t B A {0,1,2} {3,5,6} 4 3
  | 867 => ordFull t B {0,1,2} {3,5,6} 4 5
  | 868 => ordFull t B {0,1,2} {3,5,6} 4 6
  | 869 => ordFull t A {3,5,6} {0,1,2} 4 2
  | 870 => ordFull t B {3,5,6} {0,1,2} 4 2
  | 871 => endFull t A B {0,1,2} {4,5,6} 3 4
  | 872 => endC1 t B {0,1,2} {4,5,6} 3 4
  | 873 => endC2 t A B {0,1,2} {4,5,6} 3 4 0
  | 874 => endC2 t A B {0,1,2} {4,5,6} 3 4 1
  | 875 => endC2 t A B {0,1,2} {4,5,6} 3 4 2
  | 876 => False
  | 877 => endC3b t A B {0,1,2} {4,5,6} 3 4
  | 878 => ordFull t A {0,1,2} {4,5,6} 3 5
  | 879 => ordFull t A {0,1,2} {4,5,6} 3 6
  | 880 => endFull t B A {0,1,2} {4,5,6} 3 4
  | 887 => ordFull t B {0,1,2} {4,5,6} 3 5
  | 888 => ordFull t B {0,1,2} {4,5,6} 3 6
  | 889 => ordFull t A {4,5,6} {0,1,2} 3 0
  | 890 => ordFull t A {4,5,6} {0,1,2} 3 1
  | 891 => endFull t A B {4,5,6} {0,1,2} 3 2
  | 898 => ordFull t B {4,5,6} {0,1,2} 3 0
  | 899 => ordFull t B {4,5,6} {0,1,2} 3 1
  | 900 => endFull t B A {4,5,6} {0,1,2} 3 2
  | 907 => endFull t A B {0,1,3} {2,4,6} 5 2
  | 914 => ordFull t A {0,1,3} {2,4,6} 5 4
  | 915 => ordFull t A {0,1,3} {2,4,6} 5 6
  | 925 => ordFull t A {2,4,6} {0,1,3} 5 3
  | 926 => ordFull t B {2,4,6} {0,1,3} 5 3
  | 927 => ordFull t A {0,1,3} {4,5,6} 2 4
  | 928 => endFull t A B {0,1,3} {4,5,6} 2 5
  | 929 => endC1 t B {0,1,3} {4,5,6} 2 5
  | 930 => endC2 t A B {0,1,3} {4,5,6} 2 5 0
  | 931 => endC2 t A B {0,1,3} {4,5,6} 2 5 1
  | 932 => endC2 t A B {0,1,3} {4,5,6} 2 5 3
  | 933 => False
  | 934 => endC3b t A B {0,1,3} {4,5,6} 2 5
  | 935 => ordFull t A {0,1,3} {4,5,6} 2 6
  | 936 => ordFull t B {0,1,3} {4,5,6} 2 4
  | 937 => endFull t B A {0,1,3} {4,5,6} 2 5
  | 944 => ordFull t B {0,1,3} {4,5,6} 2 6
  | 945 => ordFull t A {4,5,6} {0,1,3} 2 0
  | 946 => ordFull t A {4,5,6} {0,1,3} 2 1
  | 947 => endFull t A B {4,5,6} {0,1,3} 2 3
  | 948 => endC1 t B {4,5,6} {0,1,3} 2 3
  | 949 => endC2 t A B {4,5,6} {0,1,3} 2 3 4
  | 950 => endC2 t A B {4,5,6} {0,1,3} 2 3 5
  | 951 => endC2 t A B {4,5,6} {0,1,3} 2 3 6
  | 952 => False
  | 953 => endC3b t A B {4,5,6} {0,1,3} 2 3
  | 954 => ordFull t B {4,5,6} {0,1,3} 2 0
  | 955 => ordFull t B {4,5,6} {0,1,3} 2 1
  | 956 => endFull t B A {4,5,6} {0,1,3} 2 3
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach106208.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach106208.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach106208.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach106208.val Selector.valuation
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

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

private theorem aux786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 786 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 786 (by decide)]
  rfl

private theorem aux787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 787 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 787 (by decide)]
  rfl

private theorem aux788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 788 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 788 (by decide)]
  rfl

private theorem aux789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 789 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 789 (by decide)]
  rfl

private theorem aux790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 790 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 790 (by decide)]
  rfl

private theorem aux791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 791 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 791 (by decide)]
  rfl

private theorem aux794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 794 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 794 (by decide)]
  rfl

private theorem aux795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 795 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 795 (by decide)]
  rfl

private theorem aux796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 796 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 796 (by decide)]
  rfl

private theorem aux797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 797 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 797 (by decide)]
  rfl

private theorem aux800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 800 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 800 (by decide)]
  rfl

private theorem aux801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 801 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 801 (by decide)]
  rfl

private theorem aux802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 802 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 802 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 813 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,2,4⟩ 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 813 (by decide)]
  rfl

private theorem aux814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 814 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,2,4⟩ 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 814 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

private theorem aux819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 819 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 819 (by decide)]
  rfl

private theorem aux820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 820 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 820 (by decide)]
  rfl

private theorem aux821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 821 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,5,4⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 821 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 825 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 825 (by decide)]
  rfl

private theorem aux826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 826 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 826 (by decide)]
  rfl

private theorem aux827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 827 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,3,1⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 827 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,0⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,3,1⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

private theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,0⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

private theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,2,1⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

private theorem aux840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 840 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 0 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 840 (by decide)]
  rfl

private theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

private theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,3,0⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

private theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,2,1⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

private theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,3,0⟩ := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

private theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ endFull t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

private theorem aux858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 858 ↔ ordFull t A {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 858 (by decide)]
  rfl

private theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ ordFull t A {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

private theorem aux860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 860 ↔ endFull t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 860 (by decide)]
  rfl

private theorem aux867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 867 ↔ ordFull t B {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 867 (by decide)]
  rfl

private theorem aux868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 868 ↔ ordFull t B {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 868 (by decide)]
  rfl

private theorem aux869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 869 ↔ ordFull t A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 869 (by decide)]
  rfl

private theorem aux870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 870 ↔ ordFull t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 870 (by decide)]
  rfl

private theorem aux871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 871 ↔ endFull t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 871 (by decide)]
  rfl

private theorem aux872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 872 ↔ endC1 t B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 872 (by decide)]
  rfl

private theorem aux873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 873 ↔ endC2 t A B {0,1,2} {4,5,6} 3 4 0 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 873 (by decide)]
  rfl

private theorem aux874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 874 ↔ endC2 t A B {0,1,2} {4,5,6} 3 4 1 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 874 (by decide)]
  rfl

private theorem aux875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 875 ↔ endC2 t A B {0,1,2} {4,5,6} 3 4 2 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 875 (by decide)]
  rfl

private theorem aux876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 876 ↔ False := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 876 (by decide)]
  rfl

private theorem aux877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 877 ↔ endC3b t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 877 (by decide)]
  rfl

private theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ ordFull t A {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

private theorem aux879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 879 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 879 (by decide)]
  rfl

private theorem aux880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 880 ↔ endFull t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 880 (by decide)]
  rfl

private theorem aux887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 887 ↔ ordFull t B {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 887 (by decide)]
  rfl

private theorem aux888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 888 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 888 (by decide)]
  rfl

private theorem aux889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 889 ↔ ordFull t A {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 889 (by decide)]
  rfl

private theorem aux890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 890 ↔ ordFull t A {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 890 (by decide)]
  rfl

private theorem aux891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 891 ↔ endFull t A B {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 891 (by decide)]
  rfl

private theorem aux898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 898 ↔ ordFull t B {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 898 (by decide)]
  rfl

private theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ ordFull t B {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

private theorem aux900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 900 ↔ endFull t B A {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 900 (by decide)]
  rfl

private theorem aux907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 907 ↔ endFull t A B {0,1,3} {2,4,6} 5 2 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 907 (by decide)]
  rfl

private theorem aux914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 914 ↔ ordFull t A {0,1,3} {2,4,6} 5 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 914 (by decide)]
  rfl

private theorem aux915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 915 ↔ ordFull t A {0,1,3} {2,4,6} 5 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 915 (by decide)]
  rfl

private theorem aux925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 925 ↔ ordFull t A {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 925 (by decide)]
  rfl

private theorem aux926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 926 ↔ ordFull t B {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 926 (by decide)]
  rfl

private theorem aux927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 927 ↔ ordFull t A {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 927 (by decide)]
  rfl

private theorem aux928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 928 ↔ endFull t A B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 928 (by decide)]
  rfl

private theorem aux929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 929 ↔ endC1 t B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 929 (by decide)]
  rfl

private theorem aux930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 930 ↔ endC2 t A B {0,1,3} {4,5,6} 2 5 0 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 930 (by decide)]
  rfl

private theorem aux931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 931 ↔ endC2 t A B {0,1,3} {4,5,6} 2 5 1 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 931 (by decide)]
  rfl

private theorem aux932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 932 ↔ endC2 t A B {0,1,3} {4,5,6} 2 5 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 932 (by decide)]
  rfl

private theorem aux933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 933 ↔ False := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 933 (by decide)]
  rfl

private theorem aux934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 934 ↔ endC3b t A B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 934 (by decide)]
  rfl

private theorem aux935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 935 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 935 (by decide)]
  rfl

private theorem aux936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 936 ↔ ordFull t B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 936 (by decide)]
  rfl

private theorem aux937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 937 ↔ endFull t B A {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 937 (by decide)]
  rfl

private theorem aux944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 944 ↔ ordFull t B {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 944 (by decide)]
  rfl

private theorem aux945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 945 ↔ ordFull t A {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 945 (by decide)]
  rfl

private theorem aux946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 946 ↔ ordFull t A {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 946 (by decide)]
  rfl

private theorem aux947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 947 ↔ endFull t A B {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 947 (by decide)]
  rfl

private theorem aux948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 948 ↔ endC1 t B {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 948 (by decide)]
  rfl

private theorem aux949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 949 ↔ endC2 t A B {4,5,6} {0,1,3} 2 3 4 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 949 (by decide)]
  rfl

private theorem aux950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 950 ↔ endC2 t A B {4,5,6} {0,1,3} 2 3 5 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 950 (by decide)]
  rfl

private theorem aux951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 951 ↔ endC2 t A B {4,5,6} {0,1,3} 2 3 6 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 951 (by decide)]
  rfl

private theorem aux952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 952 ↔ False := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 952 (by decide)]
  rfl

private theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ endC3b t A B {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

private theorem aux954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 954 ↔ ordFull t B {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 954 (by decide)]
  rfl

private theorem aux955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 955 ↔ ordFull t B {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 955 (by decide)]
  rfl

private theorem aux956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 956 ↔ endFull t B A {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach106208.val Selector.valuation
  rw [Membership.selector 956 (by decide)]
  rfl

private theorem c30223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 779 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux779.mpr h3)

private theorem c30225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat false 61 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux780.mp p).1)

private theorem c30236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux781.mp p).1)

private theorem c30238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 780 → ¬ v t A B 781 → ¬ v t A B 110 → False := by
  intro p n0 n1 nb
  rcases (aux779.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux780.mpr hp)
  · exact n1 (aux781.mpr hq)

private theorem c30239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 782 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux782.mpr h3)

private theorem c30243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 111 → ¬ v t A B 117 → ¬ v t A B 112 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 111 → ¬ v t A B 117 → ¬ v t A B 110 → ¬ v t A B 785 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux785.mpr h3)

private theorem c30257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 172 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux786.mp p).1)

private theorem c30267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 787 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux787.mp p).1)

private theorem c30269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 786 → ¬ v t A B 787 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux785.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux786.mpr hp)
  · exact n1 (aux787.mpr hq)

private theorem c30270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 111 → ¬ v t A B 112 → ¬ v t A B 114 → ¬ v t A B 788 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux788.mpr h3)

private theorem c30271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 117 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 177 → False := by
  intro p deny
  exact deny ((litPat true 67 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 789 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux789.mp p).1)

private theorem c30282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 790 → ¬ v t A B 115 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux790.mp p).1)

private theorem c30284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 789 → ¬ v t A B 790 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux788.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux789.mpr hp)
  · exact n1 (aux790.mpr hq)

private theorem c30285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 791 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux791.mpr h3)

private theorem c30287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 794 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux794.mpr h3)

private theorem c30303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux794.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 0, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux794.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux794.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux795.mp p).1)

private theorem c30313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux796.mp p).1)

private theorem c30315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 795 → ¬ v t A B 796 → ¬ v t A B 114 → False := by
  intro p n0 n1 nb
  rcases (aux794.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux795.mpr hp)
  · exact n1 (aux796.mpr hq)

private theorem c30316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 113 → ¬ v t A B 115 → ¬ v t A B 116 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 113 → ¬ v t A B 115 → ¬ v t A B 110 → ¬ v t A B 797 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux797.mpr h3)

private theorem c30319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 176 → False := by
  intro p deny
  exact deny ((litPat true 66 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 161 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 113 → ¬ v t A B 116 → ¬ v t A B 114 → ¬ v t A B 800 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux800.mpr h3)

private theorem c30333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 115 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 160 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux801.mp p).1)

private theorem c30344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 117 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux802.mp p).1)

private theorem c30346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 801 → ¬ v t A B 802 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux800.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux801.mpr hp)
  · exact n1 (aux802.mpr hq)

private theorem c30347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 12 → ¬ v t A B 19 → ¬ v t A B 13 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide)
    ((litPat false 11 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 18 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 12 → ¬ v t A B 19 → ¬ v t A B 11 → ¬ v t A B 803 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 18 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux803.mpr h3)

private theorem c30349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.paint ⟨2,4,5,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat false 82 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 0, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat false 11 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.paint ⟨2,4,5,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c30354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat false 81 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat false 71 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 12 → ¬ v t A B 13 → ¬ v t A B 15 → ¬ v t A B 806 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 12 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux806.mpr h3)

private theorem c30364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 0, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat false 25 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c30378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 121 → ¬ v t A B 128 → ¬ v t A B 122 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 11 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 18 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 121 → ¬ v t A B 128 → ¬ v t A B 120 → ¬ v t A B 809 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 18 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux809.mpr h3)

private theorem c30381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 192 → False := by
  intro p deny
  exact deny ((litPat true 82 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 182 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 2, 0, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 191 → False := by
  intro p deny
  exact deny ((litPat true 81 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 181 → False := by
  intro p deny
  exact deny ((litPat true 71 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 121 → ¬ v t A B 122 → ¬ v t A B 124 → ¬ v t A B 812 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 12 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux812.mpr h3)

private theorem c30395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 0, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c30404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 17 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,6,2,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux813.mp p).1)

private theorem c30406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.armFace ⟨5,6,2,4⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux814.mp p).1)

private theorem c30408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 813 → ¬ v t A B 814 → ¬ v t A B 15 → False := by
  intro p n0 n1 nb
  rcases (aux812.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux813.mpr hp)
  · exact n1 (aux814.mpr hq)

private theorem c30409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 14 → ¬ v t A B 16 → ¬ v t A B 17 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 13 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 15 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 14 → ¬ v t A B 16 → ¬ v t A B 11 → ¬ v t A B 815 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,5,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 15 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux815.mpr h3)

private theorem c30412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat false 86 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 74 → False := by
  intro p deny
  exact deny ((litPat false 73 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 14 → ¬ v t A B 17 → ¬ v t A B 15 → ¬ v t A B 818 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 16 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux818.mpr h3)

private theorem c30427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux818.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨5,4,2,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux819.mp p).1)

private theorem c30437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat false 17 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,4,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux820.mp p).1)

private theorem c30439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 819 → ¬ v t A B 820 → ¬ v t A B 124 → False := by
  intro p n0 n1 nb
  rcases (aux818.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux820.mpr hp)
  · exact n0 (aux819.mpr hq)

private theorem c30440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 123 → ¬ v t A B 125 → ¬ v t A B 126 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 13 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 15 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 123 → ¬ v t A B 125 → ¬ v t A B 120 → ¬ v t A B 821 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,5,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 15 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux821.mpr h3)

private theorem c30442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨2,6,5,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 196 → False := by
  intro p deny
  exact deny ((litPat true 86 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 186 → False := by
  intro p deny
  exact deny ((litPat true 76 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 193 → False := by
  intro p deny
  exact deny ((litPat true 83 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 73 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 123 → ¬ v t A B 126 → ¬ v t A B 124 → ¬ v t A B 824 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 16 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux824.mpr h3)

private theorem c30457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨5,4,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux824.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 0, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux824.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 825 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨5,4,2,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux825.mp p).1)

private theorem c30468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 17 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,4,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux826.mp p).1)

private theorem c30470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 825 → ¬ v t A B 826 → ¬ v t A B 15 → False := by
  intro p n0 n1 nb
  rcases (aux824.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux826.mpr hp)
  · exact n0 (aux825.mpr hq)

private theorem c30471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 21 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,1⟩) h (by decide) (by decide) ((litPat false 20 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 130 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,1⟩) h.flip (by decide) (by decide) ((litPat true 20 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 22 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((litPat false 21 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 131 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((litPat true 21 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 41 → ¬ v t A B 85 → ¬ v t A B 50 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,3⟩) h (by decide) (by decide)
    ((litPat false 40 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 84 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 49 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 41 → ¬ v t A B 85 → ¬ v t A B 5 → ¬ v t A B 827 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 40 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 84 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨2,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux827.mpr h3)

private theorem c30482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨2,0,3,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux827.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨2,0,3,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux827.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c30486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨2,0,3,1⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux827.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c30488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨2,0,3,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux827.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c30495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 41 → ¬ v t A B 50 → ¬ v t A B 15 → ¬ v t A B 830 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 40 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 49 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨3,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux830.mpr h3)

private theorem c30496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat false 84 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.paint ⟨3,1,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux830.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 150 → ¬ v t A B 194 → ¬ v t A B 159 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide)
    ((litPat true 40 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 84 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 49 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 150 → ¬ v t A B 194 → ¬ v t A B 114 → ¬ v t A B 833 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 40 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 84 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨2,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux833.mpr h3)

private theorem c30512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.paint ⟨2,0,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 163 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨2,0,3,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨2,0,3,1⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c30526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 150 → ¬ v t A B 159 → ¬ v t A B 124 → ¬ v t A B 836 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 40 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 49 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨3,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux836.mpr h3)

private theorem c30529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 197 → False := by
  intro p deny
  exact deny ((litPat true 87 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨3,1,2,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux836.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c30530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 195 → False := by
  intro p deny
  exact deny ((litPat true 85 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨3,1,2,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux836.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c30533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨3,1,2,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux836.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c30541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 56 → ¬ v t A B 65 → ¬ v t A B 75 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide)
    ((litPat false 55 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 64 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 74 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 56 → ¬ v t A B 65 → ¬ v t A B 15 → ¬ v t A B 839 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,2,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 55 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 64 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨3,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux839.mpr h3)

private theorem c30543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.paint ⟨3,0,2,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat false 77 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c30549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c30552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 840 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat false 84 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.armFace ⟨3,0,2,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux840.mp p).1)

private theorem c30554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 0, 1, 2, 3, 3, 3] (TradeIndex.armFace ⟨3,0,2,1⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux841.mp p).1)

private theorem c30556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 840 → ¬ v t A B 841 → ¬ v t A B 124 → False := by
  intro p n0 n1 nb
  rcases (aux839.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux841.mpr hp)
  · exact n0 (aux840.mpr hq)

private theorem c30557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 56 → ¬ v t A B 75 → ¬ v t A B 5 → ¬ v t A B 842 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 55 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨2,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 74 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨2,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux842.mpr h3)

private theorem c30558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat false 64 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.paint ⟨2,1,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux842.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨2,1,3,0⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux842.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.paint ⟨2,1,3,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux842.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c30563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨2,1,3,0⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux842.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c30572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 165 → ¬ v t A B 174 → ¬ v t A B 184 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide)
    ((litPat true 55 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 64 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 74 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 165 → ¬ v t A B 174 → ¬ v t A B 124 → ¬ v t A B 845 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,2,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 55 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 64 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨3,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux845.mpr h3)

private theorem c30575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 188 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨3,0,2,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 187 → False := by
  intro p deny
  exact deny ((litPat true 77 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c30579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c30580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 167 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux845.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c30588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 165 → ¬ v t A B 184 → ¬ v t A B 114 → ¬ v t A B 848 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 55 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨2,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 74 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨2,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux848.mpr h3)

private theorem c30589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 174 → False := by
  intro p deny
  exact deny ((litPat true 64 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.paint ⟨2,1,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux848.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 178 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨2,1,3,0⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux848.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 175 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨2,1,3,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux848.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c30594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨2,1,3,0⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux848.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c30596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 166 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨2,1,3,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux848.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c30605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 5 → ¬ v t A B 8 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c30606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 114 → ¬ v t A B 117 → ¬ v t A B 115 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c30607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 5 → ¬ v t A B 65 → ¬ v t A B 50 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 64 49 {4,5,6} {0,1,2} 3 2 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 3, 3] rfl (by decide +kernel))

private theorem c30608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 114 → ¬ v t A B 174 → ¬ v t A B 159 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 64 49 {4,5,6} {0,1,2} 3 2 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 3, 3] rfl (by decide +kernel))

private theorem c30611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 15 → ¬ v t A B 19 → ¬ v t A B 16 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 14 18 15 {0,1,3} {4,5,6} 2 5 4 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 3] rfl (by decide +kernel))

private theorem c30612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 124 → ¬ v t A B 128 → ¬ v t A B 125 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 14 18 15 {0,1,3} {4,5,6} 2 5 4 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 3] rfl (by decide +kernel))

private theorem c30613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 15 → ¬ v t A B 85 → ¬ v t A B 75 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 14 84 74 {4,5,6} {0,1,3} 2 3 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 3, 3] rfl (by decide +kernel))

private theorem c30614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 124 → ¬ v t A B 194 → ¬ v t A B 184 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 14 84 74 {4,5,6} {0,1,3} 2 3 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 3, 3] rfl (by decide +kernel))

private theorem c30615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux851.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 858 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux858.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 60 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 858 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := ((aux858.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux859.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 60 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := ((aux859.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 1 → ¬ v t A B 851 → ¬ v t A B 858 → ¬ v t A B 859 → ¬ v t A B 9 → False := by
  intro p na851 na858 na859 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106208 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106208 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na851 (aux851.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106208 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na858 (aux858.mpr hand)
    · exact na859 (aux859.mpr hand)

private theorem c30662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 860 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := (aux860.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 867 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := ((aux867.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 868 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := ((aux868.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 110 → ¬ v t A B 860 → ¬ v t A B 867 → ¬ v t A B 868 → ¬ v t A B 118 → False := by
  intro p na860 na867 na868 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106208 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106208 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na860 (aux860.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106208 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na867 (aux867.mpr hand)
    · exact na868 (aux868.mpr hand)

private theorem c30709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 29 → False := by
  intro p deny
  have mem := (aux869.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 28 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 39 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 3 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide,
      show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 38 (by decide) [0, 0, 1, 2, 3, 4, 4] rfl {5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 1 → ¬ v t A B 869 → ¬ v t A B 61 → False := by
  intro p na869 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 60 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106208 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na869 (aux869.mpr hand)

private theorem c30718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 1 → ¬ v t A B 869 → ¬ v t A B 46 → False := by
  intro p na869 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 45 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106208 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na869 (aux869.mpr hand)

private theorem c30719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 1 → ¬ v t A B 869 → ¬ v t A B 29 → False := by
  intro p na869 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 28 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106208 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na869 (aux869.mpr hand)

private theorem c30720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := (aux870.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 28 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 3 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide,
      show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 38 (by decide) [0, 0, 1, 2, 3, 4, 4] rfl {5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 110 → ¬ v t A B 870 → ¬ v t A B 170 → False := by
  intro p na870 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 60 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106208 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na870 (aux870.mpr hand)

private theorem c30729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 110 → ¬ v t A B 870 → ¬ v t A B 155 → False := by
  intro p na870 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 45 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106208 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na870 (aux870.mpr hand)

private theorem c30730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 110 → ¬ v t A B 870 → ¬ v t A B 138 → False := by
  intro p na870 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 28 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106208 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na870 (aux870.mpr hand)

private theorem c30731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux871.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := aux872.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({4,5,6} : Finset V).erase 4) = {3,5,6} by decide] at mem
  exact deny ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 873 → ¬ v t A B 110 → ¬ v t A B 170 → False := by
  intro p
  have hw := (aux873.mp p).2.2
  rw [show insert (3 : V) (({4,5,6} : Finset V).erase 4) = Joint.decode 104 by decide,
      show ({0,1,2} : Finset V).erase 0 = Joint.decode 6 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 6 16)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [110, 170] (by decide +kernel) hw

private theorem c30738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 874 → ¬ v t A B 110 → ¬ v t A B 155 → False := by
  intro p
  have hw := (aux874.mp p).2.2
  rw [show insert (3 : V) (({4,5,6} : Finset V).erase 4) = Joint.decode 104 by decide,
      show ({0,1,2} : Finset V).erase 1 = Joint.decode 5 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 5 16)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [110, 155] (by decide +kernel) hw

private theorem c30740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux875.mp p).2.1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 34 → False := by
  intro p; exact (aux876.mp p).elim

private theorem c30754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux877.mp p).1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 872 → ¬ v t A B 873 → ¬ v t A B 874 → ¬ v t A B 875 → ¬ v t A B 876 → ¬ v t A B 877 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux871.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux872.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,2} : Finset V), d = 0 ∨ d = 1 ∨ d = 2 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux873.mpr h2)
    · exact n2b (aux874.mpr h2)
    · exact n2c (aux875.mpr h2)
  · exact n3b (aux877.mpr h3)

private theorem c30759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := (aux878.mp p).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {0,1,2} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux878.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := ((aux878.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 49 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux878.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := ((aux878.mp p).2.1 2 (by decide)).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide,
      show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 37 (by decide) [0, 0, 1, 2, 3, 4, 3] rfl {0,1} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := (aux879.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {0,1,2} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux879.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := ((aux879.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 49 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux879.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → v t A B 4 → ¬ v t A B 104 → False := by
  intro p hd deny
  have htr : triple t A {0,1,2} (({4,5,6} : Finset V).erase 6) {3,6} := by
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide,
        show ({3,6} : Finset V) = {3,6} by decide]
    exact (litTriple false 3 (by decide) [0, 0, 0, 1, 2, 2, 1] rfl {0,1,2} {4,5} {3,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 103 (by decide) [0, 1, 2, 3, 4, 4, 4] rfl {4,5,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux879.mp p).2.2 htr))

private theorem c30775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 5 → ¬ v t A B 871 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 9 → False := by
  intro p na871 na878 na879 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106208 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na871 (aux871.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na878 (aux878.mpr hand)
    · exact na879 (aux879.mpr hand)

private theorem c30776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 5 → ¬ v t A B 871 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 8 → False := by
  intro p na871 na878 na879 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {0,1,2} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106208 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na871 (aux871.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na878 (aux878.mpr hand)
    · exact na879 (aux879.mpr hand)

private theorem c30778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := (aux880.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := ((aux887.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux887.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 49 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 143 → False := by
  intro p deny
  have mem := ((aux887.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := ((aux888.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux888.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 49 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 143 → False := by
  intro p deny
  have mem := ((aux888.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 114 → ¬ v t A B 880 → ¬ v t A B 887 → ¬ v t A B 888 → ¬ v t A B 118 → False := by
  intro p na880 na887 na888 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106208 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na880 (aux880.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na887 (aux887.mpr hand)
    · exact na888 (aux888.mpr hand)

private theorem c30826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux889.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux889.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux889.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux890.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux890.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux890.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux891.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 5 → ¬ v t A B 889 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 34 → False := by
  intro p na889 na890 na891 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 3 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106208 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na891 (aux891.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na889 (aux889.mpr hand)
    · exact na890 (aux890.mpr hand)

private theorem c30873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux898.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := ((aux898.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux898.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux899.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := ((aux899.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux899.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 143 → False := by
  intro p deny
  have mem := (aux900.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 114 → ¬ v t A B 898 → ¬ v t A B 899 → ¬ v t A B 900 → ¬ v t A B 143 → False := by
  intro p na898 na899 na900 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 3 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106208 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na900 (aux900.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106208 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na898 (aux898.mpr hand)
    · exact na899 (aux899.mpr hand)

private theorem c30919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 18 → False := by
  intro p deny
  have mem := (aux907.mp p).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 914 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := ((aux914.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 80 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 915 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := ((aux915.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 80 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 11 → ¬ v t A B 907 → ¬ v t A B 914 → ¬ v t A B 915 → ¬ v t A B 18 → False := by
  intro p na907 na914 na915 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth false 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 106208 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 106208 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na907 (aux907.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 106208 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na914 (aux914.mpr hand)
    · exact na915 (aux915.mpr hand)

private theorem c31013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := (aux925.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 18 → False := by
  intro p deny
  have mem := ((aux925.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := ((aux925.mp p).2.1 2 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 37 (by decide) [0, 0, 1, 2, 3, 4, 3] rfl {4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux925.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux925.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 11 → ¬ v t A B 925 → ¬ v t A B 81 → False := by
  intro p na925 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 80 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106208 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na925 (aux925.mpr hand)

private theorem c31022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 11 → ¬ v t A B 925 → ¬ v t A B 71 → False := by
  intro p na925 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 70 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106208 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na925 (aux925.mpr hand)

private theorem c31023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 11 → ¬ v t A B 925 → ¬ v t A B 24 → False := by
  intro p na925 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106208 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na925 (aux925.mpr hand)

private theorem c31024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := (aux926.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 2 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 37 (by decide) [0, 0, 1, 2, 3, 4, 3] rfl {4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 120 → ¬ v t A B 926 → ¬ v t A B 190 → False := by
  intro p na926 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 80 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106208 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na926 (aux926.mpr hand)

private theorem c31033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 120 → ¬ v t A B 926 → ¬ v t A B 180 → False := by
  intro p na926 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 70 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106208 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na926 (aux926.mpr hand)

private theorem c31034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 120 → ¬ v t A B 926 → ¬ v t A B 133 → False := by
  intro p na926 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106208 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na926 (aux926.mpr hand)

private theorem c31035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux927.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux927.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := ((aux927.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 74 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux927.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 39 → False := by
  intro p deny
  have mem := ((aux927.mp p).2.1 3 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide,
      show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 38 (by decide) [0, 0, 1, 2, 3, 4, 4] rfl {0,1} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → v t A B 12 → ¬ v t A B 104 → False := by
  intro p hd deny
  have htr : triple t A {0,1,3} (({4,5,6} : Finset V).erase 4) {2,4} := by
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide,
        show ({2,4} : Finset V) = {2,4} by decide]
    exact (litTriple false 11 (by decide) [0, 0, 1, 0, 1, 2, 2] rfl {0,1,3} {5,6} {2,4} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 103 (by decide) [0, 1, 2, 3, 4, 4, 4] rfl {4,5,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux927.mp p).2.2 htr))

private theorem c31043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 18 → False := by
  intro p deny
  have mem := (aux928.mp p).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := aux929.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({4,5,6} : Finset V).erase 5) = {2,4,6} by decide] at mem
  exact deny ((litBoth true 10 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 930 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := (aux930.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 931 → ¬ v t A B 120 → ¬ v t A B 180 → False := by
  intro p
  have hw := (aux931.mp p).2.2
  rw [show insert (2 : V) (({4,5,6} : Finset V).erase 5) = Joint.decode 84 by decide,
      show ({0,1,3} : Finset V).erase 1 = Joint.decode 9 by decide,
      show ({5} : Finset V) = Joint.decode 32 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 84 9 32)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 32).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [120, 180] (by decide +kernel) hw

private theorem c31053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 932 → ¬ v t A B 120 → ¬ v t A B 130 → ¬ v t A B 133 → False := by
  intro p
  have hw := (aux932.mp p).2.2
  rw [show insert (2 : V) (({4,5,6} : Finset V).erase 5) = Joint.decode 84 by decide,
      show ({0,1,3} : Finset V).erase 3 = Joint.decode 3 by decide,
      show ({5} : Finset V) = Joint.decode 32 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 84 3 32)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 3 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 32).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [120, 130, 133] (by decide +kernel) hw

private theorem c31055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 933 → ¬ v t A B 85 → False := by
  intro p; exact (aux933.mp p).elim

private theorem c31062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux934.mp p).1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 929 → ¬ v t A B 930 → ¬ v t A B 931 → ¬ v t A B 932 → ¬ v t A B 933 → ¬ v t A B 934 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux928.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux929.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,3} : Finset V), d = 0 ∨ d = 1 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux930.mpr h2)
    · exact n2b (aux931.mpr h2)
    · exact n2c (aux932.mpr h2)
  · exact n3b (aux934.mpr h3)

private theorem c31071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := (aux935.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 15 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux935.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := ((aux935.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 74 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux935.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 15 → ¬ v t A B 927 → ¬ v t A B 928 → ¬ v t A B 935 → ¬ v t A B 19 → False := by
  intro p na927 na928 na935 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106208 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na928 (aux928.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na927 (aux927.mpr hand)
    · exact na935 (aux935.mpr hand)

private theorem c31080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 15 → ¬ v t A B 927 → ¬ v t A B 928 → ¬ v t A B 935 → ¬ v t A B 18 → False := by
  intro p na927 na928 na935 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth false 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106208 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na928 (aux928.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na927 (aux927.mpr hand)
    · exact na935 (aux935.mpr hand)

private theorem c31081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 15 → ¬ v t A B 927 → ¬ v t A B 928 → ¬ v t A B 935 → ¬ v t A B 16 → False := by
  intro p na927 na928 na935 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth false 15 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106208 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na928 (aux928.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na927 (aux927.mpr hand)
    · exact na935 (aux935.mpr hand)

private theorem c31083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := ((aux936.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 84 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 184 → False := by
  intro p deny
  have mem := ((aux936.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 74 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 143 → False := by
  intro p deny
  have mem := ((aux936.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux936.mp p).2.1 3 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide,
      show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 38 (by decide) [0, 0, 1, 2, 3, 4, 4] rfl {0,1} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := (aux937.mp p).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := (aux944.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 84 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 184 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 74 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 143 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 124 → ¬ v t A B 936 → ¬ v t A B 937 → ¬ v t A B 944 → ¬ v t A B 127 → False := by
  intro p na936 na937 na944 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth true 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106208 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na937 (aux937.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106208 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na936 (aux936.mpr hand)
    · exact na944 (aux944.mpr hand)

private theorem c31130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux945.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 18 → False := by
  intro p deny
  have mem := ((aux945.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := ((aux945.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 15 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux946.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 18 → False := by
  intro p deny
  have mem := ((aux946.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := ((aux946.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 15 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux947.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 948 → ¬ v t A B 114 → False := by
  intro p deny
  have mem := aux948.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({0,1,3} : Finset V).erase 3) = {0,1,2} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 39 → False := by
  intro p deny
  have mem := (aux949.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 38 (by decide) [0, 0, 1, 2, 3, 4, 4] rfl {5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 950 → ¬ v t A B 111 → ¬ v t A B 114 → ¬ v t A B 117 → False := by
  intro p
  have hw := (aux950.mp p).2.2
  rw [show insert (2 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 7 by decide,
      show ({4,5,6} : Finset V).erase 5 = Joint.decode 80 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 7 80 8)
    (fun q => Joint.decode 7 ∈ q ∧ (∃ s ∈ q, Joint.decode 80 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 7).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [111, 114, 117] (by decide +kernel) hw

private theorem c31155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 951 → ¬ v t A B 113 → ¬ v t A B 114 → ¬ v t A B 115 → False := by
  intro p
  have hw := (aux951.mp p).2.2
  rw [show insert (2 : V) (({0,1,3} : Finset V).erase 3) = Joint.decode 7 by decide,
      show ({4,5,6} : Finset V).erase 6 = Joint.decode 48 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 7 48 8)
    (fun q => Joint.decode 7 ∈ q ∧ (∃ s ∈ q, Joint.decode 48 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 7).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [113, 114, 115] (by decide +kernel) hw

private theorem c31156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 39 → False := by
  intro p; exact (aux952.mp p).elim

private theorem c31163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 39 → False := by
  intro p deny
  have mem := ((aux953.mp p).1 4 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide,
      show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 38 (by decide) [0, 0, 1, 2, 3, 4, 4] rfl {5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 948 → ¬ v t A B 949 → ¬ v t A B 950 → ¬ v t A B 951 → ¬ v t A B 952 → ¬ v t A B 953 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux947.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux948.mpr h1)
  · have hcases : ∀ d ∈ ({4,5,6} : Finset V), d = 4 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux949.mpr h2)
    · exact n2b (aux950.mpr h2)
    · exact n2c (aux951.mpr h2)
  · exact n3b (aux953.mpr h3)

private theorem c31175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 15 → ¬ v t A B 945 → ¬ v t A B 946 → ¬ v t A B 947 → ¬ v t A B 34 → False := by
  intro p na945 na946 na947 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 2 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106208 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na947 (aux947.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 2 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na945 (aux945.mpr hand)
    · exact na946 (aux946.mpr hand)

private theorem c31176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := (aux954.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 84 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 128 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 128 → False := by
  intro p deny
  have mem := ((aux955.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := ((aux955.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 17 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := ((aux955.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 956 → ¬ v t A B 143 → False := by
  intro p deny
  have mem := (aux956.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106208) : v t A B 124 → ¬ v t A B 954 → ¬ v t A B 955 → ¬ v t A B 956 → ¬ v t A B 143 → False := by
  intro p na954 na955 na956 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 2 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106208 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na956 (aux956.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106208 2 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na954 (aux954.mpr hand)
    · exact na955 (aux955.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106208 i j = true) : False := by
  have agree : Realizes G t 106208 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106208 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R106208.unsat (v t A B) (show R106208.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 11 (by decide), no 12 (by decide)⟩⟩, ⟨⟨no 13 (by decide), no 14 (by decide)⟩, ⟨no 15 (by decide), no 16 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 17 (by decide), no 18 (by decide)⟩, ⟨no 23 (by decide), no 25 (by decide)⟩⟩, ⟨⟨no 28 (by decide), no 29 (by decide)⟩, ⟨no 33 (by decide), no 34 (by decide)⟩⟩⟩, ⟨⟨⟨no 37 (by decide), no 38 (by decide)⟩, ⟨no 40 (by decide), no 41 (by decide)⟩⟩, ⟨⟨no 42 (by decide), no 43 (by decide)⟩, ⟨no 45 (by decide), no 46 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 47 (by decide), no 48 (by decide)⟩, ⟨no 49 (by decide), no 50 (by decide)⟩⟩, ⟨⟨no 51 (by decide), no 53 (by decide)⟩, ⟨no 55 (by decide), no 56 (by decide)⟩⟩⟩, ⟨⟨⟨no 57 (by decide), no 58 (by decide)⟩, ⟨no 60 (by decide), no 61 (by decide)⟩⟩, ⟨⟨no 62 (by decide), no 63 (by decide)⟩, ⟨no 64 (by decide), no 65 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 66 (by decide), no 67 (by decide)⟩, ⟨no 68 (by decide), no 70 (by decide)⟩⟩, ⟨⟨no 71 (by decide), no 72 (by decide)⟩, ⟨no 73 (by decide), no 74 (by decide)⟩⟩⟩, ⟨⟨⟨no 76 (by decide), no 77 (by decide)⟩, ⟨no 78 (by decide), no 80 (by decide)⟩⟩, ⟨⟨no 81 (by decide), no 82 (by decide)⟩, ⟨no 83 (by decide), no 84 (by decide)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨no 85 (by decide), no 86 (by decide)⟩, ⟨no 87 (by decide), no 103 (by decide)⟩⟩, ⟨⟨row510 h.agree (rest t A B), row511 h.agree (rest t A B)⟩, ⟨row520 h.agree (rest t A B), row523 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row524 h.agree (rest t A B), row527 h.agree (rest t A B)⟩, ⟨row530 h.agree (rest t A B), row617 h.agree (rest t A B)⟩⟩, ⟨⟨row618 h.agree (rest t A B), row619 h.agree (rest t A B)⟩, ⟨row620 h.agree (rest t A B), row687 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row688 h.agree (rest t A B), row689 h.agree (rest t A B)⟩, ⟨row691 h.agree (rest t A B), row692 h.agree (rest t A B)⟩⟩, ⟨⟨row693 h.agree (rest t A B), row696 h.agree (rest t A B)⟩, ⟨row712 h.agree (rest t A B), row809 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row811 h.agree (rest t A B), row812 h.agree (rest t A B)⟩, ⟨row823 h.agree (rest t A B), row824 h.agree (rest t A B)⟩⟩, ⟨⟨row827 h.agree (rest t A B), row828 h.agree (rest t A B)⟩, ⟨row921 h.agree (rest t A B), row922 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row924 h.agree (rest t A B), row925 h.agree (rest t A B)⟩, ⟨row927 h.agree (rest t A B), row929 h.agree (rest t A B)⟩⟩, ⟨⟨row940 h.agree (rest t A B), row945 h.agree (rest t A B)⟩, ⟨row953 h.agree (rest t A B), row954 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1043 h.agree (rest t A B), row1044 h.agree (rest t A B)⟩, ⟨row1045 h.agree (rest t A B), row1046 h.agree (rest t A B)⟩⟩, ⟨⟨row1057 h.agree (rest t A B), row1058 h.agree (rest t A B)⟩, ⟨row1061 h.agree (rest t A B), row1062 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1155 h.agree (rest t A B), row1156 h.agree (rest t A B)⟩, ⟨row1157 h.agree (rest t A B), row1158 h.agree (rest t A B)⟩⟩, ⟨⟨row1159 h.agree (rest t A B), row1243 h.agree (rest t A B)⟩, ⟨row1244 h.agree (rest t A B), row1245 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1246 h.agree (rest t A B), row1313 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1314 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1315 h.agree (rest t A B)⟩⟩, ⟨⟨row1316 h.agree (rest t A B), row1317 h.agree (rest t A B)⟩, ⟨row1318 h.agree (rest t A B), row1320 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1328 h.agree (rest t A B), row1350 h.agree (rest t A B)⟩, ⟨row1405 h.agree (rest t A B), row1406 h.agree (rest t A B)⟩⟩, ⟨⟨row1408 h.agree (rest t A B), row1420 h.agree (rest t A B)⟩, ⟨row1507 h.agree (rest t A B), row1508 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1509 h.agree (rest t A B), row1510 h.agree (rest t A B)⟩, ⟨row1585 h.agree (rest t A B), row1586 h.agree (rest t A B)⟩⟩, ⟨⟨row1588 h.agree (rest t A B), row1592 h.agree (rest t A B)⟩, ⟨row1697 h.agree (rest t A B), row1698 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1704 h.agree (rest t A B), row1708 h.agree (rest t A B)⟩, ⟨row1710 h.agree (rest t A B), row1720 h.agree (rest t A B)⟩⟩, ⟨⟨row1726 h.agree (rest t A B), row1731 h.agree (rest t A B)⟩, ⟨row1855 h.agree (rest t A B), row1856 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1858 h.agree (rest t A B), row1862 h.agree (rest t A B)⟩, ⟨row1967 h.agree (rest t A B), row1968 h.agree (rest t A B)⟩⟩, ⟨⟨row1969 h.agree (rest t A B), row1970 h.agree (rest t A B)⟩, ⟨row1973 h.agree (rest t A B), row1976 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1980 h.agree (rest t A B), row2022 h.agree (rest t A B)⟩, ⟨row2095 h.agree (rest t A B), row2096 h.agree (rest t A B)⟩⟩, ⟨⟨row2098 h.agree (rest t A B), row2110 h.agree (rest t A B)⟩, ⟨row2195 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2196 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row2197 h.agree (rest t A B), row2198 h.agree (rest t A B)⟩, ⟨row2200 h.agree (rest t A B), row2202 h.agree (rest t A B)⟩⟩, ⟨⟨row2215 h.agree (rest t A B), row2287 h.agree (rest t A B)⟩, ⟨row2288 h.agree (rest t A B), row2289 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2387 h.agree (rest t A B), row2388 h.agree (rest t A B)⟩, ⟨row2390 h.agree (rest t A B), row2397 h.agree (rest t A B)⟩⟩, ⟨⟨row2471 h.agree (rest t A B), row2472 h.agree (rest t A B)⟩, ⟨row2485 h.agree (rest t A B), row2585 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2586 h.agree (rest t A B), row2588 h.agree (rest t A B)⟩, ⟨row2591 h.agree (rest t A B), row2598 h.agree (rest t A B)⟩⟩, ⟨⟨row2604 h.agree (rest t A B), row2753 h.agree (rest t A B)⟩, ⟨row2754 h.agree (rest t A B), row2756 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2767 h.agree (rest t A B), row2867 h.agree (rest t A B)⟩, ⟨row2868 h.agree (rest t A B), row2869 h.agree (rest t A B)⟩⟩, ⟨⟨row2870 h.agree (rest t A B), row2872 h.agree (rest t A B)⟩, ⟨row2876 h.agree (rest t A B), row2983 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2984 h.agree (rest t A B), row2985 h.agree (rest t A B)⟩, ⟨row3083 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3084 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3085 h.agree (rest t A B), row3086 h.agree (rest t A B)⟩, ⟨row3087 h.agree (rest t A B), row3088 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3094 h.agree (rest t A B), row3159 h.agree (rest t A B)⟩, ⟨row3160 h.agree (rest t A B), row3163 h.agree (rest t A B)⟩⟩, ⟨⟨row3164 h.agree (rest t A B), row3165 h.agree (rest t A B)⟩, ⟨row3166 h.agree (rest t A B), row3251 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3252 h.agree (rest t A B), row3254 h.agree (rest t A B)⟩, ⟨row3256 h.agree (rest t A B), row3261 h.agree (rest t A B)⟩⟩, ⟨⟨row3262 h.agree (rest t A B), row3263 h.agree (rest t A B)⟩, ⟨row3264 h.agree (rest t A B), row3273 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3361 h.agree (rest t A B), row3362 h.agree (rest t A B)⟩, ⟨row3363 h.agree (rest t A B), row3364 h.agree (rest t A B)⟩⟩, ⟨⟨row3365 h.agree (rest t A B), row3366 h.agree (rest t A B)⟩, ⟨row3369 h.agree (rest t A B), row3451 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3452 h.agree (rest t A B), row3453 h.agree (rest t A B)⟩, ⟨row3454 h.agree (rest t A B), row3455 h.agree (rest t A B)⟩⟩, ⟨⟨row3456 h.agree (rest t A B), row3462 h.agree (rest t A B)⟩, ⟨row3464 h.agree (rest t A B), row3465 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3466 h.agree (rest t A B), row3467 h.agree (rest t A B)⟩, ⟨row3473 h.agree (rest t A B), row3475 h.agree (rest t A B)⟩⟩, ⟨⟨row3553 h.agree (rest t A B), row3554 h.agree (rest t A B)⟩, ⟨row3555 h.agree (rest t A B), row3556 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3557 h.agree (rest t A B), row3558 h.agree (rest t A B)⟩, ⟨row3559 h.agree (rest t A B), row3560 h.agree (rest t A B)⟩⟩, ⟨⟨row3561 h.agree (rest t A B), row3562 h.agree (rest t A B)⟩, ⟨row3572 h.agree (rest t A B), row3689 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row3691 h.agree (rest t A B), row3692 h.agree (rest t A B)⟩, ⟨row3693 h.agree (rest t A B), row3694 h.agree (rest t A B)⟩⟩, ⟨⟨row3698 h.agree (rest t A B), row3707 h.agree (rest t A B)⟩, ⟨row3708 h.agree (rest t A B), row3709 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3710 h.agree (rest t A B), row3722 h.agree (rest t A B)⟩, ⟨row3807 h.agree (rest t A B), row3808 h.agree (rest t A B)⟩⟩, ⟨⟨row3809 h.agree (rest t A B), row3810 h.agree (rest t A B)⟩, ⟨row3811 h.agree (rest t A B), row3812 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3901 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3902 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3903 h.agree (rest t A B), row3904 h.agree (rest t A B)⟩⟩, ⟨⟨row3905 h.agree (rest t A B), row3906 h.agree (rest t A B)⟩, ⟨row3910 h.agree (rest t A B), row3977 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3978 h.agree (rest t A B), row3980 h.agree (rest t A B)⟩, ⟨row3981 h.agree (rest t A B), row3982 h.agree (rest t A B)⟩⟩, ⟨⟨row3983 h.agree (rest t A B), row3984 h.agree (rest t A B)⟩, ⟨row4069 h.agree (rest t A B), row4070 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4072 h.agree (rest t A B), row4080 h.agree (rest t A B)⟩, ⟨row4081 h.agree (rest t A B), row4082 h.agree (rest t A B)⟩⟩, ⟨⟨row4179 h.agree (rest t A B), row4180 h.agree (rest t A B)⟩, ⟨row4181 h.agree (rest t A B), row4183 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4184 h.agree (rest t A B), row4269 h.agree (rest t A B)⟩, ⟨row4270 h.agree (rest t A B), row4271 h.agree (rest t A B)⟩⟩, ⟨⟨row4272 h.agree (rest t A B), row4273 h.agree (rest t A B)⟩, ⟨row4274 h.agree (rest t A B), row4280 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4288 h.agree (rest t A B), row4371 h.agree (rest t A B)⟩, ⟨row4372 h.agree (rest t A B), row4373 h.agree (rest t A B)⟩⟩, ⟨⟨row4374 h.agree (rest t A B), row4375 h.agree (rest t A B)⟩, ⟨row4376 h.agree (rest t A B), row4378 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4380 h.agree (rest t A B), row4390 h.agree (rest t A B)⟩, ⟨row4394 h.agree (rest t A B), row4507 h.agree (rest t A B)⟩⟩, ⟨⟨row4509 h.agree (rest t A B), row4510 h.agree (rest t A B)⟩, ⟨row4512 h.agree (rest t A B), row4514 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4527 h.agree (rest t A B), row4528 h.agree (rest t A B)⟩, ⟨row4532 h.agree (rest t A B), row4625 h.agree (rest t A B)⟩⟩, ⟨⟨row4626 h.agree (rest t A B), row4627 h.agree (rest t A B)⟩, ⟨row4628 h.agree (rest t A B), row4629 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4630 h.agree (rest t A B), row4719 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4720 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4723 h.agree (rest t A B)⟩⟩, ⟨⟨row4725 h.agree (rest t A B), row4726 h.agree (rest t A B)⟩, ⟨row4743 h.agree (rest t A B), row4744 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4811 h.agree (rest t A B), row4812 h.agree (rest t A B)⟩, ⟨row4814 h.agree (rest t A B), row4845 h.agree (rest t A B)⟩⟩, ⟨⟨row4911 h.agree (rest t A B), row4912 h.agree (rest t A B)⟩, ⟨row4916 h.agree (rest t A B), row4921 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4922 h.agree (rest t A B), row4997 h.agree (rest t A B)⟩, ⟨row4998 h.agree (rest t A B), row5014 h.agree (rest t A B)⟩⟩, ⟨⟨row5051 h.agree (rest t A B), row5109 h.agree (rest t A B)⟩, ⟨row5110 h.agree (rest t A B), row5111 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5116 h.agree (rest t A B), row5133 h.agree (rest t A B)⟩, ⟨row5157 h.agree (rest t A B), row5279 h.agree (rest t A B)⟩⟩, ⟨⟨row5280 h.agree (rest t A B), row5295 h.agree (rest t A B)⟩, ⟨row5296 h.agree (rest t A B), row5391 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5392 h.agree (rest t A B), row5393 h.agree (rest t A B)⟩, ⟨row5394 h.agree (rest t A B), row5400 h.agree (rest t A B)⟩⟩, ⟨⟨row5507 h.agree (rest t A B), row5508 h.agree (rest t A B)⟩, ⟨row5509 h.agree (rest t A B), row5510 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5607 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5608 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5609 h.agree (rest t A B), row5610 h.agree (rest t A B)⟩⟩, ⟨⟨row5611 h.agree (rest t A B), row5612 h.agree (rest t A B)⟩, ⟨row5613 h.agree (rest t A B), row5614 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5622 h.agree (rest t A B), row5701 h.agree (rest t A B)⟩, ⟨row5702 h.agree (rest t A B), row5725 h.agree (rest t A B)⟩⟩, ⟨⟨row5726 h.agree (rest t A B), row5803 h.agree (rest t A B)⟩, ⟨row5804 h.agree (rest t A B), row5879 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row5880 h.agree (rest t A B), row5881 h.agree (rest t A B)⟩, ⟨row5887 h.agree (rest t A B), row5888 h.agree (rest t A B)⟩⟩, ⟨⟨row5991 h.agree (rest t A B), row5993 h.agree (rest t A B)⟩, ⟨row5994 h.agree (rest t A B), row5995 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5996 h.agree (rest t A B), row6001 h.agree (rest t A B)⟩, ⟨row6002 h.agree (rest t A B), row6003 h.agree (rest t A B)⟩⟩, ⟨⟨row6004 h.agree (rest t A B), row6149 h.agree (rest t A B)⟩, ⟨row6150 h.agree (rest t A B), row6157 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6158 h.agree (rest t A B), row6261 h.agree (rest t A B)⟩, ⟨row6263 h.agree (rest t A B), row6315 h.agree (rest t A B)⟩⟩, ⟨⟨row6316 h.agree (rest t A B), row6389 h.agree (rest t A B)⟩, ⟨row6391 h.agree (rest t A B), row6392 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6403 h.agree (rest t A B), row6415 h.agree (rest t A B)⟩, ⟨row6416 h.agree (rest t A B), row6489 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6490 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6491 h.agree (rest t A B)⟩, ⟨row6493 h.agree (rest t A B), row6494 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6565 h.agree (rest t A B), row6566 h.agree (rest t A B)⟩, ⟨row6569 h.agree (rest t A B), row6570 h.agree (rest t A B)⟩⟩, ⟨⟨row6576 h.agree (rest t A B), row6675 h.agree (rest t A B)⟩, ⟨row6676 h.agree (rest t A B), row6679 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6685 h.agree (rest t A B), row6686 h.agree (rest t A B)⟩, ⟨row6767 h.agree (rest t A B), row6768 h.agree (rest t A B)⟩⟩, ⟨⟨row6769 h.agree (rest t A B), row6770 h.agree (rest t A B)⟩, ⟨row6772 h.agree (rest t A B), row6857 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6858 h.agree (rest t A B), row6859 h.agree (rest t A B)⟩, ⟨row6860 h.agree (rest t A B), row6863 h.agree (rest t A B)⟩⟩, ⟨⟨row6871 h.agree (rest t A B), row6872 h.agree (rest t A B)⟩, ⟨row6877 h.agree (rest t A B), row6959 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6960 h.agree (rest t A B), row6961 h.agree (rest t A B)⟩, ⟨row6964 h.agree (rest t A B), row6967 h.agree (rest t A B)⟩⟩, ⟨⟨row6968 h.agree (rest t A B), row6992 h.agree (rest t A B)⟩, ⟨row7077 h.agree (rest t A B), row7078 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7079 h.agree (rest t A B), row7080 h.agree (rest t A B)⟩, ⟨row7081 h.agree (rest t A B), row7082 h.agree (rest t A B)⟩⟩, ⟨⟨row7083 h.agree (rest t A B), row7093 h.agree (rest t A B)⟩, ⟨row7096 h.agree (rest t A B), row7115 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7213 h.agree (rest t A B), row7215 h.agree (rest t A B)⟩, ⟨row7216 h.agree (rest t A B), row7218 h.agree (rest t A B)⟩⟩, ⟨⟨row7307 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7308 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7309 h.agree (rest t A B), row7311 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7312 h.agree (rest t A B), row7319 h.agree (rest t A B)⟩, ⟨row7383 h.agree (rest t A B), row7384 h.agree (rest t A B)⟩⟩, ⟨⟨row7385 h.agree (rest t A B), row7386 h.agree (rest t A B)⟩, ⟨row7393 h.agree (rest t A B), row7394 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7395 h.agree (rest t A B), row7396 h.agree (rest t A B)⟩, ⟨row7421 h.agree (rest t A B), row7493 h.agree (rest t A B)⟩⟩, ⟨⟨row7494 h.agree (rest t A B), row7497 h.agree (rest t A B)⟩, ⟨row7503 h.agree (rest t A B), row7585 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7586 h.agree (rest t A B), row7587 h.agree (rest t A B)⟩, ⟨row7588 h.agree (rest t A B), row7589 h.agree (rest t A B)⟩⟩, ⟨⟨row7590 h.agree (rest t A B), row7676 h.agree (rest t A B)⟩, ⟨row7677 h.agree (rest t A B), row7678 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7685 h.agree (rest t A B), row7689 h.agree (rest t A B)⟩, ⟨row7690 h.agree (rest t A B), row7693 h.agree (rest t A B)⟩⟩, ⟨⟨row7696 h.agree (rest t A B), row7699 h.agree (rest t A B)⟩, ⟨row7777 h.agree (rest t A B), row7778 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7779 h.agree (rest t A B), row7781 h.agree (rest t A B)⟩, ⟨row7782 h.agree (rest t A B), row7783 h.agree (rest t A B)⟩⟩, ⟨⟨row7784 h.agree (rest t A B), row7796 h.agree (rest t A B)⟩, ⟨row7802 h.agree (rest t A B), row7895 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7896 h.agree (rest t A B), row7898 h.agree (rest t A B)⟩, ⟨row7899 h.agree (rest t A B), row7900 h.agree (rest t A B)⟩⟩, ⟨⟨row7901 h.agree (rest t A B), row7903 h.agree (rest t A B)⟩, ⟨row7914 h.agree (rest t A B), row7919 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row7928 h.agree (rest t A B), row7933 h.agree (rest t A B)⟩, ⟨row7934 h.agree (rest t A B), row8031 h.agree (rest t A B)⟩⟩, ⟨⟨row8032 h.agree (rest t A B), row8033 h.agree (rest t A B)⟩, ⟨row8034 h.agree (rest t A B), row8035 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8036 h.agree (rest t A B), row8125 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8126 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8127 h.agree (rest t A B)⟩⟩, ⟨⟨row8128 h.agree (rest t A B), row8129 h.agree (rest t A B)⟩, ⟨row8130 h.agree (rest t A B), row8133 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8206 h.agree (rest t A B), row8207 h.agree (rest t A B)⟩, ⟨row8208 h.agree (rest t A B), row8219 h.agree (rest t A B)⟩⟩, ⟨⟨row8220 h.agree (rest t A B), row8223 h.agree (rest t A B)⟩, ⟨row8224 h.agree (rest t A B), row8251 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8325 h.agree (rest t A B), row8326 h.agree (rest t A B)⟩, ⟨row8330 h.agree (rest t A B), row8334 h.agree (rest t A B)⟩⟩, ⟨⟨row8359 h.agree (rest t A B), row8360 h.agree (rest t A B)⟩, ⟨row8369 h.agree (rest t A B), row8422 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8423 h.agree (rest t A B), row8441 h.agree (rest t A B)⟩, ⟨row8442 h.agree (rest t A B), row8445 h.agree (rest t A B)⟩⟩, ⟨⟨row8446 h.agree (rest t A B), row8455 h.agree (rest t A B)⟩, ⟨row8523 h.agree (rest t A B), row8524 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8526 h.agree (rest t A B), row8531 h.agree (rest t A B)⟩, ⟨row8532 h.agree (rest t A B), row8536 h.agree (rest t A B)⟩⟩, ⟨⟨row8557 h.agree (rest t A B), row8619 h.agree (rest t A B)⟩, ⟨row8620 h.agree (rest t A B), row8621 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8639 h.agree (rest t A B), row8640 h.agree (rest t A B)⟩, ⟨row8643 h.agree (rest t A B), row8644 h.agree (rest t A B)⟩⟩, ⟨⟨row8721 h.agree (rest t A B), row8722 h.agree (rest t A B)⟩, ⟨row8727 h.agree (rest t A B), row8728 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8733 h.agree (rest t A B), row8736 h.agree (rest t A B)⟩, ⟨row8747 h.agree (rest t A B), row8748 h.agree (rest t A B)⟩⟩, ⟨⟨row8762 h.agree (rest t A B), row8901 h.agree (rest t A B)⟩, ⟨row8902 h.agree (rest t A B), row8903 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8915 h.agree (rest t A B), row8916 h.agree (rest t A B)⟩, ⟨row8919 h.agree (rest t A B), row8920 h.agree (rest t A B)⟩⟩, ⟨⟨row9021 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9022 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9023 h.agree (rest t A B), row9024 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9026 h.agree (rest t A B), row9032 h.agree (rest t A B)⟩, ⟨row9107 h.agree (rest t A B), row9108 h.agree (rest t A B)⟩⟩, ⟨⟨row9109 h.agree (rest t A B), row9110 h.agree (rest t A B)⟩, ⟨row9118 h.agree (rest t A B), row9122 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9124 h.agree (rest t A B), row9220 h.agree (rest t A B)⟩, ⟨row9223 h.agree (rest t A B), row9224 h.agree (rest t A B)⟩⟩, ⟨⟨row9320 h.agree (rest t A B), row9324 h.agree (rest t A B)⟩, ⟨row9328 h.agree (rest t A B), row9329 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9330 h.agree (rest t A B), row9334 h.agree (rest t A B)⟩, ⟨row9430 h.agree (rest t A B), row9438 h.agree (rest t A B)⟩⟩, ⟨⟨row9448 h.agree (rest t A B), row9461 h.agree (rest t A B)⟩, ⟨row9462 h.agree (rest t A B), row9534 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9535 h.agree (rest t A B), row9536 h.agree (rest t A B)⟩, ⟨row9538 h.agree (rest t A B), row9638 h.agree (rest t A B)⟩⟩, ⟨⟨row9644 h.agree (rest t A B), row9655 h.agree (rest t A B)⟩, ⟨row9656 h.agree (rest t A B), row9660 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9796 h.agree (rest t A B), row9798 h.agree (rest t A B)⟩, ⟨row9799 h.agree (rest t A B), row9800 h.agree (rest t A B)⟩⟩, ⟨⟨row9804 h.agree (rest t A B), row9810 h.agree (rest t A B)⟩, ⟨row9838 h.agree (rest t A B), row9919 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row9920 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9921 h.agree (rest t A B)⟩, ⟨row9922 h.agree (rest t A B), row9924 h.agree (rest t A B)⟩⟩, ⟨⟨row9930 h.agree (rest t A B), row10006 h.agree (rest t A B)⟩, ⟨row10007 h.agree (rest t A B), row10008 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10009 h.agree (rest t A B), row10014 h.agree (rest t A B)⟩, ⟨row10117 h.agree (rest t A B), row10118 h.agree (rest t A B)⟩⟩, ⟨⟨row10121 h.agree (rest t A B), row10122 h.agree (rest t A B)⟩, ⟨row10217 h.agree (rest t A B), row10219 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row10220 h.agree (rest t A B), row10222 h.agree (rest t A B)⟩, ⟨row10226 h.agree (rest t A B), row10228 h.agree (rest t A B)⟩⟩, ⟨⟨row10232 h.agree (rest t A B), row10323 h.agree (rest t A B)⟩, ⟨row10332 h.agree (rest t A B), row10336 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10346 h.agree (rest t A B), row10360 h.agree (rest t A B)⟩, ⟨row10432 h.agree (rest t A B), row10433 h.agree (rest t A B)⟩⟩, ⟨⟨row10434 h.agree (rest t A B), row10435 h.agree (rest t A B)⟩, ⟨row10436 h.agree (rest t A B), row10529 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10531 h.agree (rest t A B), row10532 h.agree (rest t A B)⟩, ⟨row10536 h.agree (rest t A B), row10540 h.agree (rest t A B)⟩⟩, ⟨⟨row10554 h.agree (rest t A B), row10578 h.agree (rest t A B)⟩, ⟨row10695 h.agree (rest t A B), row10696 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10698 h.agree (rest t A B), row10699 h.agree (rest t A B)⟩, ⟨row10700 h.agree (rest t A B), row10708 h.agree (rest t A B)⟩⟩, ⟨⟨row10718 h.agree (rest t A B), row10736 h.agree (rest t A B)⟩, ⟨row10817 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10818 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10819 h.agree (rest t A B), row10820 h.agree (rest t A B)⟩, ⟨row10821 h.agree (rest t A B), row10823 h.agree (rest t A B)⟩⟩, ⟨⟨row10826 h.agree (rest t A B), row10903 h.agree (rest t A B)⟩, ⟨row10905 h.agree (rest t A B), row10906 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10909 h.agree (rest t A B), row10910 h.agree (rest t A B)⟩, ⟨row11015 h.agree (rest t A B), row11016 h.agree (rest t A B)⟩⟩, ⟨⟨row11019 h.agree (rest t A B), row11023 h.agree (rest t A B)⟩, ⟨row11027 h.agree (rest t A B), row11029 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11052 h.agree (rest t A B), row11123 h.agree (rest t A B)⟩, ⟨row11124 h.agree (rest t A B), row11126 h.agree (rest t A B)⟩⟩, ⟨⟨row11127 h.agree (rest t A B), row11221 h.agree (rest t A B)⟩, ⟨row11222 h.agree (rest t A B), row11223 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11241 h.agree (rest t A B), row11321 h.agree (rest t A B)⟩, ⟨row11322 h.agree (rest t A B), row11323 h.agree (rest t A B)⟩⟩, ⟨⟨row11343 h.agree (rest t A B), row11427 h.agree (rest t A B)⟩, ⟨row11428 h.agree (rest t A B), row11429 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row11430 h.agree (rest t A B), row11431 h.agree (rest t A B)⟩, ⟨row11439 h.agree (rest t A B), row11451 h.agree (rest t A B)⟩⟩, ⟨⟨row11455 h.agree (rest t A B), row11591 h.agree (rest t A B)⟩, ⟨row11592 h.agree (rest t A B), row11594 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11633 h.agree (rest t A B), row11715 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11716 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11717 h.agree (rest t A B)⟩⟩, ⟨⟨row11718 h.agree (rest t A B), row11719 h.agree (rest t A B)⟩, ⟨row11720 h.agree (rest t A B), row11721 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11722 h.agree (rest t A B), row11801 h.agree (rest t A B)⟩, ⟨row11803 h.agree (rest t A B), row11804 h.agree (rest t A B)⟩⟩, ⟨⟨row11806 h.agree (rest t A B), row11818 h.agree (rest t A B)⟩, ⟨row11913 h.agree (rest t A B), row11914 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11915 h.agree (rest t A B), row11918 h.agree (rest t A B)⟩, ⟨row11928 h.agree (rest t A B), row11950 h.agree (rest t A B)⟩⟩, ⟨⟨row12022 h.agree (rest t A B), row12023 h.agree (rest t A B)⟩, ⟨row12024 h.agree (rest t A B), row12025 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12119 h.agree (rest t A B), row12120 h.agree (rest t A B)⟩, ⟨row12121 h.agree (rest t A B), row12122 h.agree (rest t A B)⟩⟩, ⟨⟨row12137 h.agree (rest t A B), row12219 h.agree (rest t A B)⟩, ⟨row12220 h.agree (rest t A B), row12222 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12228 h.agree (rest t A B), row12230 h.agree (rest t A B)⟩, ⟨row12241 h.agree (rest t A B), row12326 h.agree (rest t A B)⟩⟩, ⟨⟨row12328 h.agree (rest t A B), row12329 h.agree (rest t A B)⟩, ⟨row12335 h.agree (rest t A B), row12338 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12344 h.agree (rest t A B), row12489 h.agree (rest t A B)⟩, ⟨row12490 h.agree (rest t A B), row12492 h.agree (rest t A B)⟩⟩, ⟨⟨row12494 h.agree (rest t A B), row12496 h.agree (rest t A B)⟩, ⟨row12504 h.agree (rest t A B), row12531 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12613 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12614 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12615 h.agree (rest t A B), row12616 h.agree (rest t A B)⟩⟩, ⟨⟨row12617 h.agree (rest t A B), row12618 h.agree (rest t A B)⟩, ⟨row12619 h.agree (rest t A B), row12620 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row12631 h.agree (rest t A B), row12693 h.agree (rest t A B)⟩, ⟨row12694 h.agree (rest t A B), row12695 h.agree (rest t A B)⟩⟩, ⟨⟨row12696 h.agree (rest t A B), row12697 h.agree (rest t A B)⟩, ⟨row12698 h.agree (rest t A B), row12699 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12700 h.agree (rest t A B), row12701 h.agree (rest t A B)⟩, ⟨row12702 h.agree (rest t A B), row12707 h.agree (rest t A B)⟩⟩, ⟨⟨row12708 h.agree (rest t A B), row12709 h.agree (rest t A B)⟩, ⟨row12710 h.agree (rest t A B), row12712 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12813 h.agree (rest t A B), row12814 h.agree (rest t A B)⟩, ⟨row12815 h.agree (rest t A B), row12816 h.agree (rest t A B)⟩⟩, ⟨⟨row12817 h.agree (rest t A B), row12818 h.agree (rest t A B)⟩, ⟨row12903 h.agree (rest t A B), row12904 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12905 h.agree (rest t A B), row12906 h.agree (rest t A B)⟩, ⟨row12907 h.agree (rest t A B), row12908 h.agree (rest t A B)⟩⟩, ⟨⟨row12909 h.agree (rest t A B), row12910 h.agree (rest t A B)⟩, ⟨row12987 h.agree (rest t A B), row12988 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12989 h.agree (rest t A B), row12990 h.agree (rest t A B)⟩, ⟨row12991 h.agree (rest t A B), row12992 h.agree (rest t A B)⟩⟩, ⟨⟨row13077 h.agree (rest t A B), row13079 h.agree (rest t A B)⟩, ⟨row13080 h.agree (rest t A B), row13085 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13086 h.agree (rest t A B), row13087 h.agree (rest t A B)⟩, ⟨row13088 h.agree (rest t A B), row13094 h.agree (rest t A B)⟩⟩, ⟨⟨row13097 h.agree (rest t A B), row13098 h.agree (rest t A B)⟩, ⟨row13100 h.agree (rest t A B), row13102 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13104 h.agree (rest t A B), row13196 h.agree (rest t A B)⟩, ⟨row13197 h.agree (rest t A B), row13198 h.agree (rest t A B)⟩⟩, ⟨⟨row13199 h.agree (rest t A B), row13200 h.agree (rest t A B)⟩, ⟨row13202 h.agree (rest t A B), row13206 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13208 h.agree (rest t A B), row13209 h.agree (rest t A B)⟩, ⟨row13210 h.agree (rest t A B), row13211 h.agree (rest t A B)⟩⟩, ⟨⟨row13212 h.agree (rest t A B), row13213 h.agree (rest t A B)⟩, ⟨row13215 h.agree (rest t A B), row13219 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13301 h.agree (rest t A B), row13302 h.agree (rest t A B)⟩, ⟨row13303 h.agree (rest t A B), row13304 h.agree (rest t A B)⟩⟩, ⟨⟨row13305 h.agree (rest t A B), row13306 h.agree (rest t A B)⟩, ⟨row13307 h.agree (rest t A B), row13308 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13309 h.agree (rest t A B), row13310 h.agree (rest t A B)⟩, ⟨row13319 h.agree (rest t A B), row13320 h.agree (rest t A B)⟩⟩, ⟨⟨row13321 h.agree (rest t A B), row13322 h.agree (rest t A B)⟩, ⟨row13325 h.agree (rest t A B), row13343 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13359 h.agree (rest t A B), row13421 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13422 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13431 h.agree (rest t A B)⟩⟩, ⟨⟨row13511 h.agree (rest t A B), row13517 h.agree (rest t A B)⟩, ⟨row13621 h.agree (rest t A B), row13695 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13803 h.agree (rest t A B), row13963 h.agree (rest t A B)⟩, ⟨row14073 h.agree (rest t A B), row14203 h.agree (rest t A B)⟩⟩, ⟨⟨row14301 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15183 h.agree (rest t A B)⟩, ⟨row15184 h.agree (rest t A B), row15185 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15186 h.agree (rest t A B), row15192 h.agree (rest t A B)⟩, ⟨row15253 h.agree (rest t A B), row15260 h.agree (rest t A B)⟩⟩, ⟨⟨row15261 h.agree (rest t A B), row15262 h.agree (rest t A B)⟩, ⟨row15263 h.agree (rest t A B), row15264 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15351 h.agree (rest t A B), row15359 h.agree (rest t A B)⟩, ⟨row15360 h.agree (rest t A B), row15365 h.agree (rest t A B)⟩⟩, ⟨⟨row15366 h.agree (rest t A B), row15384 h.agree (rest t A B)⟩, ⟨row15449 h.agree (rest t A B), row15450 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15451 h.agree (rest t A B), row15452 h.agree (rest t A B)⟩, ⟨row15453 h.agree (rest t A B), row15456 h.agree (rest t A B)⟩⟩, ⟨⟨row15531 h.agree (rest t A B), row15533 h.agree (rest t A B)⟩, ⟨row15538 h.agree (rest t A B), row15551 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15552 h.agree (rest t A B), row15556 h.agree (rest t A B)⟩, ⟨row15627 h.agree (rest t A B), row15628 h.agree (rest t A B)⟩⟩, ⟨⟨row15629 h.agree (rest t A B), row15630 h.agree (rest t A B)⟩, ⟨row15644 h.agree (rest t A B), row15647 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row15648 h.agree (rest t A B), row15660 h.agree (rest t A B)⟩, ⟨row15753 h.agree (rest t A B), row15755 h.agree (rest t A B)⟩⟩, ⟨⟨row15756 h.agree (rest t A B), row15757 h.agree (rest t A B)⟩, ⟨row15772 h.agree (rest t A B), row15774 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15786 h.agree (rest t A B), row15879 h.agree (rest t A B)⟩, ⟨row15881 h.agree (rest t A B), row15882 h.agree (rest t A B)⟩⟩, ⟨⟨row15883 h.agree (rest t A B), row15884 h.agree (rest t A B)⟩, ⟨row15977 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15978 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row15979 h.agree (rest t A B), row15980 h.agree (rest t A B)⟩, ⟨row15981 h.agree (rest t A B), row15982 h.agree (rest t A B)⟩⟩, ⟨⟨row15985 h.agree (rest t A B), row16049 h.agree (rest t A B)⟩, ⟨row16057 h.agree (rest t A B), row16058 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16059 h.agree (rest t A B), row16079 h.agree (rest t A B)⟩, ⟨row16147 h.agree (rest t A B), row16155 h.agree (rest t A B)⟩⟩, ⟨⟨row16161 h.agree (rest t A B), row16162 h.agree (rest t A B)⟩, ⟨row16245 h.agree (rest t A B), row16247 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16248 h.agree (rest t A B), row16249 h.agree (rest t A B)⟩, ⟨row16251 h.agree (rest t A B), row16327 h.agree (rest t A B)⟩⟩, ⟨⟨row16328 h.agree (rest t A B), row16329 h.agree (rest t A B)⟩, ⟨row16345 h.agree (rest t A B), row16350 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16425 h.agree (rest t A B), row16426 h.agree (rest t A B)⟩, ⟨row16429 h.agree (rest t A B), row16443 h.agree (rest t A B)⟩⟩, ⟨⟨row16448 h.agree (rest t A B), row16549 h.agree (rest t A B)⟩, ⟨row16551 h.agree (rest t A B), row16552 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16557 h.agree (rest t A B), row16570 h.agree (rest t A B)⟩, ⟨row16573 h.agree (rest t A B), row16675 h.agree (rest t A B)⟩⟩, ⟨⟨row16677 h.agree (rest t A B), row16678 h.agree (rest t A B)⟩, ⟨row16679 h.agree (rest t A B), row16680 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16773 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16774 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16779 h.agree (rest t A B), row16780 h.agree (rest t A B)⟩⟩, ⟨⟨row16784 h.agree (rest t A B), row16839 h.agree (rest t A B)⟩, ⟨row16840 h.agree (rest t A B), row16842 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16857 h.agree (rest t A B), row16858 h.agree (rest t A B)⟩, ⟨row16943 h.agree (rest t A B), row16944 h.agree (rest t A B)⟩⟩, ⟨⟨row16946 h.agree (rest t A B), row16949 h.agree (rest t A B)⟩, ⟨row16950 h.agree (rest t A B), row17035 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17036 h.agree (rest t A B), row17043 h.agree (rest t A B)⟩, ⟨row17044 h.agree (rest t A B), row17149 h.agree (rest t A B)⟩⟩, ⟨⟨row17150 h.agree (rest t A B), row17154 h.agree (rest t A B)⟩, ⟨row17155 h.agree (rest t A B), row17156 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17251 h.agree (rest t A B), row17252 h.agree (rest t A B)⟩, ⟨row17259 h.agree (rest t A B), row17260 h.agree (rest t A B)⟩⟩, ⟨⟨row17282 h.agree (rest t A B), row17365 h.agree (rest t A B)⟩, ⟨row17372 h.agree (rest t A B), row17374 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17376 h.agree (rest t A B), row17378 h.agree (rest t A B)⟩, ⟨row17380 h.agree (rest t A B), row17382 h.agree (rest t A B)⟩⟩, ⟨⟨row17390 h.agree (rest t A B), row17539 h.agree (rest t A B)⟩, ⟨row17540 h.agree (rest t A B), row17542 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17557 h.agree (rest t A B), row17558 h.agree (rest t A B)⟩, ⟨row17586 h.agree (rest t A B), row17639 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17640 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17641 h.agree (rest t A B)⟩, ⟨row17642 h.agree (rest t A B), row17647 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17648 h.agree (rest t A B), row17725 h.agree (rest t A B)⟩, ⟨row17726 h.agree (rest t A B), row17734 h.agree (rest t A B)⟩⟩, ⟨⟨row17812 h.agree (rest t A B), row17813 h.agree (rest t A B)⟩, ⟨row17815 h.agree (rest t A B), row17816 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17915 h.agree (rest t A B), row17916 h.agree (rest t A B)⟩, ⟨row17921 h.agree (rest t A B), row17923 h.agree (rest t A B)⟩⟩, ⟨⟨row17924 h.agree (rest t A B), row18017 h.agree (rest t A B)⟩, ⟨row18018 h.agree (rest t A B), row18022 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18024 h.agree (rest t A B), row18030 h.agree (rest t A B)⟩, ⟨row18045 h.agree (rest t A B), row18125 h.agree (rest t A B)⟩⟩, ⟨⟨row18126 h.agree (rest t A B), row18127 h.agree (rest t A B)⟩, ⟨row18128 h.agree (rest t A B), row18229 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row18230 h.agree (rest t A B), row18238 h.agree (rest t A B)⟩, ⟨row18242 h.agree (rest t A B), row18255 h.agree (rest t A B)⟩⟩, ⟨⟨row18258 h.agree (rest t A B), row18372 h.agree (rest t A B)⟩, ⟨row18373 h.agree (rest t A B), row18384 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18387 h.agree (rest t A B), row18404 h.agree (rest t A B)⟩, ⟨row18501 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18502 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row18503 h.agree (rest t A B), row18509 h.agree (rest t A B)⟩, ⟨row18510 h.agree (rest t A B), row18516 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18587 h.agree (rest t A B), row18588 h.agree (rest t A B)⟩, ⟨row18594 h.agree (rest t A B), row18674 h.agree (rest t A B)⟩⟩, ⟨⟨row18675 h.agree (rest t A B), row18677 h.agree (rest t A B)⟩, ⟨row18678 h.agree (rest t A B), row18777 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18778 h.agree (rest t A B), row18785 h.agree (rest t A B)⟩, ⟨row18786 h.agree (rest t A B), row18879 h.agree (rest t A B)⟩⟩, ⟨⟨row18880 h.agree (rest t A B), row18892 h.agree (rest t A B)⟩, ⟨row18907 h.agree (rest t A B), row18908 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18987 h.agree (rest t A B), row18988 h.agree (rest t A B)⟩, ⟨row18989 h.agree (rest t A B), row18990 h.agree (rest t A B)⟩⟩, ⟨⟨row19010 h.agree (rest t A B), row19091 h.agree (rest t A B)⟩, ⟨row19092 h.agree (rest t A B), row19098 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19100 h.agree (rest t A B), row19117 h.agree (rest t A B)⟩, ⟨row19235 h.agree (rest t A B), row19236 h.agree (rest t A B)⟩⟩, ⟨⟨row19249 h.agree (rest t A B), row19258 h.agree (rest t A B)⟩, ⟨row19363 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19364 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row19366 h.agree (rest t A B), row19368 h.agree (rest t A B)⟩, ⟨row19446 h.agree (rest t A B), row19524 h.agree (rest t A B)⟩⟩, ⟨⟨row19530 h.agree (rest t A B), row19634 h.agree (rest t A B)⟩, ⟨row19734 h.agree (rest t A B), row19838 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19944 h.agree (rest t A B), row20106 h.agree (rest t A B)⟩, ⟨row20200 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20202 h.agree (rest t A B)⟩⟩, ⟨⟨row20204 h.agree (rest t A B), row20208 h.agree (rest t A B)⟩, ⟨row20276 h.agree (rest t A B), row20280 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row20360 h.agree (rest t A B), row20366 h.agree (rest t A B)⟩, ⟨row20468 h.agree (rest t A B), row20470 h.agree (rest t A B)⟩⟩, ⟨⟨row20570 h.agree (rest t A B), row20574 h.agree (rest t A B)⟩, ⟨row20672 h.agree (rest t A B), row20682 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20780 h.agree (rest t A B), row20782 h.agree (rest t A B)⟩, ⟨row20798 h.agree (rest t A B), row20936 h.agree (rest t A B)⟩⟩, ⟨⟨row21036 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21037 h.agree (rest t A B)⟩, ⟨row21038 h.agree (rest t A B), row21039 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21040 h.agree (rest t A B), row21041 h.agree (rest t A B)⟩, ⟨row21042 h.agree (rest t A B), row21053 h.agree (rest t A B)⟩⟩, ⟨⟨row21054 h.agree (rest t A B), row21116 h.agree (rest t A B)⟩, ⟨row21117 h.agree (rest t A B), row21118 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21120 h.agree (rest t A B), row21122 h.agree (rest t A B)⟩, ⟨row21124 h.agree (rest t A B), row21127 h.agree (rest t A B)⟩⟩, ⟨⟨row21128 h.agree (rest t A B), row21132 h.agree (rest t A B)⟩, ⟨row21134 h.agree (rest t A B), row21241 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21242 h.agree (rest t A B), row21243 h.agree (rest t A B)⟩, ⟨row21244 h.agree (rest t A B), row21245 h.agree (rest t A B)⟩⟩, ⟨⟨row21246 h.agree (rest t A B), row21331 h.agree (rest t A B)⟩, ⟨row21332 h.agree (rest t A B), row21333 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21334 h.agree (rest t A B), row21337 h.agree (rest t A B)⟩, ⟨row21338 h.agree (rest t A B), row21429 h.agree (rest t A B)⟩⟩, ⟨⟨row21430 h.agree (rest t A B), row21431 h.agree (rest t A B)⟩, ⟨row21432 h.agree (rest t A B), row21515 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21516 h.agree (rest t A B), row21517 h.agree (rest t A B)⟩, ⟨row21519 h.agree (rest t A B), row21520 h.agree (rest t A B)⟩⟩, ⟨⟨row21526 h.agree (rest t A B), row21528 h.agree (rest t A B)⟩, ⟨row21546 h.agree (rest t A B), row21624 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21625 h.agree (rest t A B), row21626 h.agree (rest t A B)⟩, ⟨row21628 h.agree (rest t A B), row21630 h.agree (rest t A B)⟩⟩, ⟨⟨row21634 h.agree (rest t A B), row21635 h.agree (rest t A B)⟩, ⟨row21636 h.agree (rest t A B), row21640 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row21719 h.agree (rest t A B), row21720 h.agree (rest t A B)⟩, ⟨row21722 h.agree (rest t A B), row21723 h.agree (rest t A B)⟩⟩, ⟨⟨row21724 h.agree (rest t A B), row21725 h.agree (rest t A B)⟩, ⟨row21727 h.agree (rest t A B), row21728 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21738 h.agree (rest t A B), row21740 h.agree (rest t A B)⟩, ⟨row21772 h.agree (rest t A B), row21813 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21814 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21819 h.agree (rest t A B)⟩, ⟨row21820 h.agree (rest t A B), row21901 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21902 h.agree (rest t A B), row21987 h.agree (rest t A B)⟩, ⟨row21988 h.agree (rest t A B), row22083 h.agree (rest t A B)⟩⟩, ⟨⟨row22084 h.agree (rest t A B), row22189 h.agree (rest t A B)⟩, ⟨row22190 h.agree (rest t A B), row22195 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22299 h.agree (rest t A B), row22300 h.agree (rest t A B)⟩, ⟨row22405 h.agree (rest t A B), row22406 h.agree (rest t A B)⟩⟩, ⟨⟨row22408 h.agree (rest t A B), row22410 h.agree (rest t A B)⟩, ⟨row22411 h.agree (rest t A B), row22412 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22414 h.agree (rest t A B), row22416 h.agree (rest t A B)⟩, ⟨row22418 h.agree (rest t A B), row22478 h.agree (rest t A B)⟩⟩, ⟨⟨row22601 h.agree (rest t A B), row22602 h.agree (rest t A B)⟩, ⟨row22679 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22680 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row22681 h.agree (rest t A B), row22682 h.agree (rest t A B)⟩, ⟨row22684 h.agree (rest t A B), row22750 h.agree (rest t A B)⟩⟩, ⟨⟨row22755 h.agree (rest t A B), row22839 h.agree (rest t A B)⟩, ⟨row22840 h.agree (rest t A B), row22846 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22947 h.agree (rest t A B), row22948 h.agree (rest t A B)⟩, ⟨row22950 h.agree (rest t A B), row23053 h.agree (rest t A B)⟩⟩, ⟨⟨row23054 h.agree (rest t A B), row23151 h.agree (rest t A B)⟩, ⟨row23156 h.agree (rest t A B), row23157 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23184 h.agree (rest t A B), row23259 h.agree (rest t A B)⟩, ⟨row23260 h.agree (rest t A B), row23266 h.agree (rest t A B)⟩⟩, ⟨⟨row23417 h.agree (rest t A B), row23424 h.agree (rest t A B)⟩, ⟨row23448 h.agree (rest t A B), row23515 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row23516 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23517 h.agree (rest t A B)⟩, ⟨row23519 h.agree (rest t A B), row23523 h.agree (rest t A B)⟩⟩, ⟨⟨row23591 h.agree (rest t A B), row23599 h.agree (rest t A B)⟩, ⟨row23675 h.agree (rest t A B), row23685 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23697 h.agree (rest t A B), row23783 h.agree (rest t A B)⟩, ⟨row23785 h.agree (rest t A B), row23889 h.agree (rest t A B)⟩⟩, ⟨⟨row23987 h.agree (rest t A B), row23989 h.agree (rest t A B)⟩, ⟨row24095 h.agree (rest t A B), row24101 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24253 h.agree (rest t A B), row24351 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24354 h.agree (rest t A B), row24359 h.agree (rest t A B)⟩⟩, ⟨⟨row24360 h.agree (rest t A B), row24362 h.agree (rest t A B)⟩, ⟨row24382 h.agree (rest t A B), row24437 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24438 h.agree (rest t A B), row24440 h.agree (rest t A B)⟩, ⟨row24456 h.agree (rest t A B), row24524 h.agree (rest t A B)⟩⟩, ⟨⟨row24525 h.agree (rest t A B), row24526 h.agree (rest t A B)⟩, ⟨row24627 h.agree (rest t A B), row24628 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24634 h.agree (rest t A B), row24636 h.agree (rest t A B)⟩, ⟨row24733 h.agree (rest t A B), row24734 h.agree (rest t A B)⟩⟩, ⟨⟨row24758 h.agree (rest t A B), row24838 h.agree (rest t A B)⟩, ⟨row24839 h.agree (rest t A B), row24840 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24953 h.agree (rest t A B), row24954 h.agree (rest t A B)⟩, ⟨row24956 h.agree (rest t A B), row24958 h.agree (rest t A B)⟩⟩, ⟨⟨row24976 h.agree (rest t A B), row25010 h.agree (rest t A B)⟩, ⟨row25083 h.agree (rest t A B), row25096 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25100 h.agree (rest t A B), row25116 h.agree (rest t A B)⟩, ⟨row25131 h.agree (rest t A B), row25132 h.agree (rest t A B)⟩⟩, ⟨⟨row25144 h.agree (rest t A B), row25213 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row25214 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25216 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25221 h.agree (rest t A B), row25222 h.agree (rest t A B)⟩, ⟨row25299 h.agree (rest t A B), row25300 h.agree (rest t A B)⟩⟩, ⟨⟨row25304 h.agree (rest t A B), row25386 h.agree (rest t A B)⟩, ⟨row25387 h.agree (rest t A B), row25388 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row25489 h.agree (rest t A B), row25490 h.agree (rest t A B)⟩, ⟨row25496 h.agree (rest t A B), row25498 h.agree (rest t A B)⟩⟩, ⟨⟨row25592 h.agree (rest t A B), row25594 h.agree (rest t A B)⟩, ⟨row25597 h.agree (rest t A B), row25620 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25700 h.agree (rest t A B), row25701 h.agree (rest t A B)⟩, ⟨row25702 h.agree (rest t A B), row25806 h.agree (rest t A B)⟩⟩, ⟨⟨row25814 h.agree (rest t A B), row25818 h.agree (rest t A B)⟩, ⟨row25823 h.agree (rest t A B), row25958 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25993 h.agree (rest t A B), row25994 h.agree (rest t A B)⟩, ⟨row26075 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26076 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row26077 h.agree (rest t A B), row26078 h.agree (rest t A B)⟩, ⟨row26079 h.agree (rest t A B), row26080 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26081 h.agree (rest t A B), row26082 h.agree (rest t A B)⟩, ⟨row26091 h.agree (rest t A B), row26092 h.agree (rest t A B)⟩⟩, ⟨⟨row26155 h.agree (rest t A B), row26156 h.agree (rest t A B)⟩, ⟨row26157 h.agree (rest t A B), row26158 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26159 h.agree (rest t A B), row26160 h.agree (rest t A B)⟩, ⟨row26164 h.agree (rest t A B), row26167 h.agree (rest t A B)⟩⟩, ⟨⟨row26176 h.agree (rest t A B), row26207 h.agree (rest t A B)⟩, ⟨row26208 h.agree (rest t A B), row26249 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26250 h.agree (rest t A B), row26251 h.agree (rest t A B)⟩, ⟨row26252 h.agree (rest t A B), row26253 h.agree (rest t A B)⟩⟩, ⟨⟨row26254 h.agree (rest t A B), row26339 h.agree (rest t A B)⟩, ⟨row26340 h.agree (rest t A B), row26341 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26343 h.agree (rest t A B), row26344 h.agree (rest t A B)⟩, ⟨row26345 h.agree (rest t A B), row26346 h.agree (rest t A B)⟩⟩, ⟨⟨row26349 h.agree (rest t A B), row26350 h.agree (rest t A B)⟩, ⟨row26352 h.agree (rest t A B), row26369 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26370 h.agree (rest t A B), row26447 h.agree (rest t A B)⟩, ⟨row26448 h.agree (rest t A B), row26449 h.agree (rest t A B)⟩⟩, ⟨⟨row26450 h.agree (rest t A B), row26535 h.agree (rest t A B)⟩, ⟨row26536 h.agree (rest t A B), row26537 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row26538 h.agree (rest t A B), row26539 h.agree (rest t A B)⟩, ⟨row26540 h.agree (rest t A B), row26631 h.agree (rest t A B)⟩⟩, ⟨⟨row26632 h.agree (rest t A B), row26633 h.agree (rest t A B)⟩, ⟨row26634 h.agree (rest t A B), row26635 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26636 h.agree (rest t A B), row26637 h.agree (rest t A B)⟩, ⟨row26638 h.agree (rest t A B), row26640 h.agree (rest t A B)⟩⟩, ⟨⟨row26642 h.agree (rest t A B), row26643 h.agree (rest t A B)⟩, ⟨row26645 h.agree (rest t A B), row26646 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26727 h.agree (rest t A B), row26729 h.agree (rest t A B)⟩, ⟨row26730 h.agree (rest t A B), row26732 h.agree (rest t A B)⟩⟩, ⟨⟨row26733 h.agree (rest t A B), row26735 h.agree (rest t A B)⟩, ⟨row26740 h.agree (rest t A B), row26744 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26746 h.agree (rest t A B), row26747 h.agree (rest t A B)⟩, ⟨row26748 h.agree (rest t A B), row26775 h.agree (rest t A B)⟩⟩, ⟨⟨row26776 h.agree (rest t A B), row26853 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row26854 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26856 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26946 h.agree (rest t A B), row27038 h.agree (rest t A B)⟩, ⟨row27118 h.agree (rest t A B), row27242 h.agree (rest t A B)⟩⟩, ⟨⟨row27384 h.agree (rest t A B), row27386 h.agree (rest t A B)⟩, ⟨row27468 h.agree (rest t A B), row27588 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27740 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27742 h.agree (rest t A B)⟩, ⟨row27832 h.agree (rest t A B), row27924 h.agree (rest t A B)⟩⟩, ⟨⟨row28004 h.agree (rest t A B), row28128 h.agree (rest t A B)⟩, ⟨row28270 h.agree (rest t A B), row28272 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row28356 h.agree (rest t A B), row28480 h.agree (rest t A B)⟩, ⟨row28626 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row28629 h.agree (rest t A B)⟩⟩, ⟨⟨row28630 h.agree (rest t A B), row28670 h.agree (rest t A B)⟩, ⟨row28733 h.agree (rest t A B), row28734 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28735 h.agree (rest t A B), row28736 h.agree (rest t A B)⟩, ⟨row28795 h.agree (rest t A B), row28796 h.agree (rest t A B)⟩⟩, ⟨⟨row28797 h.agree (rest t A B), row28798 h.agree (rest t A B)⟩, ⟨row28799 h.agree (rest t A B), row28800 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row28894 h.agree (rest t A B), row28895 h.agree (rest t A B)⟩, ⟨row28896 h.agree (rest t A B), row28897 h.agree (rest t A B)⟩⟩, ⟨⟨row28898 h.agree (rest t A B), row29007 h.agree (rest t A B)⟩, ⟨row29008 h.agree (rest t A B), row29011 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29012 h.agree (rest t A B), row29097 h.agree (rest t A B)⟩, ⟨row29098 h.agree (rest t A B), row29101 h.agree (rest t A B)⟩⟩, ⟨⟨row29102 h.agree (rest t A B), row29183 h.agree (rest t A B)⟩, ⟨row29192 h.agree (rest t A B), row29214 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29285 h.agree (rest t A B), row29291 h.agree (rest t A B)⟩, ⟨row29292 h.agree (rest t A B), row29314 h.agree (rest t A B)⟩⟩, ⟨⟨row29423 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row29424 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row29425 h.agree (rest t A B), row29428 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29438 h.agree (rest t A B), row29467 h.agree (rest t A B)⟩, ⟨row29529 h.agree (rest t A B), row29530 h.agree (rest t A B)⟩⟩, ⟨⟨row29540 h.agree (rest t A B), row29557 h.agree (rest t A B)⟩, ⟨row29629 h.agree (rest t A B), row29630 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row29631 h.agree (rest t A B), row29632 h.agree (rest t A B)⟩, ⟨row29691 h.agree (rest t A B), row29692 h.agree (rest t A B)⟩⟩, ⟨⟨row29695 h.agree (rest t A B), row29696 h.agree (rest t A B)⟩, ⟨row29807 h.agree (rest t A B), row29808 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29809 h.agree (rest t A B), row29895 h.agree (rest t A B)⟩, ⟨row29896 h.agree (rest t A B), row29903 h.agree (rest t A B)⟩⟩, ⟨⟨row29926 h.agree (rest t A B), row29997 h.agree (rest t A B)⟩, ⟨row29998 h.agree (rest t A B), row29999 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30001 h.agree (rest t A B), row30085 h.agree (rest t A B)⟩, ⟨row30086 h.agree (rest t A B), row30087 h.agree (rest t A B)⟩⟩, ⟨⟨row30098 h.agree (rest t A B), row30107 h.agree (rest t A B)⟩, ⟨row30109 h.agree (rest t A B), row30221 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row30222 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c30223 h⟩, ⟨c30224 h, c30225⟩⟩, ⟨⟨c30226, c30227⟩, ⟨c30230, c30231⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c30234, c30236⟩, ⟨c30238, c30239 h⟩⟩, ⟨⟨c30243, c30247⟩, ⟨c30254 h, c30255 h⟩⟩⟩, ⟨⟨⟨c30257, c30258⟩, ⟨c30261, c30262⟩⟩, ⟨⟨c30265, c30267⟩, ⟨c30269, c30270 h⟩⟩⟩⟩, ⟨⟨⟨⟨c30271, c30272⟩, ⟨c30274, c30276⟩⟩, ⟨⟨c30278, c30280⟩, ⟨c30282, c30284⟩⟩⟩, ⟨⟨⟨c30285 h, c30286 h⟩, ⟨c30287, c30288⟩⟩, ⟨⟨c30289, c30292⟩, ⟨c30293, c30301 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30303, c30305⟩, ⟨c30308, c30311⟩⟩, ⟨⟨c30313, c30315⟩, ⟨c30316 h, c30317 h⟩⟩⟩, ⟨⟨⟨c30319, c30320⟩, ⟨c30323, c30324⟩⟩, ⟨⟨c30332 h, c30333⟩, ⟨c30335, c30338⟩⟩⟩⟩, ⟨⟨⟨⟨c30342, c30344⟩, ⟨c30346, c30347 h⟩⟩, ⟨⟨c30348 h, c30349⟩, ⟨c30350, c30351⟩⟩⟩, ⟨⟨⟨c30353, c30354⟩, ⟨c30355, c30363 h⟩⟩, ⟨⟨c30364, c30367⟩, ⟨c30371, c30378 h⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c30379 h, c30381⟩, ⟨c30382, c30385⟩⟩, ⟨⟨c30386, c30394 h⟩, ⟨c30395, c30398⟩⟩⟩, ⟨⟨⟨c30402, c30404⟩, ⟨c30406, c30408⟩⟩, ⟨⟨c30409 h, c30410 h⟩, ⟨c30412, c30413⟩⟩⟩⟩, ⟨⟨⟨⟨c30416, c30417⟩, ⟨c30425 h, c30427⟩⟩, ⟨⟨c30435, c30437⟩, ⟨c30439, c30440 h⟩⟩⟩, ⟨⟨⟨c30441 h, c30442⟩, ⟨c30443, c30444⟩⟩, ⟨⟨c30447, c30448⟩, ⟨c30456 h, c30457⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30460, c30466⟩, ⟨c30468, c30470⟩⟩, ⟨⟨c30471 h, c30473 h⟩, ⟨c30475 h, c30477 h⟩⟩⟩, ⟨⟨⟨c30479 h, c30480 h⟩, ⟨c30482, c30484⟩⟩, ⟨⟨c30486, c30488⟩, ⟨c30495 h, c30496⟩⟩⟩⟩, ⟨⟨⟨⟨c30510 h, c30511 h⟩, ⟨c30512, c30513⟩⟩, ⟨⟨c30517, c30526 h⟩, ⟨c30529, c30530⟩⟩⟩, ⟨⟨⟨c30533, c30541 h⟩, ⟨c30542 h, c30543⟩⟩, ⟨⟨c30545, c30549⟩, ⟨c30552, c30554⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c30556, c30557 h⟩, ⟨c30558, c30559⟩⟩, ⟨⟨c30562, c30563⟩, ⟨c30572 h, c30573 h⟩⟩⟩, ⟨⟨⟨c30575, c30576⟩, ⟨c30579, c30580⟩⟩, ⟨⟨c30588 h, c30589⟩, ⟨c30590, c30592⟩⟩⟩⟩, ⟨⟨⟨⟨c30594, c30596⟩, ⟨c30605 h, c30606 h⟩⟩, ⟨⟨c30607 h, c30608 h⟩, ⟨c30611 h, c30612 h⟩⟩⟩, ⟨⟨⟨c30613 h, c30614 h⟩, ⟨c30615, c30644⟩⟩, ⟨⟨c30646, c30652⟩, ⟨c30654, c30659 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30662, c30693⟩, ⟨c30701, c30706 h⟩⟩, ⟨⟨c30709, c30710⟩, ⟨c30711, c30712⟩⟩⟩, ⟨⟨⟨c30714, c30717 h⟩, ⟨c30718 h, c30719 h⟩⟩, ⟨⟨c30720, c30721⟩, ⟨c30722, c30723⟩⟩⟩⟩, ⟨⟨⟨⟨c30725, c30728 h⟩, ⟨c30729 h, c30730 h⟩⟩, ⟨⟨c30731, c30732⟩, ⟨c30735 h, c30738 h⟩⟩⟩, ⟨⟨⟨c30740, c30747⟩, ⟨c30754, c30758⟩⟩, ⟨⟨c30759, c30760⟩, ⟨c30762, c30764⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c30765, c30767⟩, ⟨c30768, c30770⟩⟩, ⟨⟨c30772, c30774⟩, ⟨c30775 h, c30776 h⟩⟩⟩, ⟨⟨⟨c30778, c30807⟩, ⟨c30809, c30811⟩⟩, ⟨⟨c30815, c30817⟩, ⟨c30819, c30822 h⟩⟩⟩⟩, ⟨⟨⟨⟨c30826, c30828⟩, ⟨c30830, c30834⟩⟩, ⟨⟨c30836, c30838⟩, ⟨c30841, c30871 h⟩⟩⟩, ⟨⟨⟨c30873, c30875⟩, ⟨c30877, c30881⟩⟩, ⟨⟨c30883, c30885⟩, ⟨c30888, c30918 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30919, c30948⟩, ⟨c30956, c30963 h⟩⟩, ⟨⟨c31013, c31014⟩, ⟨c31015, c31016⟩⟩⟩, ⟨⟨⟨c31018, c31021 h⟩, ⟨c31022 h, c31023 h⟩⟩, ⟨⟨c31024, c31025⟩, ⟨c31026, c31027⟩⟩⟩⟩, ⟨⟨⟨⟨c31029, c31032 h⟩, ⟨c31033 h, c31034 h⟩⟩, ⟨⟨c31035, c31036⟩, ⟨c31038, c31040⟩⟩⟩, ⟨⟨⟨c31041, c31042⟩, ⟨c31043, c31044⟩⟩, ⟨⟨c31046, c31050 h⟩, ⟨c31053 h, c31055⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31062, c31070⟩, ⟨c31071, c31072⟩⟩, ⟨⟨c31074, c31076⟩, ⟨c31079 h, c31080 h⟩⟩⟩, ⟨⟨⟨c31081 h, c31083⟩, ⟨c31085, c31087⟩⟩, ⟨⟨c31088, c31090⟩, ⟨c31118, c31119⟩⟩⟩⟩, ⟨⟨⟨⟨c31121, c31123⟩, ⟨c31127 h, c31130⟩⟩, ⟨⟨c31132, c31134⟩, ⟨c31138, c31140⟩⟩⟩, ⟨⟨⟨c31142, c31145⟩, ⟨c31146, c31147⟩⟩, ⟨⟨c31152 h, c31155 h⟩, ⟨c31156, c31163⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c31172, c31175 h⟩, ⟨c31176, c31177⟩⟩, ⟨⟨c31179, c31181⟩, ⟨c31185, c31187⟩⟩⟩, ⟨⟨c31189, c31192⟩, c31222 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106208
