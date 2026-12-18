import Section6Pilot.Attach104100
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.Batch33
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104100
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104100 Attach104100 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  if k < 958 then
    if k < 880 then
      match k with
      | 823 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩
      | 824 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,6⟩ 2
      | 825 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,6⟩ 4
      | 826 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩
      | 829 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩
      | 830 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 2
      | 831 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 4
      | 832 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩
      | 833 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,2,4⟩ 5
      | 834 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,2,4⟩ 6
      | 835 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩
      | 836 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,5,4⟩ 2
      | 837 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,5,4⟩ 6
      | 838 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩
      | 841 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,5,4⟩
      | 842 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,5,4⟩ 2
      | 843 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,5,4⟩ 6
      | 844 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩
      | 847 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,1,5,3⟩
      | 850 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,0,1⟩
      | 853 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,1,5,3⟩
      | 856 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,3,0,1⟩
      | 859 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩
      | 862 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩
      | 865 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩
      | 866 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1
      | 867 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3
      | 868 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩
      | 871 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,4⟩
      | 874 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,0,2⟩
      | 877 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩
      | 878 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 0
      | 879 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 2
      | _ => False
    else
      match k with
      | 880 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,0,2⟩
      | 883 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩
      | 884 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1
      | 885 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5
      | 886 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩
      | 889 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩
      | 890 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1
      | 891 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5
      | 892 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩
      | 895 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,5,1⟩
      | 898 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,1,0,3⟩
      | 899 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,1,0,3⟩ 1
      | 900 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,1,0,3⟩ 5
      | 901 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,5,1⟩
      | 904 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,1,0,3⟩
      | 907 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩
      | 910 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,4⟩
      | 916 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩
      | 919 => endFull t A B {0,1,3} {2,4,6} 5 2
      | 926 => ordFull t A {0,1,3} {2,4,6} 5 4
      | 927 => ordFull t A {0,1,3} {2,4,6} 5 6
      | 928 => endFull t B A {0,1,3} {2,4,6} 5 2
      | 935 => ordFull t B {0,1,3} {2,4,6} 5 4
      | 936 => ordFull t B {0,1,3} {2,4,6} 5 6
      | 937 => endFull t A B {2,4,6} {0,1,3} 5 0
      | 944 => ordFull t A {2,4,6} {0,1,3} 5 1
      | 945 => ordFull t A {2,4,6} {0,1,3} 5 3
      | 946 => endFull t B A {2,4,6} {0,1,3} 5 0
      | 953 => ordFull t B {2,4,6} {0,1,3} 5 1
      | 954 => ordFull t B {2,4,6} {0,1,3} 5 3
      | 955 => ordFull t A {0,1,3} {4,5,6} 2 4
      | 956 => endFull t A B {0,1,3} {4,5,6} 2 5
      | 957 => endC1 t B {0,1,3} {4,5,6} 2 5
      | _ => False
  else
    if k < 1021 then
      match k with
      | 958 => endC2 t A B {0,1,3} {4,5,6} 2 5 0
      | 959 => endC2 t A B {0,1,3} {4,5,6} 2 5 1
      | 960 => endC2 t A B {0,1,3} {4,5,6} 2 5 3
      | 961 => False
      | 962 => endC3b t A B {0,1,3} {4,5,6} 2 5
      | 963 => ordFull t A {0,1,3} {4,5,6} 2 6
      | 964 => ordFull t B {0,1,3} {4,5,6} 2 4
      | 965 => endFull t B A {0,1,3} {4,5,6} 2 5
      | 972 => ordFull t B {0,1,3} {4,5,6} 2 6
      | 973 => ordFull t A {4,5,6} {0,1,3} 2 0
      | 974 => ordFull t B {4,5,6} {0,1,3} 2 0
      | 975 => endFull t A B {0,2,4} {1,3,5} 6 1
      | 976 => endC1 t B {0,2,4} {1,3,5} 6 1
      | 977 => endC2 t A B {0,2,4} {1,3,5} 6 1 0
      | 978 => endC2 t A B {0,2,4} {1,3,5} 6 1 2
      | 979 => endC2 t A B {0,2,4} {1,3,5} 6 1 4
      | 980 => False
      | 981 => endC3b t A B {0,2,4} {1,3,5} 6 1
      | 982 => ordFull t A {0,2,4} {1,3,5} 6 3
      | 983 => ordFull t A {0,2,4} {1,3,5} 6 5
      | 984 => endFull t B A {0,2,4} {1,3,5} 6 1
      | 991 => ordFull t B {0,2,4} {1,3,5} 6 3
      | 992 => ordFull t B {0,2,4} {1,3,5} 6 5
      | 993 => endFull t A B {1,3,5} {0,2,4} 6 0
      | 1000 => ordFull t A {1,3,5} {0,2,4} 6 2
      | 1001 => ordFull t A {1,3,5} {0,2,4} 6 4
      | 1002 => endFull t B A {1,3,5} {0,2,4} 6 0
      | 1009 => ordFull t B {1,3,5} {0,2,4} 6 2
      | 1010 => ordFull t B {1,3,5} {0,2,4} 6 4
      | 1011 => ordFull t A {0,2,4} {3,5,6} 1 3
      | 1012 => ordFull t A {0,2,4} {3,5,6} 1 5
      | 1013 => endFull t A B {0,2,4} {3,5,6} 1 6
      | 1020 => ordFull t B {0,2,4} {3,5,6} 1 3
      | _ => False
    else
      match k with
      | 1021 => ordFull t B {0,2,4} {3,5,6} 1 5
      | 1022 => endFull t B A {0,2,4} {3,5,6} 1 6
      | 1029 => ordFull t A {3,5,6} {0,2,4} 1 0
      | 1030 => ordFull t B {3,5,6} {0,2,4} 1 0
      | 1031 => ordFull t A {1,3,5} {2,4,6} 0 2
      | 1032 => ordFull t A {1,3,5} {2,4,6} 0 4
      | 1033 => endFull t A B {1,3,5} {2,4,6} 0 6
      | 1034 => endC1 t B {1,3,5} {2,4,6} 0 6
      | 1035 => endC2 t A B {1,3,5} {2,4,6} 0 6 1
      | 1036 => endC2 t A B {1,3,5} {2,4,6} 0 6 3
      | 1037 => endC2 t A B {1,3,5} {2,4,6} 0 6 5
      | 1038 => False
      | 1039 => endC3b t A B {1,3,5} {2,4,6} 0 6
      | 1040 => ordFull t B {1,3,5} {2,4,6} 0 2
      | 1041 => ordFull t B {1,3,5} {2,4,6} 0 4
      | 1042 => endFull t B A {1,3,5} {2,4,6} 0 6
      | 1043 => endC1 t A {1,3,5} {2,4,6} 0 6
      | 1044 => endC2 t B A {1,3,5} {2,4,6} 0 6 1
      | 1045 => endC2 t B A {1,3,5} {2,4,6} 0 6 3
      | 1046 => endC2 t B A {1,3,5} {2,4,6} 0 6 5
      | 1047 => False
      | 1048 => endC3b t B A {1,3,5} {2,4,6} 0 6
      | 1049 => ordFull t A {2,4,6} {1,3,5} 0 1
      | 1050 => ordFull t A {2,4,6} {1,3,5} 0 3
      | 1051 => endFull t A B {2,4,6} {1,3,5} 0 5
      | 1052 => endC1 t B {2,4,6} {1,3,5} 0 5
      | 1053 => endC2 t A B {2,4,6} {1,3,5} 0 5 2
      | 1054 => endC2 t A B {2,4,6} {1,3,5} 0 5 4
      | 1055 => endC2 t A B {2,4,6} {1,3,5} 0 5 6
      | 1056 => False
      | 1057 => endC3b t A B {2,4,6} {1,3,5} 0 5
      | 1058 => ordFull t B {2,4,6} {1,3,5} 0 1
      | 1059 => ordFull t B {2,4,6} {1,3,5} 0 3
      | 1060 => endFull t B A {2,4,6} {1,3,5} 0 5
      | _ => False

private def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104100.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 131) (hid : (if rev then 131 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 131 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach104100.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 131) (hid : (if rev then 131 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 131 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach104100.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 131) (hid : (if rev then 131 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 131 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach104100.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 131)
    (hid : (if rev then 131 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 131 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach104100.val Selector.valuation
  rw [show (if rev then 131 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

private theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 131)
    (hid : (if rev then 131 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach104100.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (131 + k + 1) := by
  unfold v Attach104100.val Selector.valuation
  have hlen : 131 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

private theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,6⟩ 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 825 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,6⟩ 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 825 (by decide)]
  rfl

private theorem aux826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 826 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 826 (by decide)]
  rfl

private theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 831 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 831 (by decide)]
  rfl

private theorem aux832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 832 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 832 (by decide)]
  rfl

private theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,2,4⟩ 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

private theorem aux834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 834 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,6,2,4⟩ 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 834 (by decide)]
  rfl

private theorem aux835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 835 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 835 (by decide)]
  rfl

private theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,5,4⟩ 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

private theorem aux837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 837 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,5,4⟩ 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 837 (by decide)]
  rfl

private theorem aux838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 838 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 838 (by decide)]
  rfl

private theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,5,4⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

private theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,5,4⟩ 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

private theorem aux843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 843 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,5,4⟩ 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 843 (by decide)]
  rfl

private theorem aux844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 844 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 844 (by decide)]
  rfl

private theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,1,5,3⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

private theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,0,1⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

private theorem aux853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 853 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,1,5,3⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 853 (by decide)]
  rfl

private theorem aux856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 856 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,3,0,1⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 856 (by decide)]
  rfl

private theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

private theorem aux862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 862 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 862 (by decide)]
  rfl

private theorem aux865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 865 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 865 (by decide)]
  rfl

private theorem aux866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 866 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 866 (by decide)]
  rfl

private theorem aux867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 867 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 867 (by decide)]
  rfl

private theorem aux868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 868 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 868 (by decide)]
  rfl

private theorem aux871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 871 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,4⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 871 (by decide)]
  rfl

private theorem aux874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 874 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,0,2⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 874 (by decide)]
  rfl

private theorem aux877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 877 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 877 (by decide)]
  rfl

private theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

private theorem aux879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 879 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 879 (by decide)]
  rfl

private theorem aux880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 880 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,0,2⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 880 (by decide)]
  rfl

private theorem aux883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 883 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 883 (by decide)]
  rfl

private theorem aux884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 884 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 884 (by decide)]
  rfl

private theorem aux885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 885 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 885 (by decide)]
  rfl

private theorem aux886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 886 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 886 (by decide)]
  rfl

private theorem aux889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 889 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 889 (by decide)]
  rfl

private theorem aux890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 890 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 890 (by decide)]
  rfl

private theorem aux891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 891 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 891 (by decide)]
  rfl

private theorem aux892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 892 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 892 (by decide)]
  rfl

private theorem aux895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 895 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,5,1⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 895 (by decide)]
  rfl

private theorem aux898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 898 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,1,0,3⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 898 (by decide)]
  rfl

private theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,1,0,3⟩ 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

private theorem aux900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 900 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,1,0,3⟩ 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 900 (by decide)]
  rfl

private theorem aux901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 901 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,5,1⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 901 (by decide)]
  rfl

private theorem aux904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 904 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,1,0,3⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 904 (by decide)]
  rfl

private theorem aux907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 907 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 907 (by decide)]
  rfl

private theorem aux910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 910 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,4⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 910 (by decide)]
  rfl

private theorem aux916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 916 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩ := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 916 (by decide)]
  rfl

private theorem aux919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 919 ↔ endFull t A B {0,1,3} {2,4,6} 5 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 919 (by decide)]
  rfl

private theorem aux926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 926 ↔ ordFull t A {0,1,3} {2,4,6} 5 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 926 (by decide)]
  rfl

private theorem aux927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 927 ↔ ordFull t A {0,1,3} {2,4,6} 5 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 927 (by decide)]
  rfl

private theorem aux928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 928 ↔ endFull t B A {0,1,3} {2,4,6} 5 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 928 (by decide)]
  rfl

private theorem aux935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 935 ↔ ordFull t B {0,1,3} {2,4,6} 5 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 935 (by decide)]
  rfl

private theorem aux936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 936 ↔ ordFull t B {0,1,3} {2,4,6} 5 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 936 (by decide)]
  rfl

private theorem aux937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 937 ↔ endFull t A B {2,4,6} {0,1,3} 5 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 937 (by decide)]
  rfl

private theorem aux944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 944 ↔ ordFull t A {2,4,6} {0,1,3} 5 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 944 (by decide)]
  rfl

private theorem aux945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 945 ↔ ordFull t A {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 945 (by decide)]
  rfl

private theorem aux946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 946 ↔ endFull t B A {2,4,6} {0,1,3} 5 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 946 (by decide)]
  rfl

private theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ ordFull t B {2,4,6} {0,1,3} 5 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

private theorem aux954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 954 ↔ ordFull t B {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 954 (by decide)]
  rfl

private theorem aux955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 955 ↔ ordFull t A {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 955 (by decide)]
  rfl

private theorem aux956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 956 ↔ endFull t A B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 956 (by decide)]
  rfl

private theorem aux957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 957 ↔ endC1 t B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 957 (by decide)]
  rfl

private theorem aux958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 958 ↔ endC2 t A B {0,1,3} {4,5,6} 2 5 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 958 (by decide)]
  rfl

private theorem aux959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 959 ↔ endC2 t A B {0,1,3} {4,5,6} 2 5 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 959 (by decide)]
  rfl

private theorem aux960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 960 ↔ endC2 t A B {0,1,3} {4,5,6} 2 5 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 960 (by decide)]
  rfl

private theorem aux961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 961 ↔ False := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 961 (by decide)]
  rfl

private theorem aux962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 962 ↔ endC3b t A B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 962 (by decide)]
  rfl

private theorem aux963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 963 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 963 (by decide)]
  rfl

private theorem aux964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 964 ↔ ordFull t B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 964 (by decide)]
  rfl

private theorem aux965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 965 ↔ endFull t B A {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 965 (by decide)]
  rfl

private theorem aux972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 972 ↔ ordFull t B {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 972 (by decide)]
  rfl

private theorem aux973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 973 ↔ ordFull t A {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 973 (by decide)]
  rfl

private theorem aux974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 974 ↔ ordFull t B {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 974 (by decide)]
  rfl

private theorem aux975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 975 ↔ endFull t A B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 975 (by decide)]
  rfl

private theorem aux976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 976 ↔ endC1 t B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 976 (by decide)]
  rfl

private theorem aux977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 977 ↔ endC2 t A B {0,2,4} {1,3,5} 6 1 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 977 (by decide)]
  rfl

private theorem aux978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 978 ↔ endC2 t A B {0,2,4} {1,3,5} 6 1 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 978 (by decide)]
  rfl

private theorem aux979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 979 ↔ endC2 t A B {0,2,4} {1,3,5} 6 1 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 979 (by decide)]
  rfl

private theorem aux980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 980 ↔ False := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 980 (by decide)]
  rfl

private theorem aux981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 981 ↔ endC3b t A B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 981 (by decide)]
  rfl

private theorem aux982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 982 ↔ ordFull t A {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 982 (by decide)]
  rfl

private theorem aux983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 983 ↔ ordFull t A {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 983 (by decide)]
  rfl

private theorem aux984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 984 ↔ endFull t B A {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 984 (by decide)]
  rfl

private theorem aux991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 991 ↔ ordFull t B {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 991 (by decide)]
  rfl

private theorem aux992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 992 ↔ ordFull t B {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 992 (by decide)]
  rfl

private theorem aux993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 993 ↔ endFull t A B {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 993 (by decide)]
  rfl

private theorem aux1000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1000 ↔ ordFull t A {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1000 (by decide)]
  rfl

private theorem aux1001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1001 ↔ ordFull t A {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1001 (by decide)]
  rfl

private theorem aux1002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1002 ↔ endFull t B A {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1002 (by decide)]
  rfl

private theorem aux1009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1009 ↔ ordFull t B {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1009 (by decide)]
  rfl

private theorem aux1010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1010 ↔ ordFull t B {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1010 (by decide)]
  rfl

private theorem aux1011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1011 ↔ ordFull t A {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1011 (by decide)]
  rfl

private theorem aux1012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1012 ↔ ordFull t A {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1012 (by decide)]
  rfl

private theorem aux1013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1013 ↔ endFull t A B {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1013 (by decide)]
  rfl

private theorem aux1020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1020 ↔ ordFull t B {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1020 (by decide)]
  rfl

private theorem aux1021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1021 ↔ ordFull t B {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1021 (by decide)]
  rfl

private theorem aux1022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1022 ↔ endFull t B A {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1022 (by decide)]
  rfl

private theorem aux1029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1029 ↔ ordFull t A {3,5,6} {0,2,4} 1 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1029 (by decide)]
  rfl

private theorem aux1030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1030 ↔ ordFull t B {3,5,6} {0,2,4} 1 0 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1030 (by decide)]
  rfl

private theorem aux1031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1031 ↔ ordFull t A {1,3,5} {2,4,6} 0 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1031 (by decide)]
  rfl

private theorem aux1032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1032 ↔ ordFull t A {1,3,5} {2,4,6} 0 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1032 (by decide)]
  rfl

private theorem aux1033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1033 ↔ endFull t A B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1033 (by decide)]
  rfl

private theorem aux1034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1034 ↔ endC1 t B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1034 (by decide)]
  rfl

private theorem aux1035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1035 ↔ endC2 t A B {1,3,5} {2,4,6} 0 6 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1035 (by decide)]
  rfl

private theorem aux1036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1036 ↔ endC2 t A B {1,3,5} {2,4,6} 0 6 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1036 (by decide)]
  rfl

private theorem aux1037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1037 ↔ endC2 t A B {1,3,5} {2,4,6} 0 6 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1037 (by decide)]
  rfl

private theorem aux1038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1038 ↔ False := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1038 (by decide)]
  rfl

private theorem aux1039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1039 ↔ endC3b t A B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1039 (by decide)]
  rfl

private theorem aux1040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1040 ↔ ordFull t B {1,3,5} {2,4,6} 0 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1040 (by decide)]
  rfl

private theorem aux1041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1041 ↔ ordFull t B {1,3,5} {2,4,6} 0 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1041 (by decide)]
  rfl

private theorem aux1042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1042 ↔ endFull t B A {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1042 (by decide)]
  rfl

private theorem aux1043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1043 ↔ endC1 t A {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1043 (by decide)]
  rfl

private theorem aux1044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1044 ↔ endC2 t B A {1,3,5} {2,4,6} 0 6 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1044 (by decide)]
  rfl

private theorem aux1045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1045 ↔ endC2 t B A {1,3,5} {2,4,6} 0 6 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1045 (by decide)]
  rfl

private theorem aux1046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1046 ↔ endC2 t B A {1,3,5} {2,4,6} 0 6 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1046 (by decide)]
  rfl

private theorem aux1047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1047 ↔ False := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1047 (by decide)]
  rfl

private theorem aux1048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1048 ↔ endC3b t B A {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1048 (by decide)]
  rfl

private theorem aux1049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1049 ↔ ordFull t A {2,4,6} {1,3,5} 0 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1049 (by decide)]
  rfl

private theorem aux1050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1050 ↔ ordFull t A {2,4,6} {1,3,5} 0 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1050 (by decide)]
  rfl

private theorem aux1051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1051 ↔ endFull t A B {2,4,6} {1,3,5} 0 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1051 (by decide)]
  rfl

private theorem aux1052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1052 ↔ endC1 t B {2,4,6} {1,3,5} 0 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1052 (by decide)]
  rfl

private theorem aux1053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1053 ↔ endC2 t A B {2,4,6} {1,3,5} 0 5 2 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1053 (by decide)]
  rfl

private theorem aux1054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1054 ↔ endC2 t A B {2,4,6} {1,3,5} 0 5 4 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1054 (by decide)]
  rfl

private theorem aux1055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1055 ↔ endC2 t A B {2,4,6} {1,3,5} 0 5 6 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1055 (by decide)]
  rfl

private theorem aux1056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1056 ↔ False := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1056 (by decide)]
  rfl

private theorem aux1057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1057 ↔ endC3b t A B {2,4,6} {1,3,5} 0 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1057 (by decide)]
  rfl

private theorem aux1058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1058 ↔ ordFull t B {2,4,6} {1,3,5} 0 1 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1058 (by decide)]
  rfl

private theorem aux1059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1059 ↔ ordFull t B {2,4,6} {1,3,5} 0 3 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1059 (by decide)]
  rfl

private theorem aux1060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1060 ↔ endFull t B A {2,4,6} {1,3,5} 0 5 := by
  unfold v Attach104100.val Selector.valuation
  rw [Membership.selector 1060 (by decide)]
  rfl

private theorem c36073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 8 9 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 1 → ¬ v t A B 823 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 8 9 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux823.mpr h3)

private theorem c36075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.paint ⟨2,4,5,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux823.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 84 85 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux823.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 64 65 [0, 1, 2, 0, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux823.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c36080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 83 84 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux823.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 63 64 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux823.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c36082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux823.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 7 8 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨2,4,5,6⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux824.mp p).1)

private theorem c36085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 824 → ¬ v t A B 132 → ¬ v t A B 135 → ¬ v t A B 138 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 131) h.agree checked matched outB
    (RawIndex.armRaw 11 68) (fun q => TradeIndex.armTest ⟨2,4,5,6⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [132, 135, 138] (by decide +kernel) (aux824.mp p).2

private theorem c36086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 825 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,4,5,6⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux825.mp p).1)

private theorem c36087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 825 → ¬ v t A B 132 → ¬ v t A B 136 → ¬ v t A B 139 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 131) h.agree checked matched outB
    (RawIndex.armRaw 11 80) (fun q => TradeIndex.armTest ⟨2,4,5,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [132, 136, 139] (by decide +kernel) (aux825.mp p).2

private theorem c36088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 824 → ¬ v t A B 825 → ¬ v t A B 132 → False := by
  intro p n0 n1 nb
  rcases (aux823.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 0 132 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux824.mpr hp)
  · exact n1 (aux825.mpr hq)

private theorem c36089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 826 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux826.mpr h3)

private theorem c36090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 8 9 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux826.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 74 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 73 74 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux826.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c36093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 28 29 [0, 0, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux826.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c36096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 63 64 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux826.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c36097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux826.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 133 → ¬ v t A B 140 → ¬ v t A B 134 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 1 133 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 8 140 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 2 134 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 133 → ¬ v t A B 140 → ¬ v t A B 132 → ¬ v t A B 829 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 1 133 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 8 140 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 132 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux829.mpr h3)

private theorem c36106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 2 134 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.paint ⟨2,4,5,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux829.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 216 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 84 216 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux829.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 196 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 64 196 [0, 1, 2, 0, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux829.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c36111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 215 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 83 215 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux829.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 195 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 63 195 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux829.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c36113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 15 147 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux829.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 7 139 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨2,4,5,6⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux830.mp p).1)

private theorem c36117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 831 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 6 138 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,4,5,6⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux831.mp p).1)

private theorem c36119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 830 → ¬ v t A B 831 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux829.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux830.mpr hp)
  · exact n1 (aux831.mpr hq)

private theorem c36120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 133 → ¬ v t A B 134 → ¬ v t A B 136 → ¬ v t A B 832 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 1 133 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 2 134 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 4 136 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux832.mpr h3)

private theorem c36121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 8 140 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux832.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 205 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 73 205 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux832.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c36124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 160 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 28 160 [0, 0, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux832.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c36127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 195 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 63 195 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux832.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c36128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 15 147 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux832.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 7 139 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,6,2,4⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux833.mp p).1)

private theorem c36132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 834 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 5 137 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.armFace ⟨5,6,2,4⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux834.mp p).1)

private theorem c36134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 833 → ¬ v t A B 834 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux832.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux833.mpr hp)
  · exact n1 (aux834.mpr hq)

private theorem c36135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 5 6 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 835 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,5,4⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 5 6 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,5,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux835.mpr h3)

private theorem c36137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨2,6,5,4⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux835.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 91 92 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux835.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 25 26 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,5,4⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux835.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c36142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 88 89 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux835.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 21 22 [0, 0, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨2,6,5,4⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux835.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 7 8 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨2,6,5,4⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux836.mp p).1)

private theorem c36148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.armFace ⟨2,6,5,4⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux837.mp p).1)

private theorem c36150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 836 → ¬ v t A B 837 → ¬ v t A B 132 → False := by
  intro p n0 n1 nb
  rcases (aux835.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 0 132 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux836.mpr hp)
  · exact n1 (aux837.mpr hq)

private theorem c36151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 838 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux838.mpr h3)

private theorem c36152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 5 6 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨5,4,2,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux838.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 70 71 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux838.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c36158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 68 69 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,6⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux838.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c36166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 135 → ¬ v t A B 137 → ¬ v t A B 138 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 3 135 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 5 137 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 6 138 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 135 → ¬ v t A B 137 → ¬ v t A B 132 → ¬ v t A B 841 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,5,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 3 135 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 5 137 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,5,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 132 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux841.mpr h3)

private theorem c36168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 6 138 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨2,6,5,4⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux841.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 223 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 91 223 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux841.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 25 157 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,5,4⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux841.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c36173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 220 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 88 220 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux841.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 21 153 [0, 0, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨2,6,5,4⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux841.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 7 139 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨2,6,5,4⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux842.mp p).1)

private theorem c36179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 2 134 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.armFace ⟨2,6,5,4⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux843.mp p).1)

private theorem c36181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 842 → ¬ v t A B 843 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux841.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux842.mpr hp)
  · exact n1 (aux843.mpr hq)

private theorem c36182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 135 → ¬ v t A B 138 → ¬ v t A B 136 → ¬ v t A B 844 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 3 135 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 6 138 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 4 136 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux844.mpr h3)

private theorem c36185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 202 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 70 202 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux844.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c36187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 3 135 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.paint ⟨5,4,2,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux844.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c36189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 200 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 68 200 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,6⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux844.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c36197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 11 → ¬ v t A B 109 → ¬ v t A B 14 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,1,3,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 108 109 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 11 → ¬ v t A B 109 → ¬ v t A B 1 → ¬ v t A B 847 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,1,5,3⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,5,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 108 109 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,5,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨0,1,5,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux847.mpr h3)

private theorem c36199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.paint ⟨0,1,5,3⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux847.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 25 26 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨0,1,5,3⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux847.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c36205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 17 18 [0, 0, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨0,1,5,3⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux847.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c36206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 12 13 [0, 0, 1, 2, 1, 2, 3] (TradeIndex.paint ⟨0,1,5,3⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux847.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c36213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 11 → ¬ v t A B 14 → ¬ v t A B 81 → ¬ v t A B 850 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,3,0,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨5,3,0,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨5,3,0,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 80 81 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨5,3,0,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux850.mpr h3)

private theorem c36217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 110 111 [0, 1, 2, 3, 2, 3, 4] (TradeIndex.paint ⟨5,3,0,1⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux850.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c36220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 17 18 [0, 0, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨5,3,0,1⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux850.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c36221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 12 13 [0, 0, 1, 2, 1, 2, 3] (TradeIndex.paint ⟨5,3,0,1⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux850.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c36228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 142 → ¬ v t A B 240 → ¬ v t A B 145 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 10 142 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 108 240 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 13 145 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 142 → ¬ v t A B 240 → ¬ v t A B 132 → ¬ v t A B 853 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,1,5,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 10 142 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,5,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 108 240 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,5,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 132 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨0,1,5,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux853.mpr h3)

private theorem c36230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 853 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 13 145 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.paint ⟨0,1,5,3⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux853.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 853 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 25 157 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨0,1,5,3⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux853.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c36244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 142 → ¬ v t A B 145 → ¬ v t A B 212 → ¬ v t A B 856 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,3,0,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 10 142 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨5,3,0,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 13 145 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨5,3,0,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 80 212 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨5,3,0,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux856.mpr h3)

private theorem c36248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 242 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 110 242 [0, 1, 2, 3, 2, 3, 4] (TradeIndex.paint ⟨5,3,0,1⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux856.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c36251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 149 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 17 149 [0, 0, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨5,3,0,1⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux856.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c36252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 12 144 [0, 0, 1, 2, 1, 2, 3] (TradeIndex.paint ⟨5,3,0,1⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux856.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c36259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 12 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 109 110 [0, 1, 2, 3, 2, 3, 3] (TradeIndex.face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c36261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 143 → ¬ v t A B 241 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 109 241 [0, 1, 2, 3, 2, 3, 3] (TradeIndex.face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 11 143 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c36263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 32 → ¬ v t A B 46 → ¬ v t A B 33 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 31 32 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 45 46 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 32 33 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 32 → ¬ v t A B 46 → ¬ v t A B 31 → ¬ v t A B 859 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 31 32 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 45 46 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux859.mpr h3)

private theorem c36266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 84 85 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux859.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 83 84 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux859.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 32 → ¬ v t A B 33 → ¬ v t A B 43 → ¬ v t A B 862 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 31 32 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 32 33 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 42 43 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux862.mpr h3)

private theorem c36280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 45 46 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux862.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 103 104 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux862.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c36286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 78 79 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux862.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c36294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 163 → ¬ v t A B 177 → ¬ v t A B 164 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 31 163 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 45 177 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 32 164 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 163 → ¬ v t A B 177 → ¬ v t A B 162 → ¬ v t A B 865 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 31 163 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 45 177 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 30 162 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux865.mpr h3)

private theorem c36296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 32 164 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,6,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux865.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 216 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 84 216 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux865.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 39 171 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux865.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c36301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 215 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 83 215 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux865.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 175 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 43 175 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux866.mp p).1)

private theorem c36307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 867 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 41 173 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux867.mp p).1)

private theorem c36309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 866 → ¬ v t A B 867 → ¬ v t A B 31 → False := by
  intro p n0 n1 nb
  rcases (aux865.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux866.mpr hp)
  · exact n1 (aux867.mpr hq)

private theorem c36310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 163 → ¬ v t A B 164 → ¬ v t A B 174 → ¬ v t A B 868 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 31 163 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 32 164 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 42 174 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux868.mpr h3)

private theorem c36313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 868 → ¬ v t A B 235 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 103 235 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux868.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c36316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 868 → ¬ v t A B 215 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 83 215 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux868.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 868 → ¬ v t A B 210 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 78 210 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux868.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c36325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 34 → ¬ v t A B 87 → ¬ v t A B 35 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 33 34 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 86 87 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 34 35 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 34 → ¬ v t A B 87 → ¬ v t A B 31 → ¬ v t A B 871 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,4⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 33 34 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 86 87 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,6,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux871.mpr h3)

private theorem c36328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 52 53 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c36330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 39 40 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c36332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 51 52 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c36333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 48 49 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 34 → ¬ v t A B 35 → ¬ v t A B 81 → ¬ v t A B 874 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,0,2⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 33 34 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 34 35 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face ⟨6,4,0,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 80 81 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux874.mpr h3)

private theorem c36342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 86 87 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.paint ⟨6,4,0,2⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 92 93 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c36346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 33 34 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨6,4,0,2⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c36348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 48 49 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 37 38 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c36356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 165 → ¬ v t A B 218 → ¬ v t A B 166 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 33 165 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 86 218 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 34 166 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 165 → ¬ v t A B 218 → ¬ v t A B 162 → ¬ v t A B 877 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 33 165 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 86 218 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,6,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 30 162 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux877.mpr h3)

private theorem c36359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 52 184 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c36363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 51 183 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c36365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 37 169 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨0,2,6,4⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c36367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 213 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 81 213 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux878.mp p).1)

private theorem c36369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 208 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 76 208 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux879.mp p).1)

private theorem c36371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 31 → False := by
  intro p n0 n1 nb
  rcases (aux877.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux878.mpr hp)
  · exact n1 (aux879.mpr hq)

private theorem c36372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 165 → ¬ v t A B 166 → ¬ v t A B 212 → ¬ v t A B 880 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,0,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 33 165 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 34 166 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face ⟨6,4,0,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 80 212 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux880.mpr h3)

private theorem c36373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 218 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 86 218 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.paint ⟨6,4,0,2⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 224 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 92 224 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c36380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 37 169 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c36387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 36 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 89 90 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 35 36 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c36389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 167 → ¬ v t A B 221 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 89 221 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 35 167 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c36391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 41 → ¬ v t A B 45 → ¬ v t A B 42 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 44 45 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 41 → ¬ v t A B 45 → ¬ v t A B 31 → ¬ v t A B 883 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 44 45 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux883.mpr h3)

private theorem c36393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux883.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux884.mp p).1)

private theorem c36404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 885 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 32 33 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux885.mp p).1)

private theorem c36406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 884 → ¬ v t A B 885 → ¬ v t A B 162 → False := by
  intro p n0 n1 nb
  rcases (aux883.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 30 162 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux884.mpr hp)
  · exact n1 (aux885.mpr hq)

private theorem c36407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 41 → ¬ v t A B 42 → ¬ v t A B 43 → ¬ v t A B 886 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 42 43 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux886.mpr h3)

private theorem c36408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 44 45 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.paint ⟨6,3,1,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 102 103 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c36414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 96 97 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c36422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 172 → ¬ v t A B 176 → ¬ v t A B 173 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 40 172 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 44 176 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 41 173 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 172 → ¬ v t A B 176 → ¬ v t A B 162 → ¬ v t A B 889 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 40 172 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 44 176 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 30 162 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux889.mpr h3)

private theorem c36425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 239 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 107 239 [0, 1, 2, 3, 2, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux889.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 238 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 106 238 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux889.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 175 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 43 175 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux890.mp p).1)

private theorem c36435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 32 164 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux891.mp p).1)

private theorem c36437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 31 → False := by
  intro p n0 n1 nb
  rcases (aux889.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux890.mpr hp)
  · exact n1 (aux891.mpr hq)

private theorem c36438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 172 → ¬ v t A B 173 → ¬ v t A B 174 → ¬ v t A B 892 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 40 172 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 41 173 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 42 174 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux892.mpr h3)

private theorem c36441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 234 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 102 234 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux892.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c36445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 228 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 96 228 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux892.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c36453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 61 → ¬ v t A B 106 → ¬ v t A B 63 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 60 61 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 105 106 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 62 63 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 61 → ¬ v t A B 106 → ¬ v t A B 1 → ¬ v t A B 895 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,5,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 60 61 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,5,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 105 106 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,5,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨0,3,5,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux895.mpr h3)

private theorem c36455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 62 63 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.paint ⟨0,3,5,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 72 73 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨0,3,5,1⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c36460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 66 67 [0, 1, 2, 0, 3, 1, 3] (TradeIndex.paint ⟨0,3,5,1⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c36469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 61 → ¬ v t A B 63 → ¬ v t A B 81 → ¬ v t A B 898 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,1,0,3⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 60 61 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨5,1,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 62 63 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.face ⟨5,1,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 80 81 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨5,1,0,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux898.mpr h3)

private theorem c36471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 117 118 [0, 1, 2, 3, 4, 1, 4] (TradeIndex.paint ⟨5,1,0,3⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux898.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c36472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 115 116 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨5,1,0,3⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux898.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c36473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 107 108 [0, 1, 2, 3, 2, 1, 4] (TradeIndex.paint ⟨5,1,0,3⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux898.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c36475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 66 67 [0, 1, 2, 0, 3, 1, 3] (TradeIndex.paint ⟨5,1,0,3⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux898.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c36479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 108 109 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.armFace ⟨5,1,0,3⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux899.mp p).1)

private theorem c36481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 82 83 [0, 1, 2, 1, 2, 3, 2] (TradeIndex.armFace ⟨5,1,0,3⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux900.mp p).1)

private theorem c36483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 899 → ¬ v t A B 900 → ¬ v t A B 212 → False := by
  intro p n0 n1 nb
  rcases (aux898.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 80 212 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨5,1,0,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux900.mpr hp)
  · exact n0 (aux899.mpr hq)

private theorem c36484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 192 → ¬ v t A B 237 → ¬ v t A B 194 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 60 192 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 105 237 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 62 194 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 192 → ¬ v t A B 237 → ¬ v t A B 132 → ¬ v t A B 901 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,5,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 60 192 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,5,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 105 237 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,5,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 132 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨0,3,5,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux901.mpr h3)

private theorem c36486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 194 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 62 194 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.paint ⟨0,3,5,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 193 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 61 193 [0, 1, 2, 0, 2, 1, 3] (TradeIndex.paint ⟨0,3,5,1⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c36500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 192 → ¬ v t A B 194 → ¬ v t A B 212 → ¬ v t A B 904 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,1,0,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 60 192 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨5,1,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 62 194 [0, 1, 2, 0, 2, 3, 2] (TradeIndex.face ⟨5,1,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 80 212 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨5,1,0,3⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux904.mpr h3)

private theorem c36503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 115 247 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨5,1,0,3⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux904.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c36508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 193 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 61 193 [0, 1, 2, 0, 2, 1, 3] (TradeIndex.paint ⟨5,1,0,3⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux904.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c36515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 76 → ¬ v t A B 86 → ¬ v t A B 77 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 75 76 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 85 86 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 76 77 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 76 → ¬ v t A B 86 → ¬ v t A B 31 → ¬ v t A B 907 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,4,6,2⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 75 76 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 85 86 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux907.mpr h3)

private theorem c36517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 76 77 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.paint ⟨0,4,6,2⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux907.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 76 → ¬ v t A B 77 → ¬ v t A B 81 → ¬ v t A B 910 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,4⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 75 76 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 76 77 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face ⟨6,2,0,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 80 81 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux910.mpr h3)

private theorem c36532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 85 86 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 119 120 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c36534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 115 116 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c36535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 91 92 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c36537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 98 99 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c36539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 77 78 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c36546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 207 → ¬ v t A B 217 → ¬ v t A B 208 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 75 207 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 85 217 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 76 208 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c36562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 207 → ¬ v t A B 208 → ¬ v t A B 212 → ¬ v t A B 916 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 75 207 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 76 208 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face ⟨6,2,0,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 80 212 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux916.mpr h3)

private theorem c36563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 217 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 85 217 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 115 247 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c36566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 223 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 91 223 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c36570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 209 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 77 209 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c36577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,3} {2,4,6} 5 2 4 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c36578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 132 → ¬ v t A B 138 → ¬ v t A B 134 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    131 0 6 2 {0,1,3} {2,4,6} 5 2 4 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c36579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 1 → ¬ v t A B 63 → ¬ v t A B 14 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 62 13 {2,4,6} {0,1,3} 5 0 1 3
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 1, 3, 1] rfl (by decide +kernel))

private theorem c36580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 132 → ¬ v t A B 194 → ¬ v t A B 145 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    131 0 62 13 {2,4,6} {0,1,3} 5 0 1 3
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 1, 3, 1] rfl (by decide +kernel))

private theorem c36582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 136 → ¬ v t A B 140 → ¬ v t A B 137 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    131 4 8 5 {0,1,3} {4,5,6} 2 5 4 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 3] rfl (by decide +kernel))

private theorem c36583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 31 → ¬ v t A B 42 → ¬ v t A B 33 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 30 41 32 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c36584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 162 → ¬ v t A B 173 → ¬ v t A B 164 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    131 30 41 32 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c36585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 31 → ¬ v t A B 77 → ¬ v t A B 35 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 30 76 34 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c36586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 162 → ¬ v t A B 208 → ¬ v t A B 166 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    131 30 76 34 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c36587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 43 → ¬ v t A B 46 → ¬ v t A B 45 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 42 45 44 {0,2,4} {3,5,6} 1 6 3 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 2] rfl (by decide +kernel))

private theorem c36589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 81 → ¬ v t A B 87 → ¬ v t A B 86 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 80 86 85 {1,3,5} {2,4,6} 0 6 2 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 2, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 2] rfl (by decide +kernel))

private theorem c36590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 212 → ¬ v t A B 218 → ¬ v t A B 217 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    131 80 86 85 {1,3,5} {2,4,6} 0 6 2 4
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 2, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 2] rfl (by decide +kernel))

private theorem c36591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 81 → ¬ v t A B 109 → ¬ v t A B 106 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 80 108 105 {2,4,6} {1,3,5} 0 5 1 3
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 2, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 2, 1, 2] rfl (by decide +kernel))

private theorem c36592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 212 → ¬ v t A B 240 → ¬ v t A B 237 → False := by
  unfold v Attach104100.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    131 80 108 105 {2,4,6} {1,3,5} 0 5 1 3
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 2, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 2, 1, 2] rfl (by decide +kernel))

private theorem c36593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := (aux919.mp p).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 7 8 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux926.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 82 83 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 63 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 62 63 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 13 14 (by decide) rfl [0, 0, 1, 2, 1, 3, 1] rfl {0,1} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := ((aux927.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 82 83 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux927.mp p).2.1 0 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 1, 2, 3, 4] rfl {1,3} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 63 → False := by
  intro p deny
  have mem := ((aux927.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 62 63 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := ((aux927.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 13 14 (by decide) rfl [0, 0, 1, 2, 1, 3, 1] rfl {0,1} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → v t A B 2 → ¬ v t A B 112 → False := by
  intro p hd deny
  have htr : triple t A {0,1,3} (({2,4,6} : Finset V).erase 6) {5,6} := by
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
        show ({5,6} : Finset V) = {5,6} by decide]
    exact (litTriple (t := t) (A := A) (B := B) false 1 2 (by decide) rfl [0, 0, 1, 0, 1, 2, 2] rfl {0,1,3} {2,4} {5,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) false 111 112 (by decide) rfl [0, 1, 2, 3, 2, 4, 2] rfl {2,4,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux927.mp p).2.2 htr))

private theorem c36637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 1 → ¬ v t A B 919 → ¬ v t A B 926 → ¬ v t A B 927 → ¬ v t A B 8 → False := by
  intro p na919 na926 na927 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 7 8 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104100 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na919 (aux919.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na926 (aux926.mpr hand)
    · exact na927 (aux927.mpr hand)

private theorem c36638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 1 → ¬ v t A B 919 → ¬ v t A B 926 → ¬ v t A B 927 → ¬ v t A B 7 → False := by
  intro p na919 na926 na927 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104100 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na919 (aux919.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na926 (aux926.mpr hand)
    · exact na927 (aux927.mpr hand)

private theorem c36640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 139 → False := by
  intro p deny
  have mem := (aux928.mp p).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 7 139 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := (aux935.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 138 (by decide) rfl [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 214 → False := by
  intro p deny
  have mem := ((aux935.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 82 214 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 223 → False := by
  intro p deny
  have mem := ((aux935.mp p).2.1 0 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide,
      show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 91 223 (by decide) rfl [0, 1, 2, 1, 3, 4, 2] rfl {1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := ((aux935.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 62 194 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 145 → False := by
  intro p deny
  have mem := ((aux935.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 13 145 (by decide) rfl [0, 0, 1, 2, 1, 3, 1] rfl {0,1} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := (aux936.mp p).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 2 134 (by decide) rfl [0, 0, 1, 0, 1, 2, 3] rfl {0,1,3} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 214 → False := by
  intro p deny
  have mem := ((aux936.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 82 214 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 216 → False := by
  intro p deny
  have mem := ((aux936.mp p).2.1 0 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 84 216 (by decide) rfl [0, 1, 2, 1, 2, 3, 4] rfl {1,3} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := ((aux936.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 62 194 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 145 → False := by
  intro p deny
  have mem := ((aux936.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 13 145 (by decide) rfl [0, 0, 1, 2, 1, 3, 1] rfl {0,1} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → v t A B 133 → ¬ v t A B 243 → False := by
  intro p hd deny
  have htr : triple t B {0,1,3} (({2,4,6} : Finset V).erase 6) {5,6} := by
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
        show ({5,6} : Finset V) = {5,6} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 1 133 (by decide) rfl [0, 0, 1, 0, 1, 2, 2] rfl {0,1,3} {2,4} {5,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 111 243 (by decide) rfl [0, 1, 2, 3, 2, 4, 2] rfl {2,4,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux936.mp p).2.2 htr))

private theorem c36684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 132 → ¬ v t A B 928 → ¬ v t A B 935 → ¬ v t A B 936 → ¬ v t A B 139 → False := by
  intro p na928 na935 na936 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 132 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 7 139 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104100 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na928 (aux928.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na935 (aux935.mpr hand)
    · exact na936 (aux936.mpr hand)

private theorem c36685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 132 → ¬ v t A B 928 → ¬ v t A B 935 → ¬ v t A B 936 → ¬ v t A B 138 → False := by
  intro p na928 na935 na936 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 132 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 6 138 (by decide) rfl [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104100 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na928 (aux928.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na935 (aux935.mpr hand)
    · exact na936 (aux936.mpr hand)

private theorem c36686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 132 → ¬ v t A B 928 → ¬ v t A B 935 → ¬ v t A B 936 → ¬ v t A B 134 → False := by
  intro p na928 na935 na936 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 132 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 2 134 (by decide) rfl [0, 0, 1, 0, 1, 2, 3] rfl {0,1,3} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104100 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na928 (aux928.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na935 (aux935.mpr hand)
    · exact na936 (aux936.mpr hand)

private theorem c36687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := (aux937.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 82 83 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 7 8 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux945.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 7 8 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux945.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux945.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 1 → ¬ v t A B 937 → ¬ v t A B 944 → ¬ v t A B 945 → ¬ v t A B 83 → False := by
  intro p na937 na944 na945 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 82 83 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 5 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 104100 5 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na937 (aux937.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 5 j ≠ true → j = 1 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na944 (aux944.mpr hand)
    · exact na945 (aux945.mpr hand)

private theorem c36734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 214 → False := by
  intro p deny
  have mem := (aux946.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 82 214 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := (aux953.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 62 194 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 139 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 7 139 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 138 (by decide) rfl [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 2 134 (by decide) rfl [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 139 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 7 139 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 138 (by decide) rfl [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := ((aux954.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 2 134 (by decide) rfl [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 132 → ¬ v t A B 946 → ¬ v t A B 953 → ¬ v t A B 954 → ¬ v t A B 214 → False := by
  intro p na946 na953 na954 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 132 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 82 214 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 5 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 104100 5 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na946 (aux946.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 5 j ≠ true → j = 1 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na953 (aux953.mpr hand)
    · exact na954 (aux954.mpr hand)

private theorem c36779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 132 → ¬ v t A B 946 → ¬ v t A B 953 → ¬ v t A B 954 → ¬ v t A B 194 → False := by
  intro p na946 na953 na954 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 132 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 62 194 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 5 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 104100 5 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na946 (aux946.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 5 j ≠ true → j = 1 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na953 (aux953.mpr hand)
    · exact na954 (aux954.mpr hand)

private theorem c36784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 70 → False := by
  intro p deny
  have mem := ((aux955.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 69 70 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux955.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 23 24 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 956 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := (aux956.mp p).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 7 8 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 957 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := aux957.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({4,5,6} : Finset V).erase 5) = {2,4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 0 132 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 958 → ¬ v t A B 132 → ¬ v t A B 212 → ¬ v t A B 214 → False := by
  intro p
  have hw := (aux958.mp p).2.2
  rw [show insert (2 : V) (({4,5,6} : Finset V).erase 5) = Joint.decode 84 by decide,
      show ({0,1,3} : Finset V).erase 0 = Joint.decode 10 by decide,
      show ({5} : Finset V) = Joint.decode 32 by decide] at hw
  exact RawIndex.positive_of_raw (off := 131) h.agree checked matched outB
    (RawIndex.endC2Raw 84 10 32)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 32).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [132, 212, 214] (by decide +kernel) hw

private theorem c36795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 70 → False := by
  intro p deny
  have mem := (aux959.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 69 70 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 960 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := (aux960.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 23 24 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 70 → False := by
  intro p; exact (aux961.mp p).elim

private theorem c36810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 962 → ¬ v t A B 70 → False := by
  intro p deny
  have mem := ((aux962.mp p).1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 69 70 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 956 → ¬ v t A B 957 → ¬ v t A B 958 → ¬ v t A B 959 → ¬ v t A B 960 → ¬ v t A B 961 → ¬ v t A B 962 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux956.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux957.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,3} : Finset V), d = 0 ∨ d = 1 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux958.mpr h2)
    · exact n2b (aux959.mpr h2)
    · exact n2c (aux960.mpr h2)
  · exact n3b (aux962.mpr h3)

private theorem c36820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 70 → False := by
  intro p deny
  have mem := ((aux963.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 69 70 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux963.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 23 24 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 5 → ¬ v t A B 955 → ¬ v t A B 956 → ¬ v t A B 963 → ¬ v t A B 9 → False := by
  intro p na955 na956 na963 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 4 5 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 8 9 (by decide) rfl [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104100 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104100 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na956 (aux956.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104100 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na955 (aux955.mpr hand)
    · exact na963 (aux963.mpr hand)

private theorem c36826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 5 → ¬ v t A B 955 → ¬ v t A B 956 → ¬ v t A B 963 → ¬ v t A B 8 → False := by
  intro p na955 na956 na963 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 4 5 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 7 8 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104100 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104100 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na956 (aux956.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104100 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na955 (aux955.mpr hand)
    · exact na963 (aux963.mpr hand)

private theorem c36831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := ((aux964.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 69 201 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := ((aux964.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 23 155 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 965 → ¬ v t A B 139 → False := by
  intro p deny
  have mem := (aux965.mp p).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 7 139 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 972 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := ((aux972.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 69 201 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 972 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := ((aux972.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 23 155 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 136 → ¬ v t A B 964 → ¬ v t A B 965 → ¬ v t A B 972 → ¬ v t A B 139 → False := by
  intro p na964 na965 na972 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 4 136 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 7 139 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104100 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104100 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na965 (aux965.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104100 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na964 (aux964.mpr hand)
    · exact na972 (aux972.mpr hand)

private theorem c36875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 90 → False := by
  intro p deny
  have mem := (aux973.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 89 90 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux973.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 8 9 (by decide) rfl [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux973.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 7 8 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := ((aux973.mp p).2.1 5 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 92 93 (by decide) rfl [0, 1, 2, 1, 3, 4, 3] rfl {4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux973.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 5 6 (by decide) rfl [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 5 → ¬ v t A B 973 → ¬ v t A B 90 → False := by
  intro p na973 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 4 5 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 89 90 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 104100 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na973 (aux973.mpr hand)

private theorem c36884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 5 → ¬ v t A B 973 → ¬ v t A B 70 → False := by
  intro p na973 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 4 5 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 69 70 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 104100 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na973 (aux973.mpr hand)

private theorem c36885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 5 → ¬ v t A B 973 → ¬ v t A B 24 → False := by
  intro p na973 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 4 5 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 23 24 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 104100 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na973 (aux973.mpr hand)

private theorem c36886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := (aux974.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 89 221 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := ((aux974.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 8 140 (by decide) rfl [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 139 → False := by
  intro p deny
  have mem := ((aux974.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 7 139 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 224 → False := by
  intro p deny
  have mem := ((aux974.mp p).2.1 5 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide,
      show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 92 224 (by decide) rfl [0, 1, 2, 1, 3, 4, 3] rfl {4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 137 → False := by
  intro p deny
  have mem := ((aux974.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 5 137 (by decide) rfl [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 136 → ¬ v t A B 974 → ¬ v t A B 221 → False := by
  intro p na974 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 4 136 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 89 221 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 104100 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na974 (aux974.mpr hand)

private theorem c36895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 136 → ¬ v t A B 974 → ¬ v t A B 201 → False := by
  intro p na974 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 4 136 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 69 201 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 104100 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na974 (aux974.mpr hand)

private theorem c36896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 136 → ¬ v t A B 974 → ¬ v t A B 155 → False := by
  intro p na974 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 4 136 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 23 155 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 104100 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 104100 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na974 (aux974.mpr hand)

private theorem c36897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 975 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := (aux975.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := aux976.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 42 174 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 977 → ¬ v t A B 143 → ¬ v t A B 174 → ¬ v t A B 241 → False := by
  intro p
  have hw := (aux977.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 131) h.agree checked matched outB
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [143, 174, 241] (by decide +kernel) hw

private theorem c36904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 978 → ¬ v t A B 174 → ¬ v t A B 231 → False := by
  intro p
  have hw := (aux978.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 2 = Joint.decode 17 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 131) h.agree checked matched outB
    (RawIndex.endC2Raw 104 17 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [174, 231] (by decide +kernel) hw

private theorem c36906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := (aux979.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 34 35 (by decide) rfl [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 35 → False := by
  intro p; exact (aux980.mp p).elim

private theorem c36920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 981 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := ((aux981.mp p).1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 34 35 (by decide) rfl [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 975 → ¬ v t A B 976 → ¬ v t A B 977 → ¬ v t A B 978 → ¬ v t A B 979 → ¬ v t A B 980 → ¬ v t A B 981 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux975.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux976.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux977.mpr h2)
    · exact n2b (aux978.mpr h2)
    · exact n2c (aux979.mpr h2)
  · exact n3b (aux981.mpr h3)

private theorem c36926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux982.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 81 82 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux982.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 76 77 (by decide) rfl [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := ((aux982.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 34 35 (by decide) rfl [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux983.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux983.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 81 82 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux983.mp p).2.1 0 (by decide)).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 1, 2, 3, 4] rfl {2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux983.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 76 77 (by decide) rfl [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := ((aux983.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 34 35 (by decide) rfl [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 31 → ¬ v t A B 975 → ¬ v t A B 982 → ¬ v t A B 983 → ¬ v t A B 44 → False := by
  intro p na975 na982 na983 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 30 31 (by decide) rfl [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104100 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na975 (aux975.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na982 (aux982.mpr hand)
    · exact na983 (aux983.mpr hand)

private theorem c36944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 984 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := (aux984.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 43 175 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := (aux991.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 41 173 (by decide) rfl [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 213 → False := by
  intro p deny
  have mem := ((aux991.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 81 213 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 239 → False := by
  intro p deny
  have mem := ((aux991.mp p).2.1 0 (by decide)).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 107 239 (by decide) rfl [0, 1, 2, 3, 2, 1, 4] rfl {2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 208 → False := by
  intro p deny
  have mem := ((aux991.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 76 208 (by decide) rfl [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 166 → False := by
  intro p deny
  have mem := ((aux991.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 34 166 (by decide) rfl [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 992 → ¬ v t A B 164 → False := by
  intro p deny
  have mem := (aux992.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 32 164 (by decide) rfl [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 992 → ¬ v t A B 213 → False := by
  intro p deny
  have mem := ((aux992.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 81 213 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 992 → ¬ v t A B 216 → False := by
  intro p deny
  have mem := ((aux992.mp p).2.1 0 (by decide)).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 84 216 (by decide) rfl [0, 1, 2, 1, 2, 3, 4] rfl {2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 992 → ¬ v t A B 208 → False := by
  intro p deny
  have mem := ((aux992.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 76 208 (by decide) rfl [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 992 → ¬ v t A B 166 → False := by
  intro p deny
  have mem := ((aux992.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 34 166 (by decide) rfl [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 162 → ¬ v t A B 984 → ¬ v t A B 991 → ¬ v t A B 992 → ¬ v t A B 175 → False := by
  intro p na984 na991 na992 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 30 162 (by decide) rfl [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 43 175 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104100 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na984 (aux984.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na991 (aux991.mpr hand)
    · exact na992 (aux992.mpr hand)

private theorem c36990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 162 → ¬ v t A B 984 → ¬ v t A B 991 → ¬ v t A B 992 → ¬ v t A B 164 → False := by
  intro p na984 na991 na992 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 30 162 (by decide) rfl [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 32 164 (by decide) rfl [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104100 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na984 (aux984.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na991 (aux991.mpr hand)
    · exact na992 (aux992.mpr hand)

private theorem c36991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 993 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := (aux993.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 81 82 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux1000.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 42 → False := by
  intro p deny
  have mem := ((aux1000.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 41 42 (by decide) rfl [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux1000.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1001 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux1001.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1001 → ¬ v t A B 42 → False := by
  intro p deny
  have mem := ((aux1001.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 41 42 (by decide) rfl [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1001 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux1001.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 31 → ¬ v t A B 993 → ¬ v t A B 1000 → ¬ v t A B 1001 → ¬ v t A B 82 → False := by
  intro p na993 na1000 na1001 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 30 31 (by decide) rfl [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 81 82 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104100 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na993 (aux993.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1000 (aux1000.mpr hand)
    · exact na1001 (aux1001.mpr hand)

private theorem c37038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1002 → ¬ v t A B 213 → False := by
  intro p deny
  have mem := (aux1002.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 81 213 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 43 175 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 41 173 (by decide) rfl [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 164 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 32 164 (by decide) rfl [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux1010.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 43 175 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := ((aux1010.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 41 173 (by decide) rfl [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 164 → False := by
  intro p deny
  have mem := ((aux1010.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 32 164 (by decide) rfl [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 162 → ¬ v t A B 1002 → ¬ v t A B 1009 → ¬ v t A B 1010 → ¬ v t A B 213 → False := by
  intro p na1002 na1009 na1010 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 30 162 (by decide) rfl [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 81 213 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104100 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1002 (aux1002.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1009 (aux1009.mpr hand)
    · exact na1010 (aux1010.mpr hand)

private theorem c37088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1011 → ¬ v t A B 100 → False := by
  intro p deny
  have mem := ((aux1011.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 99 100 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 100 → False := by
  intro p deny
  have mem := ((aux1012.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 99 100 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1013 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := (aux1013.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 43 → ¬ v t A B 1011 → ¬ v t A B 1012 → ¬ v t A B 1013 → ¬ v t A B 44 → False := by
  intro p na1011 na1012 na1013 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 42 43 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104100 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104100 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1013 (aux1013.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104100 1 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1011 (aux1011.mpr hand)
    · exact na1012 (aux1012.mpr hand)

private theorem c37135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1020 → ¬ v t A B 231 → False := by
  intro p deny
  have mem := ((aux1020.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 99 231 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1020 → ¬ v t A B 182 → False := by
  intro p deny
  have mem := ((aux1020.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 50 182 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1021 → ¬ v t A B 231 → False := by
  intro p deny
  have mem := ((aux1021.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 99 231 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1021 → ¬ v t A B 182 → False := by
  intro p deny
  have mem := ((aux1021.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 50 182 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1022 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := (aux1022.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 43 175 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 174 → ¬ v t A B 1020 → ¬ v t A B 1021 → ¬ v t A B 1022 → ¬ v t A B 175 → False := by
  intro p na1020 na1021 na1022 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 42 174 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 43 175 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104100 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104100 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1022 (aux1022.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104100 1 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1020 (aux1020.mpr hand)
    · exact na1021 (aux1021.mpr hand)

private theorem c37179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1029 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := (aux1029.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 109 110 (by decide) rfl [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1029 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := ((aux1029.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 45 46 (by decide) rfl [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1029 → ¬ v t A B 114 → False := by
  intro p deny
  have mem := ((aux1029.mp p).2.1 3 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 113 114 (by decide) rfl [0, 1, 2, 3, 2, 4, 4] rfl {5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1029 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := ((aux1029.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 44 45 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1029 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux1029.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1029 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := ((aux1029.mp p).2.1 6 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 110 111 (by decide) rfl [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 43 → ¬ v t A B 1029 → ¬ v t A B 110 → False := by
  intro p na1029 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 42 43 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 109 110 (by decide) rfl [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104100 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1029 (aux1029.mpr hand)

private theorem c37188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 43 → ¬ v t A B 1029 → ¬ v t A B 100 → False := by
  intro p na1029 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 42 43 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 99 100 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104100 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1029 (aux1029.mpr hand)

private theorem c37189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 43 → ¬ v t A B 1029 → ¬ v t A B 51 → False := by
  intro p na1029 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 42 43 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104100 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1029 (aux1029.mpr hand)

private theorem c37190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1030 → ¬ v t A B 241 → False := by
  intro p deny
  have mem := (aux1030.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 109 241 (by decide) rfl [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1030 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := ((aux1030.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 45 177 (by decide) rfl [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1030 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := ((aux1030.mp p).2.1 3 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 113 245 (by decide) rfl [0, 1, 2, 3, 2, 4, 4] rfl {5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1030 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := ((aux1030.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 44 176 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1030 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux1030.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 43 175 (by decide) rfl [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1030 → ¬ v t A B 242 → False := by
  intro p deny
  have mem := ((aux1030.mp p).2.1 6 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 110 242 (by decide) rfl [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 174 → ¬ v t A B 1030 → ¬ v t A B 241 → False := by
  intro p na1030 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 42 174 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 109 241 (by decide) rfl [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104100 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1030 (aux1030.mpr hand)

private theorem c37199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 174 → ¬ v t A B 1030 → ¬ v t A B 231 → False := by
  intro p na1030 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 42 174 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 99 231 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104100 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1030 (aux1030.mpr hand)

private theorem c37200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 174 → ¬ v t A B 1030 → ¬ v t A B 182 → False := by
  intro p na1030 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 42 174 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 50 182 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104100 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104100 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1030 (aux1030.mpr hand)

private theorem c37201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := (aux1031.mp p).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 109 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 108 109 (by decide) rfl [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 105 106 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 82 83 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := ((aux1031.mp p).2.1 5 (by decide)).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide,
      show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 92 93 (by decide) rfl [0, 1, 2, 1, 3, 4, 3] rfl {1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 109 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 108 109 (by decide) rfl [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 105 106 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 82 83 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 92 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 5 (by decide)).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide,
      show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 91 92 (by decide) rfl [0, 1, 2, 1, 3, 4, 2] rfl {1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1033 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := (aux1033.mp p).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 81 82 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1034 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := aux1034.mp p
  unfold endC1 at mem
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = {0,2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 30 162 (by decide) rfl [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1035 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := (aux1035.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 110 111 (by decide) rfl [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 1036 → ¬ v t A B 162 → ¬ v t A B 172 → ¬ v t A B 173 → False := by
  intro p
  have hw := (aux1036.mp p).2.2
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = Joint.decode 21 by decide,
      show ({1,3,5} : Finset V).erase 3 = Joint.decode 34 by decide,
      show ({6} : Finset V) = Joint.decode 64 by decide] at hw
  exact RawIndex.positive_of_raw (off := 131) h.agree checked matched outB
    (RawIndex.endC2Raw 21 34 64)
    (fun q => Joint.decode 21 ∈ q ∧ (∃ s ∈ q, Joint.decode 34 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 21).Nonempty ∧ (s ∩ Joint.decode 64).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [162, 172, 173] (by decide +kernel) hw

private theorem c37225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1037 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := (aux1037.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 1, 2, 3, 4] rfl {1,3} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1038 → ¬ v t A B 85 → False := by
  intro p; exact (aux1038.mp p).elim

private theorem c37239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1039 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux1039.mp p).1 5 (by decide)).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 1, 2, 3, 4] rfl {1,3} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1033 → ¬ v t A B 1034 → ¬ v t A B 1035 → ¬ v t A B 1036 → ¬ v t A B 1037 → ¬ v t A B 1038 → ¬ v t A B 1039 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1033.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1034.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,5} : Finset V), d = 1 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1035.mpr h2)
    · exact n2b (aux1036.mpr h2)
    · exact n2c (aux1037.mpr h2)
  · exact n3b (aux1039.mpr h3)

private theorem c37245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 81 → ¬ v t A B 1031 → ¬ v t A B 1032 → ¬ v t A B 1033 → ¬ v t A B 87 → False := by
  intro p na1031 na1032 na1033 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 0 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104100 0 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1033 (aux1033.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 0 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1031 (aux1031.mpr hand)
    · exact na1032 (aux1032.mpr hand)

private theorem c37247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 81 → ¬ v t A B 1031 → ¬ v t A B 1032 → ¬ v t A B 1033 → ¬ v t A B 82 → False := by
  intro p na1031 na1032 na1033 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 81 82 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 0 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104100 0 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1033 (aux1033.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 0 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1031 (aux1031.mpr hand)
    · exact na1032 (aux1032.mpr hand)

private theorem c37251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1040 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := ((aux1040.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 105 237 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1040 → ¬ v t A B 214 → False := by
  intro p deny
  have mem := ((aux1040.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 82 214 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1040 → ¬ v t A B 224 → False := by
  intro p deny
  have mem := ((aux1040.mp p).2.1 5 (by decide)).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide,
      show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 92 224 (by decide) rfl [0, 1, 2, 1, 3, 4, 3] rfl {1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1041 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := ((aux1041.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 105 237 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1041 → ¬ v t A B 214 → False := by
  intro p deny
  have mem := ((aux1041.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 82 214 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1042 → ¬ v t A B 213 → False := by
  intro p deny
  have mem := (aux1042.mp p).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 81 213 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1043 → ¬ v t A B 31 → False := by
  intro p deny
  have mem := aux1043.mp p
  unfold endC1 at mem
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = {0,2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 30 31 (by decide) rfl [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1044 → ¬ v t A B 242 → False := by
  intro p deny
  have mem := (aux1044.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 110 242 (by decide) rfl [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 1045 → ¬ v t A B 31 → ¬ v t A B 41 → ¬ v t A B 42 → False := by
  intro p
  have hw := (aux1045.mp p).2.2
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = Joint.decode 21 by decide,
      show ({1,3,5} : Finset V).erase 3 = Joint.decode 34 by decide,
      show ({6} : Finset V) = Joint.decode 64 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 21 34 64)
    (fun q => Joint.decode 21 ∈ q ∧ (∃ s ∈ q, Joint.decode 34 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 21).Nonempty ∧ (s ∩ Joint.decode 64).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [31, 41, 42] (by decide +kernel) hw

private theorem c37274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 1046 → ¬ v t A B 31 → ¬ v t A B 32 → ¬ v t A B 33 → False := by
  intro p
  have hw := (aux1046.mp p).2.2
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = Joint.decode 21 by decide,
      show ({1,3,5} : Finset V).erase 5 = Joint.decode 10 by decide,
      show ({6} : Finset V) = Joint.decode 64 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 21 10 64)
    (fun q => Joint.decode 21 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 21).Nonempty ∧ (s ∩ Joint.decode 64).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [31, 32, 33] (by decide +kernel) hw

private theorem c37275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1047 → ¬ v t A B 242 → False := by
  intro p; exact (aux1047.mp p).elim

private theorem c37282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1048 → ¬ v t A B 242 → False := by
  intro p deny
  have mem := ((aux1048.mp p).1 1 (by decide)).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide,
      show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 110 242 (by decide) rfl [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1042 → ¬ v t A B 1043 → ¬ v t A B 1044 → ¬ v t A B 1045 → ¬ v t A B 1046 → ¬ v t A B 1047 → ¬ v t A B 1048 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1042.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1043.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,5} : Finset V), d = 1 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1044.mpr h2)
    · exact n2b (aux1045.mpr h2)
    · exact n2c (aux1046.mpr h2)
  · exact n3b (aux1048.mpr h3)

private theorem c37294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 212 → ¬ v t A B 1040 → ¬ v t A B 1041 → ¬ v t A B 1042 → ¬ v t A B 213 → False := by
  intro p na1040 na1041 na1042 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 80 212 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 81 213 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 0 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104100 0 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1042 (aux1042.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104100 0 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1040 (aux1040.mpr hand)
    · exact na1041 (aux1041.mpr hand)

private theorem c37295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1049 → ¬ v t A B 109 → False := by
  intro p deny
  have mem := (aux1049.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 108 109 (by decide) rfl [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1049 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux1049.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1049 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux1049.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 85 86 (by decide) rfl [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1049 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux1049.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 81 82 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1049 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := ((aux1049.mp p).2.1 6 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 110 111 (by decide) rfl [0, 1, 2, 3, 2, 3, 4] rfl {2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux1050.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 105 106 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux1050.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux1050.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 85 86 (by decide) rfl [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux1050.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 81 82 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → v t A B 61 → ¬ v t A B 88 → False := by
  intro p hd deny
  have htr : triple t A {2,4,6} (({1,3,5} : Finset V).erase 3) {0,3} := by
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide,
        show ({0,3} : Finset V) = {0,3} by decide]
    exact (litTriple (t := t) (A := A) (B := B) false 60 61 (by decide) rfl [0, 1, 2, 0, 2, 1, 2] rfl {2,4,6} {1,5} {0,3} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) false 87 88 (by decide) rfl [0, 1, 2, 1, 3, 1, 4] rfl {1,3,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1050.mp p).2.2 htr))

private theorem c37311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1051 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := (aux1051.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 82 83 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1052 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := aux1052.mp p
  unfold endC1 at mem
  rw [show insert (0 : V) (({1,3,5} : Finset V).erase 5) = {0,1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 0 132 (by decide) rfl [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 1053 → ¬ v t A B 132 → ¬ v t A B 136 → ¬ v t A B 139 → False := by
  intro p
  have hw := (aux1053.mp p).2.2
  rw [show insert (0 : V) (({1,3,5} : Finset V).erase 5) = Joint.decode 11 by decide,
      show ({2,4,6} : Finset V).erase 2 = Joint.decode 80 by decide,
      show ({5} : Finset V) = Joint.decode 32 by decide] at hw
  exact RawIndex.positive_of_raw (off := 131) h.agree checked matched outB
    (RawIndex.endC2Raw 11 80 32)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 80 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 32).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [132, 136, 139] (by decide +kernel) hw

private theorem c37316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1054 → ¬ v t A B 92 → False := by
  intro p deny
  have mem := (aux1054.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide,
      show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 91 92 (by decide) rfl [0, 1, 2, 1, 3, 4, 2] rfl {2,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1055 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := (aux1055.mp p).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 1, 2, 3, 4] rfl {2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1056 → ¬ v t A B 85 → False := by
  intro p; exact (aux1056.mp p).elim

private theorem c37333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1057 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux1057.mp p).1 6 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 1, 2, 3, 4] rfl {2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1051 → ¬ v t A B 1052 → ¬ v t A B 1053 → ¬ v t A B 1054 → ¬ v t A B 1055 → ¬ v t A B 1056 → ¬ v t A B 1057 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1051.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1052.mpr h1)
  · have hcases : ∀ d ∈ ({2,4,6} : Finset V), d = 2 ∨ d = 4 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1053.mpr h2)
    · exact n2b (aux1054.mpr h2)
    · exact n2c (aux1055.mpr h2)
  · exact n3b (aux1057.mpr h3)

private theorem c37339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 81 → ¬ v t A B 1049 → ¬ v t A B 1050 → ¬ v t A B 1051 → ¬ v t A B 109 → False := by
  intro p na1049 na1050 na1051 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 108 109 (by decide) rfl [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 0 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104100 0 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1051 (aux1051.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 0 j ≠ true → j = 1 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1049 (aux1049.mpr hand)
    · exact na1050 (aux1050.mpr hand)

private theorem c37340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 81 → ¬ v t A B 1049 → ¬ v t A B 1050 → ¬ v t A B 1051 → ¬ v t A B 106 → False := by
  intro p na1049 na1050 na1051 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 105 106 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 0 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104100 0 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1051 (aux1051.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 0 j ≠ true → j = 1 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1049 (aux1049.mpr hand)
    · exact na1050 (aux1050.mpr hand)

private theorem c37341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 81 → ¬ v t A B 1049 → ¬ v t A B 1050 → ¬ v t A B 1051 → ¬ v t A B 83 → False := by
  intro p na1049 na1050 na1051 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 82 83 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 0 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104100 0 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1051 (aux1051.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 0 j ≠ true → j = 1 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1049 (aux1049.mpr hand)
    · exact na1050 (aux1050.mpr hand)

private theorem c37343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1058 → ¬ v t A B 218 → False := by
  intro p deny
  have mem := ((aux1058.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 86 218 (by decide) rfl [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1058 → ¬ v t A B 213 → False := by
  intro p deny
  have mem := ((aux1058.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 81 213 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1058 → ¬ v t A B 242 → False := by
  intro p deny
  have mem := ((aux1058.mp p).2.1 6 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 110 242 (by decide) rfl [0, 1, 2, 3, 2, 3, 4] rfl {2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1059 → ¬ v t A B 218 → False := by
  intro p deny
  have mem := ((aux1059.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 86 218 (by decide) rfl [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1059 → ¬ v t A B 217 → False := by
  intro p deny
  have mem := ((aux1059.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 85 217 (by decide) rfl [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1059 → ¬ v t A B 213 → False := by
  intro p deny
  have mem := ((aux1059.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 81 213 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1060 → ¬ v t A B 214 → False := by
  intro p deny
  have mem := (aux1060.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 82 214 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104100) : v t A B 212 → ¬ v t A B 1058 → ¬ v t A B 1059 → ¬ v t A B 1060 → ¬ v t A B 214 → False := by
  intro p na1058 na1059 na1060 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 80 212 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 82 214 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 0 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104100 0 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1060 (aux1060.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104100 0 j ≠ true → j = 1 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1058 (aux1058.mpr hand)
    · exact na1059 (aux1059.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104100 i j = true) : False := by
  have agree : Realizes G t 104100 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104100 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104100.unsat (v t A B) (show R104100.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 12 (by decide), no 13 (by decide)⟩⟩, ⟨⟨no 15 (by decide), no 17 (by decide)⟩, ⟨no 21 (by decide), no 23 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 25 (by decide), no 28 (by decide)⟩, ⟨no 30 (by decide), no 31 (by decide)⟩⟩, ⟨⟨no 32 (by decide), no 33 (by decide)⟩, ⟨no 34 (by decide), no 35 (by decide)⟩⟩⟩, ⟨⟨⟨no 37 (by decide), no 39 (by decide)⟩, ⟨no 40 (by decide), no 41 (by decide)⟩⟩, ⟨⟨no 42 (by decide), no 43 (by decide)⟩, ⟨no 44 (by decide), no 45 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 48 (by decide), no 50 (by decide)⟩, ⟨no 51 (by decide), no 52 (by decide)⟩⟩, ⟨⟨no 54 (by decide), no 60 (by decide)⟩, ⟨no 61 (by decide), no 62 (by decide)⟩⟩⟩, ⟨⟨⟨no 63 (by decide), no 64 (by decide)⟩, ⟨no 66 (by decide), no 68 (by decide)⟩⟩, ⟨⟨no 69 (by decide), no 70 (by decide)⟩, ⟨no 72 (by decide), no 73 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 75 (by decide), no 76 (by decide)⟩, ⟨no 77 (by decide), no 78 (by decide)⟩⟩, ⟨⟨no 80 (by decide), no 81 (by decide)⟩, ⟨no 82 (by decide), no 83 (by decide)⟩⟩⟩, ⟨⟨⟨no 84 (by decide), no 85 (by decide)⟩, ⟨no 86 (by decide), no 87 (by decide)⟩⟩, ⟨⟨no 88 (by decide), no 89 (by decide)⟩, ⟨no 91 (by decide), no 92 (by decide)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨no 96 (by decide), no 98 (by decide)⟩, ⟨no 99 (by decide), no 102 (by decide)⟩⟩, ⟨⟨no 103 (by decide), no 105 (by decide)⟩, ⟨no 106 (by decide), no 107 (by decide)⟩⟩⟩, ⟨⟨⟨no 108 (by decide), no 109 (by decide)⟩, ⟨no 110 (by decide), no 111 (by decide)⟩⟩, ⟨⟨no 113 (by decide), no 115 (by decide)⟩, ⟨no 117 (by decide), no 119 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨row613 h.agree (rest t A B), row614 h.agree (rest t A B)⟩, ⟨row615 h.agree (rest t A B), row616 h.agree (rest t A B)⟩⟩, ⟨⟨row617 h.agree (rest t A B), row618 h.agree (rest t A B)⟩, ⟨row620 h.agree (rest t A B), row626 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row631 h.agree (rest t A B), row632 h.agree (rest t A B)⟩, ⟨row644 h.agree (rest t A B), row718 h.agree (rest t A B)⟩⟩, ⟨⟨row719 h.agree (rest t A B), row720 h.agree (rest t A B)⟩, ⟨row722 h.agree (rest t A B), row724 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row731 h.agree (rest t A B), row732 h.agree (rest t A B)⟩, ⟨row742 h.agree (rest t A B), row834 h.agree (rest t A B)⟩⟩, ⟨⟨row835 h.agree (rest t A B), row836 h.agree (rest t A B)⟩, ⟨row839 h.agree (rest t A B), row840 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row841 h.agree (rest t A B), row842 h.agree (rest t A B)⟩, ⟨row843 h.agree (rest t A B), row844 h.agree (rest t A B)⟩⟩, ⟨⟨row845 h.agree (rest t A B), row846 h.agree (rest t A B)⟩, ⟨row850 h.agree (rest t A B), row852 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row872 h.agree (rest t A B), row874 h.agree (rest t A B)⟩, ⟨row897 h.agree (rest t A B), row898 h.agree (rest t A B)⟩⟩, ⟨⟨row1005 h.agree (rest t A B), row1006 h.agree (rest t A B)⟩, ⟨row1011 h.agree (rest t A B), row1012 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1013 h.agree (rest t A B), row1014 h.agree (rest t A B)⟩, ⟨row1020 h.agree (rest t A B), row1133 h.agree (rest t A B)⟩⟩, ⟨⟨row1134 h.agree (rest t A B), row1135 h.agree (rest t A B)⟩, ⟨row1136 h.agree (rest t A B), row1137 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1138 h.agree (rest t A B), row1141 h.agree (rest t A B)⟩, ⟨row1142 h.agree (rest t A B), row1150 h.agree (rest t A B)⟩⟩, ⟨⟨row1157 h.agree (rest t A B), row1158 h.agree (rest t A B)⟩, ⟨row1167 h.agree (rest t A B), row1168 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1178 h.agree (rest t A B), row1271 h.agree (rest t A B)⟩, ⟨row1272 h.agree (rest t A B), row1273 h.agree (rest t A B)⟩⟩, ⟨⟨row1274 h.agree (rest t A B), row1275 h.agree (rest t A B)⟩, ⟨row1276 h.agree (rest t A B), row1278 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1279 h.agree (rest t A B), row1280 h.agree (rest t A B)⟩, ⟨row1281 h.agree (rest t A B), row1282 h.agree (rest t A B)⟩⟩, ⟨⟨row1283 h.agree (rest t A B), row1284 h.agree (rest t A B)⟩, ⟨row1303 h.agree (rest t A B), row1304 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1308 h.agree (rest t A B), row1319 h.agree (rest t A B)⟩, ⟨row1320 h.agree (rest t A B), row1339 h.agree (rest t A B)⟩⟩, ⟨⟨row1340 h.agree (rest t A B), row1439 h.agree (rest t A B)⟩, ⟨row1440 h.agree (rest t A B), row1441 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1442 h.agree (rest t A B), row1443 h.agree (rest t A B)⟩, ⟨row1444 h.agree (rest t A B), row1449 h.agree (rest t A B)⟩⟩, ⟨⟨row1450 h.agree (rest t A B), row1456 h.agree (rest t A B)⟩, ⟨row1462 h.agree (rest t A B), row1486 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1573 h.agree (rest t A B), row1574 h.agree (rest t A B)⟩, ⟨row1575 h.agree (rest t A B), row1576 h.agree (rest t A B)⟩⟩, ⟨⟨row1577 h.agree (rest t A B), row1578 h.agree (rest t A B)⟩, ⟨row1579 h.agree (rest t A B), row1580 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1585 h.agree (rest t A B), row1603 h.agree (rest t A B)⟩, ⟨row1667 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1668 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1669 h.agree (rest t A B), row1670 h.agree (rest t A B)⟩, ⟨row1671 h.agree (rest t A B), row1672 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1673 h.agree (rest t A B), row1674 h.agree (rest t A B)⟩, ⟨row1678 h.agree (rest t A B), row1687 h.agree (rest t A B)⟩⟩, ⟨⟨row1688 h.agree (rest t A B), row1691 h.agree (rest t A B)⟩, ⟨row1692 h.agree (rest t A B), row1701 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1774 h.agree (rest t A B), row1775 h.agree (rest t A B)⟩, ⟨row1776 h.agree (rest t A B), row1779 h.agree (rest t A B)⟩⟩, ⟨⟨row1781 h.agree (rest t A B), row1782 h.agree (rest t A B)⟩, ⟨row1785 h.agree (rest t A B), row1786 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1801 h.agree (rest t A B), row1802 h.agree (rest t A B)⟩, ⟨row1804 h.agree (rest t A B), row1806 h.agree (rest t A B)⟩⟩, ⟨⟨row1817 h.agree (rest t A B), row1818 h.agree (rest t A B)⟩, ⟨row1835 h.agree (rest t A B), row1836 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1947 h.agree (rest t A B), row1948 h.agree (rest t A B)⟩, ⟨row1949 h.agree (rest t A B), row1950 h.agree (rest t A B)⟩⟩, ⟨⟨row1951 h.agree (rest t A B), row1952 h.agree (rest t A B)⟩, ⟨row1959 h.agree (rest t A B), row1960 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2061 h.agree (rest t A B), row2062 h.agree (rest t A B)⟩, ⟨row2065 h.agree (rest t A B), row2066 h.agree (rest t A B)⟩⟩, ⟨⟨row2067 h.agree (rest t A B), row2068 h.agree (rest t A B)⟩, ⟨row2103 h.agree (rest t A B), row2189 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2190 h.agree (rest t A B), row2191 h.agree (rest t A B)⟩, ⟨row2192 h.agree (rest t A B), row2193 h.agree (rest t A B)⟩⟩, ⟨⟨row2194 h.agree (rest t A B), row2198 h.agree (rest t A B)⟩, ⟨row2199 h.agree (rest t A B), row2200 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2205 h.agree (rest t A B), row2206 h.agree (rest t A B)⟩, ⟨row2213 h.agree (rest t A B), row2214 h.agree (rest t A B)⟩⟩, ⟨⟨row2224 h.agree (rest t A B), row2327 h.agree (rest t A B)⟩, ⟨row2328 h.agree (rest t A B), row2331 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2332 h.agree (rest t A B), row2333 h.agree (rest t A B)⟩, ⟨row2334 h.agree (rest t A B), row2339 h.agree (rest t A B)⟩⟩, ⟨⟨row2340 h.agree (rest t A B), row2349 h.agree (rest t A B)⟩, ⟨row2463 h.agree (rest t A B), row2464 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2465 h.agree (rest t A B), row2466 h.agree (rest t A B)⟩, ⟨row2468 h.agree (rest t A B), row2469 h.agree (rest t A B)⟩⟩, ⟨⟨row2470 h.agree (rest t A B), row2471 h.agree (rest t A B)⟩, ⟨row2472 h.agree (rest t A B), row2473 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row2474 h.agree (rest t A B), row2475 h.agree (rest t A B)⟩, ⟨row2476 h.agree (rest t A B), row2477 h.agree (rest t A B)⟩⟩, ⟨⟨row2482 h.agree (rest t A B), row2483 h.agree (rest t A B)⟩, ⟨row2484 h.agree (rest t A B), row2504 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2506 h.agree (rest t A B), row2508 h.agree (rest t A B)⟩, ⟨row2533 h.agree (rest t A B), row2534 h.agree (rest t A B)⟩⟩, ⟨⟨row2629 h.agree (rest t A B), row2630 h.agree (rest t A B)⟩, ⟨row2631 h.agree (rest t A B), row2632 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2635 h.agree (rest t A B), row2636 h.agree (rest t A B)⟩, ⟨row2637 h.agree (rest t A B), row2638 h.agree (rest t A B)⟩⟩, ⟨⟨row2643 h.agree (rest t A B), row2661 h.agree (rest t A B)⟩, ⟨row2723 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2724 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row2727 h.agree (rest t A B), row2729 h.agree (rest t A B)⟩, ⟨row2733 h.agree (rest t A B), row2825 h.agree (rest t A B)⟩⟩, ⟨⟨row2829 h.agree (rest t A B), row2939 h.agree (rest t A B)⟩, ⟨row2941 h.agree (rest t A B), row2957 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3061 h.agree (rest t A B), row3065 h.agree (rest t A B)⟩, ⟨row3067 h.agree (rest t A B), row3219 h.agree (rest t A B)⟩⟩, ⟨⟨row3221 h.agree (rest t A B), row3227 h.agree (rest t A B)⟩, ⟨row3229 h.agree (rest t A B), row3397 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3405 h.agree (rest t A B), row3407 h.agree (rest t A B)⟩, ⟨row3527 h.agree (rest t A B), row3529 h.agree (rest t A B)⟩⟩, ⟨⟨row3541 h.agree (rest t A B), row3657 h.agree (rest t A B)⟩, ⟨row3667 h.agree (rest t A B), row3755 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row3758 h.agree (rest t A B), row3759 h.agree (rest t A B)⟩, ⟨row3760 h.agree (rest t A B), row3767 h.agree (rest t A B)⟩⟩, ⟨⟨row3768 h.agree (rest t A B), row3855 h.agree (rest t A B)⟩, ⟨row3856 h.agree (rest t A B), row3857 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3858 h.agree (rest t A B), row3862 h.agree (rest t A B)⟩, ⟨row3972 h.agree (rest t A B), row3974 h.agree (rest t A B)⟩⟩, ⟨⟨row3975 h.agree (rest t A B), row3979 h.agree (rest t A B)⟩, ⟨row3984 h.agree (rest t A B), row4002 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4004 h.agree (rest t A B), row4018 h.agree (rest t A B)⟩, ⟨row4040 h.agree (rest t A B), row4150 h.agree (rest t A B)⟩⟩, ⟨⟨row4156 h.agree (rest t A B), row4157 h.agree (rest t A B)⟩, ⟨row4158 h.agree (rest t A B), row4277 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4278 h.agree (rest t A B), row4286 h.agree (rest t A B)⟩, ⟨row4288 h.agree (rest t A B), row4296 h.agree (rest t A B)⟩⟩, ⟨⟨row4304 h.agree (rest t A B), row4398 h.agree (rest t A B)⟩, ⟨row4407 h.agree (rest t A B), row4410 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4416 h.agree (rest t A B), row4418 h.agree (rest t A B)⟩, ⟨row4434 h.agree (rest t A B), row4559 h.agree (rest t A B)⟩⟩, ⟨⟨row4560 h.agree (rest t A B), row4561 h.agree (rest t A B)⟩, ⟨row4574 h.agree (rest t A B), row4691 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4692 h.agree (rest t A B), row4699 h.agree (rest t A B)⟩, ⟨row4787 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4788 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4789 h.agree (rest t A B), row4790 h.agree (rest t A B)⟩, ⟨row4791 h.agree (rest t A B), row4792 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4807 h.agree (rest t A B), row4808 h.agree (rest t A B)⟩, ⟨row4863 h.agree (rest t A B), row4864 h.agree (rest t A B)⟩⟩, ⟨⟨row4865 h.agree (rest t A B), row4867 h.agree (rest t A B)⟩, ⟨row4868 h.agree (rest t A B), row4869 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4870 h.agree (rest t A B), row4979 h.agree (rest t A B)⟩, ⟨row4980 h.agree (rest t A B), row4982 h.agree (rest t A B)⟩⟩, ⟨⟨row4983 h.agree (rest t A B), row4984 h.agree (rest t A B)⟩, ⟨row4987 h.agree (rest t A B), row4993 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4994 h.agree (rest t A B), row5000 h.agree (rest t A B)⟩, ⟨row5025 h.agree (rest t A B), row5103 h.agree (rest t A B)⟩⟩, ⟨⟨row5105 h.agree (rest t A B), row5106 h.agree (rest t A B)⟩, ⟨row5107 h.agree (rest t A B), row5108 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5121 h.agree (rest t A B), row5122 h.agree (rest t A B)⟩, ⟨row5237 h.agree (rest t A B), row5238 h.agree (rest t A B)⟩⟩, ⟨⟨row5239 h.agree (rest t A B), row5241 h.agree (rest t A B)⟩, ⟨row5244 h.agree (rest t A B), row5246 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row5247 h.agree (rest t A B), row5248 h.agree (rest t A B)⟩, ⟨row5256 h.agree (rest t A B), row5359 h.agree (rest t A B)⟩⟩, ⟨⟨row5360 h.agree (rest t A B), row5361 h.agree (rest t A B)⟩, ⟨row5362 h.agree (rest t A B), row5363 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5365 h.agree (rest t A B), row5366 h.agree (rest t A B)⟩, ⟨row5367 h.agree (rest t A B), row5368 h.agree (rest t A B)⟩⟩, ⟨⟨row5369 h.agree (rest t A B), row5370 h.agree (rest t A B)⟩, ⟨row5375 h.agree (rest t A B), row5376 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5377 h.agree (rest t A B), row5382 h.agree (rest t A B)⟩, ⟨row5387 h.agree (rest t A B), row5388 h.agree (rest t A B)⟩⟩, ⟨⟨row5389 h.agree (rest t A B), row5390 h.agree (rest t A B)⟩, ⟨row5565 h.agree (rest t A B), row5566 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5567 h.agree (rest t A B), row5568 h.agree (rest t A B)⟩, ⟨row5569 h.agree (rest t A B), row5579 h.agree (rest t A B)⟩⟩, ⟨⟨row5580 h.agree (rest t A B), row5707 h.agree (rest t A B)⟩, ⟨row5708 h.agree (rest t A B), row5715 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5716 h.agree (rest t A B), row5718 h.agree (rest t A B)⟩, ⟨row5721 h.agree (rest t A B), row5723 h.agree (rest t A B)⟩⟩, ⟨⟨row5724 h.agree (rest t A B), row5821 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5822 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5823 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5824 h.agree (rest t A B), row5825 h.agree (rest t A B)⟩, ⟨row5826 h.agree (rest t A B), row5827 h.agree (rest t A B)⟩⟩, ⟨⟨row5828 h.agree (rest t A B), row5842 h.agree (rest t A B)⟩, ⟨row5923 h.agree (rest t A B), row5924 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5925 h.agree (rest t A B), row5926 h.agree (rest t A B)⟩, ⟨row5927 h.agree (rest t A B), row5928 h.agree (rest t A B)⟩⟩, ⟨⟨row5965 h.agree (rest t A B), row6035 h.agree (rest t A B)⟩, ⟨row6036 h.agree (rest t A B), row6037 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6038 h.agree (rest t A B), row6039 h.agree (rest t A B)⟩, ⟨row6040 h.agree (rest t A B), row6045 h.agree (rest t A B)⟩⟩, ⟨⟨row6046 h.agree (rest t A B), row6056 h.agree (rest t A B)⟩, ⟨row6172 h.agree (rest t A B), row6173 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6174 h.agree (rest t A B), row6175 h.agree (rest t A B)⟩, ⟨row6176 h.agree (rest t A B), row6177 h.agree (rest t A B)⟩⟩, ⟨⟨row6178 h.agree (rest t A B), row6281 h.agree (rest t A B)⟩, ⟨row6282 h.agree (rest t A B), row6285 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6286 h.agree (rest t A B), row6289 h.agree (rest t A B)⟩, ⟨row6290 h.agree (rest t A B), row6295 h.agree (rest t A B)⟩⟩, ⟨⟨row6296 h.agree (rest t A B), row6305 h.agree (rest t A B)⟩, ⟨row6318 h.agree (rest t A B), row6324 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6340 h.agree (rest t A B), row6426 h.agree (rest t A B)⟩, ⟨row6427 h.agree (rest t A B), row6428 h.agree (rest t A B)⟩⟩, ⟨⟨row6431 h.agree (rest t A B), row6433 h.agree (rest t A B)⟩, ⟨row6434 h.agree (rest t A B), row6442 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6445 h.agree (rest t A B), row6455 h.agree (rest t A B)⟩, ⟨row6456 h.agree (rest t A B), row6459 h.agree (rest t A B)⟩⟩, ⟨⟨row6460 h.agree (rest t A B), row6464 h.agree (rest t A B)⟩, ⟨row6476 h.agree (rest t A B), row6546 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6613 h.agree (rest t A B), row6614 h.agree (rest t A B)⟩, ⟨row6615 h.agree (rest t A B), row6616 h.agree (rest t A B)⟩⟩, ⟨⟨row6617 h.agree (rest t A B), row6618 h.agree (rest t A B)⟩, ⟨row6621 h.agree (rest t A B), row6622 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6757 h.agree (rest t A B), row6758 h.agree (rest t A B)⟩, ⟨row6759 h.agree (rest t A B), row6760 h.agree (rest t A B)⟩⟩, ⟨⟨row6761 h.agree (rest t A B), row6766 h.agree (rest t A B)⟩, ⟨row6767 h.agree (rest t A B), row6768 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6816 h.agree (rest t A B), row6881 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6882 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6883 h.agree (rest t A B)⟩⟩, ⟨⟨row6885 h.agree (rest t A B), row6894 h.agree (rest t A B)⟩, ⟨row6897 h.agree (rest t A B), row6921 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6922 h.agree (rest t A B), row7001 h.agree (rest t A B)⟩, ⟨row7003 h.agree (rest t A B), row7004 h.agree (rest t A B)⟩⟩, ⟨⟨row7005 h.agree (rest t A B), row7006 h.agree (rest t A B)⟩, ⟨row7079 h.agree (rest t A B), row7081 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row7082 h.agree (rest t A B), row7085 h.agree (rest t A B)⟩, ⟨row7086 h.agree (rest t A B), row7185 h.agree (rest t A B)⟩⟩, ⟨⟨row7187 h.agree (rest t A B), row7188 h.agree (rest t A B)⟩, ⟨row7189 h.agree (rest t A B), row7191 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7192 h.agree (rest t A B), row7205 h.agree (rest t A B)⟩, ⟨row7289 h.agree (rest t A B), row7290 h.agree (rest t A B)⟩⟩, ⟨⟨row7291 h.agree (rest t A B), row7292 h.agree (rest t A B)⟩, ⟨row7294 h.agree (rest t A B), row7297 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7299 h.agree (rest t A B), row7301 h.agree (rest t A B)⟩, ⟨row7303 h.agree (rest t A B), row7304 h.agree (rest t A B)⟩⟩, ⟨⟨row7321 h.agree (rest t A B), row7323 h.agree (rest t A B)⟩, ⟨row7324 h.agree (rest t A B), row7437 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7438 h.agree (rest t A B), row7440 h.agree (rest t A B)⟩, ⟨row7441 h.agree (rest t A B), row7447 h.agree (rest t A B)⟩⟩, ⟨⟨row7453 h.agree (rest t A B), row7454 h.agree (rest t A B)⟩, ⟨row7573 h.agree (rest t A B), row7577 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7586 h.agree (rest t A B), row7612 h.agree (rest t A B)⟩, ⟨row7705 h.agree (rest t A B), row7711 h.agree (rest t A B)⟩⟩, ⟨⟨row7715 h.agree (rest t A B), row7721 h.agree (rest t A B)⟩, ⟨row7724 h.agree (rest t A B), row7750 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7855 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7856 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7857 h.agree (rest t A B), row7858 h.agree (rest t A B)⟩⟩, ⟨⟨row7935 h.agree (rest t A B), row7936 h.agree (rest t A B)⟩, ⟨row7937 h.agree (rest t A B), row7938 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7945 h.agree (rest t A B), row7946 h.agree (rest t A B)⟩, ⟨row7973 h.agree (rest t A B), row8051 h.agree (rest t A B)⟩⟩, ⟨⟨row8053 h.agree (rest t A B), row8054 h.agree (rest t A B)⟩, ⟨row8163 h.agree (rest t A B), row8164 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8165 h.agree (rest t A B), row8166 h.agree (rest t A B)⟩, ⟨row8283 h.agree (rest t A B), row8284 h.agree (rest t A B)⟩⟩, ⟨⟨row8286 h.agree (rest t A B), row8291 h.agree (rest t A B)⟩, ⟨row8409 h.agree (rest t A B), row8410 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8411 h.agree (rest t A B), row8412 h.agree (rest t A B)⟩, ⟨row8413 h.agree (rest t A B), row8416 h.agree (rest t A B)⟩⟩, ⟨⟨row8423 h.agree (rest t A B), row8552 h.agree (rest t A B)⟩, ⟨row8553 h.agree (rest t A B), row8554 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8559 h.agree (rest t A B), row8560 h.agree (rest t A B)⟩, ⟨row8562 h.agree (rest t A B), row8564 h.agree (rest t A B)⟩⟩, ⟨⟨row8568 h.agree (rest t A B), row8572 h.agree (rest t A B)⟩, ⟨row8587 h.agree (rest t A B), row8588 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8731 h.agree (rest t A B), row8732 h.agree (rest t A B)⟩, ⟨row8734 h.agree (rest t A B), row8735 h.agree (rest t A B)⟩⟩, ⟨⟨row8736 h.agree (rest t A B), row8742 h.agree (rest t A B)⟩, ⟨row8837 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8838 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row8839 h.agree (rest t A B), row8840 h.agree (rest t A B)⟩, ⟨row8841 h.agree (rest t A B), row8842 h.agree (rest t A B)⟩⟩, ⟨⟨row8845 h.agree (rest t A B), row8851 h.agree (rest t A B)⟩, ⟨row8939 h.agree (rest t A B), row8940 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8941 h.agree (rest t A B), row8943 h.agree (rest t A B)⟩, ⟨row8949 h.agree (rest t A B), row8960 h.agree (rest t A B)⟩⟩, ⟨⟨row8961 h.agree (rest t A B), row8971 h.agree (rest t A B)⟩, ⟨row9129 h.agree (rest t A B), row9130 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9131 h.agree (rest t A B), row9263 h.agree (rest t A B)⟩, ⟨row9264 h.agree (rest t A B), row9319 h.agree (rest t A B)⟩⟩, ⟨⟨row9411 h.agree (rest t A B), row9412 h.agree (rest t A B)⟩, ⟨row9413 h.agree (rest t A B), row9415 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9416 h.agree (rest t A B), row9419 h.agree (rest t A B)⟩, ⟨row9515 h.agree (rest t A B), row9516 h.agree (rest t A B)⟩⟩, ⟨⟨row9517 h.agree (rest t A B), row9518 h.agree (rest t A B)⟩, ⟨row9519 h.agree (rest t A B), row9521 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9523 h.agree (rest t A B), row9524 h.agree (rest t A B)⟩, ⟨row9559 h.agree (rest t A B), row9655 h.agree (rest t A B)⟩⟩, ⟨⟨row9656 h.agree (rest t A B), row9657 h.agree (rest t A B)⟩, ⟨row9659 h.agree (rest t A B), row9663 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row9664 h.agree (rest t A B), row9667 h.agree (rest t A B)⟩, ⟨row9680 h.agree (rest t A B), row9795 h.agree (rest t A B)⟩⟩, ⟨⟨row9796 h.agree (rest t A B), row9797 h.agree (rest t A B)⟩, ⟨row9799 h.agree (rest t A B), row9800 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9809 h.agree (rest t A B), row9901 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9902 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9903 h.agree (rest t A B)⟩⟩, ⟨⟨row9904 h.agree (rest t A B), row9907 h.agree (rest t A B)⟩, ⟨row9997 h.agree (rest t A B), row9998 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9999 h.agree (rest t A B), row10000 h.agree (rest t A B)⟩, ⟨row10001 h.agree (rest t A B), row10002 h.agree (rest t A B)⟩⟩, ⟨⟨row10003 h.agree (rest t A B), row10004 h.agree (rest t A B)⟩, ⟨row10115 h.agree (rest t A B), row10116 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10117 h.agree (rest t A B), row10119 h.agree (rest t A B)⟩, ⟨row10120 h.agree (rest t A B), row10123 h.agree (rest t A B)⟩⟩, ⟨⟨row10124 h.agree (rest t A B), row10129 h.agree (rest t A B)⟩, ⟨row10130 h.agree (rest t A B), row10153 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10154 h.agree (rest t A B), row10243 h.agree (rest t A B)⟩, ⟨row10244 h.agree (rest t A B), row10246 h.agree (rest t A B)⟩⟩, ⟨⟨row10247 h.agree (rest t A B), row10248 h.agree (rest t A B)⟩, ⟨row10345 h.agree (rest t A B), row10346 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10349 h.agree (rest t A B), row10350 h.agree (rest t A B)⟩, ⟨row10363 h.agree (rest t A B), row10367 h.agree (rest t A B)⟩⟩, ⟨⟨row10368 h.agree (rest t A B), row10457 h.agree (rest t A B)⟩, ⟨row10458 h.agree (rest t A B), row10459 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10460 h.agree (rest t A B), row10465 h.agree (rest t A B)⟩, ⟨row10466 h.agree (rest t A B), row10470 h.agree (rest t A B)⟩⟩, ⟨⟨row10485 h.agree (rest t A B), row10486 h.agree (rest t A B)⟩, ⟨row10501 h.agree (rest t A B), row10625 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10626 h.agree (rest t A B), row10627 h.agree (rest t A B)⟩, ⟨row10628 h.agree (rest t A B), row10633 h.agree (rest t A B)⟩⟩, ⟨⟨row10637 h.agree (rest t A B), row10639 h.agree (rest t A B)⟩, ⟨row10640 h.agree (rest t A B), row10656 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10785 h.agree (rest t A B), row10786 h.agree (rest t A B)⟩, ⟨row10789 h.agree (rest t A B), row10790 h.agree (rest t A B)⟩⟩, ⟨⟨row10791 h.agree (rest t A B), row10792 h.agree (rest t A B)⟩, ⟨row10797 h.agree (rest t A B), row10798 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10801 h.agree (rest t A B), row10802 h.agree (rest t A B)⟩, ⟨row10927 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10928 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row10929 h.agree (rest t A B), row10931 h.agree (rest t A B)⟩, ⟨row10933 h.agree (rest t A B), row10934 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10935 h.agree (rest t A B), row10936 h.agree (rest t A B)⟩, ⟨row10951 h.agree (rest t A B), row10955 h.agree (rest t A B)⟩⟩, ⟨⟨row10963 h.agree (rest t A B), row11031 h.agree (rest t A B)⟩, ⟨row11032 h.agree (rest t A B), row11033 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11034 h.agree (rest t A B), row11035 h.agree (rest t A B)⟩, ⟨row11036 h.agree (rest t A B), row11145 h.agree (rest t A B)⟩⟩, ⟨⟨row11146 h.agree (rest t A B), row11147 h.agree (rest t A B)⟩, ⟨row11148 h.agree (rest t A B), row11253 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11254 h.agree (rest t A B), row11255 h.agree (rest t A B)⟩, ⟨row11256 h.agree (rest t A B), row11258 h.agree (rest t A B)⟩⟩, ⟨⟨row11261 h.agree (rest t A B), row11262 h.agree (rest t A B)⟩, ⟨row11263 h.agree (rest t A B), row11264 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11272 h.agree (rest t A B), row11273 h.agree (rest t A B)⟩, ⟨row11274 h.agree (rest t A B), row11291 h.agree (rest t A B)⟩⟩, ⟨⟨row11292 h.agree (rest t A B), row11374 h.agree (rest t A B)⟩, ⟨row11375 h.agree (rest t A B), row11376 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11377 h.agree (rest t A B), row11379 h.agree (rest t A B)⟩, ⟨row11381 h.agree (rest t A B), row11382 h.agree (rest t A B)⟩⟩, ⟨⟨row11384 h.agree (rest t A B), row11385 h.agree (rest t A B)⟩, ⟨row11386 h.agree (rest t A B), row11392 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11403 h.agree (rest t A B), row11404 h.agree (rest t A B)⟩, ⟨row11406 h.agree (rest t A B), row11408 h.agree (rest t A B)⟩⟩, ⟨⟨row11419 h.agree (rest t A B), row11426 h.agree (rest t A B)⟩, ⟨row11547 h.agree (rest t A B), row11548 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row11549 h.agree (rest t A B), row11550 h.agree (rest t A B)⟩, ⟨row11551 h.agree (rest t A B), row11552 h.agree (rest t A B)⟩⟩, ⟨⟨row11559 h.agree (rest t A B), row11560 h.agree (rest t A B)⟩, ⟨row11561 h.agree (rest t A B), row11562 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11669 h.agree (rest t A B), row11670 h.agree (rest t A B)⟩, ⟨row11672 h.agree (rest t A B), row11673 h.agree (rest t A B)⟩⟩, ⟨⟨row11675 h.agree (rest t A B), row11677 h.agree (rest t A B)⟩, ⟨row11678 h.agree (rest t A B), row11679 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11694 h.agree (rest t A B), row11708 h.agree (rest t A B)⟩, ⟨row11819 h.agree (rest t A B), row11820 h.agree (rest t A B)⟩⟩, ⟨⟨row11821 h.agree (rest t A B), row11822 h.agree (rest t A B)⟩, ⟨row11823 h.agree (rest t A B), row11824 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11826 h.agree (rest t A B), row11827 h.agree (rest t A B)⟩, ⟨row11828 h.agree (rest t A B), row11829 h.agree (rest t A B)⟩⟩, ⟨⟨row11831 h.agree (rest t A B), row11833 h.agree (rest t A B)⟩, ⟨row11834 h.agree (rest t A B), row11835 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11853 h.agree (rest t A B), row11856 h.agree (rest t A B)⟩, ⟨row11937 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11938 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11939 h.agree (rest t A B), row11940 h.agree (rest t A B)⟩, ⟨row11941 h.agree (rest t A B), row11942 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11943 h.agree (rest t A B), row11944 h.agree (rest t A B)⟩, ⟨row11959 h.agree (rest t A B), row11960 h.agree (rest t A B)⟩⟩, ⟨⟨row12031 h.agree (rest t A B), row12032 h.agree (rest t A B)⟩, ⟨row12035 h.agree (rest t A B), row12036 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12037 h.agree (rest t A B), row12038 h.agree (rest t A B)⟩, ⟨row12040 h.agree (rest t A B), row12090 h.agree (rest t A B)⟩⟩, ⟨⟨row12183 h.agree (rest t A B), row12184 h.agree (rest t A B)⟩, ⟨row12185 h.agree (rest t A B), row12186 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12188 h.agree (rest t A B), row12190 h.agree (rest t A B)⟩, ⟨row12196 h.agree (rest t A B), row12223 h.agree (rest t A B)⟩⟩, ⟨⟨row12317 h.agree (rest t A B), row12318 h.agree (rest t A B)⟩, ⟨row12320 h.agree (rest t A B), row12321 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12322 h.agree (rest t A B), row12323 h.agree (rest t A B)⟩, ⟨row12327 h.agree (rest t A B), row12330 h.agree (rest t A B)⟩⟩, ⟨⟨row12332 h.agree (rest t A B), row12334 h.agree (rest t A B)⟩, ⟨row12338 h.agree (rest t A B), row12339 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12346 h.agree (rest t A B), row12349 h.agree (rest t A B)⟩, ⟨row12375 h.agree (rest t A B), row12505 h.agree (rest t A B)⟩⟩, ⟨⟨row12506 h.agree (rest t A B), row12507 h.agree (rest t A B)⟩, ⟨row12508 h.agree (rest t A B), row12510 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12515 h.agree (rest t A B), row12523 h.agree (rest t A B)⟩, ⟨row12524 h.agree (rest t A B), row12527 h.agree (rest t A B)⟩⟩, ⟨⟨row12611 h.agree (rest t A B), row12612 h.agree (rest t A B)⟩, ⟨row12613 h.agree (rest t A B), row12614 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12615 h.agree (rest t A B), row12616 h.agree (rest t A B)⟩, ⟨row12628 h.agree (rest t A B), row12725 h.agree (rest t A B)⟩⟩, ⟨⟨row12726 h.agree (rest t A B), row12727 h.agree (rest t A B)⟩, ⟨row12728 h.agree (rest t A B), row12729 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12730 h.agree (rest t A B), row12733 h.agree (rest t A B)⟩, ⟨row12734 h.agree (rest t A B), row12742 h.agree (rest t A B)⟩⟩, ⟨⟨row12750 h.agree (rest t A B), row12792 h.agree (rest t A B)⟩, ⟨row12867 h.agree (rest t A B), row12868 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12869 h.agree (rest t A B), row12870 h.agree (rest t A B)⟩, ⟨row12871 h.agree (rest t A B), row12872 h.agree (rest t A B)⟩⟩, ⟨⟨row12874 h.agree (rest t A B), row12875 h.agree (rest t A B)⟩, ⟨row12876 h.agree (rest t A B), row12881 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12882 h.agree (rest t A B), row12904 h.agree (rest t A B)⟩, ⟨row12917 h.agree (rest t A B), row12997 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12998 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12999 h.agree (rest t A B)⟩, ⟨row13000 h.agree (rest t A B), row13001 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13079 h.agree (rest t A B), row13080 h.agree (rest t A B)⟩, ⟨row13081 h.agree (rest t A B), row13082 h.agree (rest t A B)⟩⟩, ⟨⟨row13195 h.agree (rest t A B), row13196 h.agree (rest t A B)⟩, ⟨row13197 h.agree (rest t A B), row13198 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row13207 h.agree (rest t A B), row13208 h.agree (rest t A B)⟩, ⟨row13299 h.agree (rest t A B), row13300 h.agree (rest t A B)⟩⟩, ⟨⟨row13301 h.agree (rest t A B), row13305 h.agree (rest t A B)⟩, ⟨row13306 h.agree (rest t A B), row13405 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13406 h.agree (rest t A B), row13417 h.agree (rest t A B)⟩, ⟨row13516 h.agree (rest t A B), row13517 h.agree (rest t A B)⟩⟩, ⟨⟨row13518 h.agree (rest t A B), row13520 h.agree (rest t A B)⟩, ⟨row13523 h.agree (rest t A B), row13524 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13528 h.agree (rest t A B), row13545 h.agree (rest t A B)⟩, ⟨row13546 h.agree (rest t A B), row13561 h.agree (rest t A B)⟩⟩, ⟨⟨row13562 h.agree (rest t A B), row13675 h.agree (rest t A B)⟩, ⟨row13676 h.agree (rest t A B), row13677 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13687 h.agree (rest t A B), row13689 h.agree (rest t A B)⟩, ⟨row13694 h.agree (rest t A B), row13829 h.agree (rest t A B)⟩⟩, ⟨⟨row13830 h.agree (rest t A B), row13835 h.agree (rest t A B)⟩, ⟨row13836 h.agree (rest t A B), row13847 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13943 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13944 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13949 h.agree (rest t A B), row13950 h.agree (rest t A B)⟩⟩, ⟨⟨row14049 h.agree (rest t A B), row14050 h.agree (rest t A B)⟩, ⟨row14055 h.agree (rest t A B), row14056 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14189 h.agree (rest t A B), row14190 h.agree (rest t A B)⟩, ⟨row14191 h.agree (rest t A B), row14193 h.agree (rest t A B)⟩⟩, ⟨⟨row14199 h.agree (rest t A B), row14204 h.agree (rest t A B)⟩, ⟨row14210 h.agree (rest t A B), row14365 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14367 h.agree (rest t A B), row14368 h.agree (rest t A B)⟩, ⟨row14370 h.agree (rest t A B), row14503 h.agree (rest t A B)⟩⟩, ⟨⟨row14504 h.agree (rest t A B), row14601 h.agree (rest t A B)⟩, ⟨row14602 h.agree (rest t A B), row14605 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14606 h.agree (rest t A B), row14717 h.agree (rest t A B)⟩, ⟨row14719 h.agree (rest t A B), row14720 h.agree (rest t A B)⟩⟩, ⟨⟨row14731 h.agree (rest t A B), row14732 h.agree (rest t A B)⟩, ⟨row14873 h.agree (rest t A B), row14874 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14875 h.agree (rest t A B), row14987 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14988 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14991 h.agree (rest t A B)⟩⟩, ⟨⟨row14992 h.agree (rest t A B), row14993 h.agree (rest t A B)⟩, ⟨row15005 h.agree (rest t A B), row15065 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15066 h.agree (rest t A B), row15067 h.agree (rest t A B)⟩, ⟨row15069 h.agree (rest t A B), row15070 h.agree (rest t A B)⟩⟩, ⟨⟨row15079 h.agree (rest t A B), row15080 h.agree (rest t A B)⟩, ⟨row15199 h.agree (rest t A B), row15200 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15201 h.agree (rest t A B), row15202 h.agree (rest t A B)⟩, ⟨row15307 h.agree (rest t A B), row15308 h.agree (rest t A B)⟩⟩, ⟨⟨row15309 h.agree (rest t A B), row15437 h.agree (rest t A B)⟩, ⟨row15438 h.agree (rest t A B), row15439 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15440 h.agree (rest t A B), row15457 h.agree (rest t A B)⟩, ⟨row15547 h.agree (rest t A B), row15548 h.agree (rest t A B)⟩⟩, ⟨⟨row15551 h.agree (rest t A B), row15567 h.agree (rest t A B)⟩, ⟨row15568 h.agree (rest t A B), row15569 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15607 h.agree (rest t A B), row15729 h.agree (rest t A B)⟩, ⟨row15733 h.agree (rest t A B), row15737 h.agree (rest t A B)⟩⟩, ⟨⟨row15738 h.agree (rest t A B), row15869 h.agree (rest t A B)⟩, ⟨row15875 h.agree (rest t A B), row15876 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15991 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15992 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15993 h.agree (rest t A B), row15994 h.agree (rest t A B)⟩⟩, ⟨⟨row15995 h.agree (rest t A B), row15996 h.agree (rest t A B)⟩, ⟨row15999 h.agree (rest t A B), row16000 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16005 h.agree (rest t A B), row16013 h.agree (rest t A B)⟩, ⟨row16091 h.agree (rest t A B), row16092 h.agree (rest t A B)⟩⟩, ⟨⟨row16093 h.agree (rest t A B), row16094 h.agree (rest t A B)⟩, ⟨row16095 h.agree (rest t A B), row16096 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16101 h.agree (rest t A B), row16103 h.agree (rest t A B)⟩, ⟨row16104 h.agree (rest t A B), row16107 h.agree (rest t A B)⟩⟩, ⟨⟨row16108 h.agree (rest t A B), row16114 h.agree (rest t A B)⟩, ⟨row16116 h.agree (rest t A B), row16127 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row16128 h.agree (rest t A B), row16147 h.agree (rest t A B)⟩, ⟨row16168 h.agree (rest t A B), row16227 h.agree (rest t A B)⟩⟩, ⟨⟨row16228 h.agree (rest t A B), row16229 h.agree (rest t A B)⟩, ⟨row16230 h.agree (rest t A B), row16233 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16234 h.agree (rest t A B), row16235 h.agree (rest t A B)⟩, ⟨row16236 h.agree (rest t A B), row16345 h.agree (rest t A B)⟩⟩, ⟨⟨row16346 h.agree (rest t A B), row16347 h.agree (rest t A B)⟩, ⟨row16348 h.agree (rest t A B), row16451 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16452 h.agree (rest t A B), row16455 h.agree (rest t A B)⟩, ⟨row16456 h.agree (rest t A B), row16459 h.agree (rest t A B)⟩⟩, ⟨⟨row16460 h.agree (rest t A B), row16461 h.agree (rest t A B)⟩, ⟨row16462 h.agree (rest t A B), row16464 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16466 h.agree (rest t A B), row16473 h.agree (rest t A B)⟩, ⟨row16474 h.agree (rest t A B), row16483 h.agree (rest t A B)⟩⟩, ⟨⟨row16484 h.agree (rest t A B), row16488 h.agree (rest t A B)⟩, ⟨row16493 h.agree (rest t A B), row16494 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16595 h.agree (rest t A B), row16596 h.agree (rest t A B)⟩, ⟨row16597 h.agree (rest t A B), row16598 h.agree (rest t A B)⟩⟩, ⟨⟨row16599 h.agree (rest t A B), row16600 h.agree (rest t A B)⟩, ⟨row16603 h.agree (rest t A B), row16604 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16608 h.agree (rest t A B), row16621 h.agree (rest t A B)⟩, ⟨row16622 h.agree (rest t A B), row16625 h.agree (rest t A B)⟩⟩, ⟨⟨row16626 h.agree (rest t A B), row16633 h.agree (rest t A B)⟩, ⟨row16634 h.agree (rest t A B), row16655 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16656 h.agree (rest t A B), row16739 h.agree (rest t A B)⟩, ⟨row16740 h.agree (rest t A B), row16741 h.agree (rest t A B)⟩⟩, ⟨⟨row16742 h.agree (rest t A B), row16744 h.agree (rest t A B)⟩, ⟨row16747 h.agree (rest t A B), row16748 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16749 h.agree (rest t A B), row16750 h.agree (rest t A B)⟩, ⟨row16751 h.agree (rest t A B), row16752 h.agree (rest t A B)⟩⟩, ⟨⟨row16755 h.agree (rest t A B), row16756 h.agree (rest t A B)⟩, ⟨row16757 h.agree (rest t A B), row16758 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16771 h.agree (rest t A B), row16772 h.agree (rest t A B)⟩, ⟨row16777 h.agree (rest t A B), row16784 h.agree (rest t A B)⟩⟩, ⟨⟨row16787 h.agree (rest t A B), row16788 h.agree (rest t A B)⟩, ⟨row16790 h.agree (rest t A B), row16927 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16928 h.agree (rest t A B), row16929 h.agree (rest t A B)⟩, ⟨row16930 h.agree (rest t A B), row16931 h.agree (rest t A B)⟩⟩, ⟨⟨row16932 h.agree (rest t A B), row16935 h.agree (rest t A B)⟩, ⟨row16936 h.agree (rest t A B), row16939 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16940 h.agree (rest t A B), row16943 h.agree (rest t A B)⟩, ⟨row16944 h.agree (rest t A B), row17051 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17052 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17053 h.agree (rest t A B)⟩, ⟨row17055 h.agree (rest t A B), row17056 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17059 h.agree (rest t A B), row17060 h.agree (rest t A B)⟩, ⟨row17061 h.agree (rest t A B), row17062 h.agree (rest t A B)⟩⟩, ⟨⟨row17079 h.agree (rest t A B), row17080 h.agree (rest t A B)⟩, ⟨row17155 h.agree (rest t A B), row17157 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17158 h.agree (rest t A B), row17159 h.agree (rest t A B)⟩, ⟨row17160 h.agree (rest t A B), row17269 h.agree (rest t A B)⟩⟩, ⟨⟨row17270 h.agree (rest t A B), row17271 h.agree (rest t A B)⟩, ⟨row17272 h.agree (rest t A B), row17305 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17377 h.agree (rest t A B), row17378 h.agree (rest t A B)⟩, ⟨row17379 h.agree (rest t A B), row17380 h.agree (rest t A B)⟩⟩, ⟨⟨row17381 h.agree (rest t A B), row17382 h.agree (rest t A B)⟩, ⟨row17389 h.agree (rest t A B), row17390 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17393 h.agree (rest t A B), row17394 h.agree (rest t A B)⟩, ⟨row17401 h.agree (rest t A B), row17402 h.agree (rest t A B)⟩⟩, ⟨⟨row17413 h.agree (rest t A B), row17432 h.agree (rest t A B)⟩, ⟨row17498 h.agree (rest t A B), row17499 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17500 h.agree (rest t A B), row17502 h.agree (rest t A B)⟩, ⟨row17503 h.agree (rest t A B), row17504 h.agree (rest t A B)⟩⟩, ⟨⟨row17505 h.agree (rest t A B), row17506 h.agree (rest t A B)⟩, ⟨row17507 h.agree (rest t A B), row17516 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row17533 h.agree (rest t A B), row17540 h.agree (rest t A B)⟩, ⟨row17545 h.agree (rest t A B), row17557 h.agree (rest t A B)⟩⟩, ⟨⟨row17671 h.agree (rest t A B), row17672 h.agree (rest t A B)⟩, ⟨row17673 h.agree (rest t A B), row17674 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17675 h.agree (rest t A B), row17676 h.agree (rest t A B)⟩, ⟨row17687 h.agree (rest t A B), row17688 h.agree (rest t A B)⟩⟩, ⟨⟨row17727 h.agree (rest t A B), row17728 h.agree (rest t A B)⟩, ⟨row17793 h.agree (rest t A B), row17794 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17795 h.agree (rest t A B), row17796 h.agree (rest t A B)⟩, ⟨row17801 h.agree (rest t A B), row17804 h.agree (rest t A B)⟩⟩, ⟨⟨row17807 h.agree (rest t A B), row17818 h.agree (rest t A B)⟩, ⟨row17831 h.agree (rest t A B), row17832 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17943 h.agree (rest t A B), row17944 h.agree (rest t A B)⟩, ⟨row17945 h.agree (rest t A B), row17946 h.agree (rest t A B)⟩⟩, ⟨⟨row17948 h.agree (rest t A B), row17950 h.agree (rest t A B)⟩, ⟨row17961 h.agree (rest t A B), row17971 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17972 h.agree (rest t A B), row17980 h.agree (rest t A B)⟩, ⟨row18061 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18062 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row18063 h.agree (rest t A B), row18064 h.agree (rest t A B)⟩, ⟨row18065 h.agree (rest t A B), row18066 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18069 h.agree (rest t A B), row18070 h.agree (rest t A B)⟩, ⟨row18159 h.agree (rest t A B), row18160 h.agree (rest t A B)⟩⟩, ⟨⟨row18163 h.agree (rest t A B), row18164 h.agree (rest t A B)⟩, ⟨row18165 h.agree (rest t A B), row18276 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18277 h.agree (rest t A B), row18278 h.agree (rest t A B)⟩, ⟨row18280 h.agree (rest t A B), row18287 h.agree (rest t A B)⟩⟩, ⟨⟨row18292 h.agree (rest t A B), row18311 h.agree (rest t A B)⟩, ⟨row18312 h.agree (rest t A B), row18407 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18408 h.agree (rest t A B), row18505 h.agree (rest t A B)⟩, ⟨row18506 h.agree (rest t A B), row18511 h.agree (rest t A B)⟩⟩, ⟨⟨row18512 h.agree (rest t A B), row18524 h.agree (rest t A B)⟩, ⟨row18530 h.agree (rest t A B), row18617 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row18618 h.agree (rest t A B), row18620 h.agree (rest t A B)⟩, ⟨row18627 h.agree (rest t A B), row18628 h.agree (rest t A B)⟩⟩, ⟨⟨row18630 h.agree (rest t A B), row18633 h.agree (rest t A B)⟩, ⟨row18634 h.agree (rest t A B), row18786 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18787 h.agree (rest t A B), row18788 h.agree (rest t A B)⟩, ⟨row18789 h.agree (rest t A B), row18793 h.agree (rest t A B)⟩⟩, ⟨⟨row18794 h.agree (rest t A B), row18797 h.agree (rest t A B)⟩, ⟨row18803 h.agree (rest t A B), row18817 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18818 h.agree (rest t A B), row18826 h.agree (rest t A B)⟩, ⟨row18947 h.agree (rest t A B), row18948 h.agree (rest t A B)⟩⟩, ⟨⟨row18949 h.agree (rest t A B), row18951 h.agree (rest t A B)⟩, ⟨row18958 h.agree (rest t A B), row18961 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18962 h.agree (rest t A B), row19087 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19088 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19089 h.agree (rest t A B)⟩⟩, ⟨⟨row19090 h.agree (rest t A B), row19091 h.agree (rest t A B)⟩, ⟨row19092 h.agree (rest t A B), row19181 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19182 h.agree (rest t A B), row19183 h.agree (rest t A B)⟩, ⟨row19184 h.agree (rest t A B), row19189 h.agree (rest t A B)⟩⟩, ⟨⟨row19190 h.agree (rest t A B), row19221 h.agree (rest t A B)⟩, ⟨row19222 h.agree (rest t A B), row19311 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19312 h.agree (rest t A B), row19313 h.agree (rest t A B)⟩, ⟨row19314 h.agree (rest t A B), row19316 h.agree (rest t A B)⟩⟩, ⟨⟨row19319 h.agree (rest t A B), row19320 h.agree (rest t A B)⟩, ⟨row19321 h.agree (rest t A B), row19322 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19351 h.agree (rest t A B), row19352 h.agree (rest t A B)⟩, ⟨row19445 h.agree (rest t A B), row19447 h.agree (rest t A B)⟩⟩, ⟨⟨row19448 h.agree (rest t A B), row19449 h.agree (rest t A B)⟩, ⟨row19450 h.agree (rest t A B), row19451 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19452 h.agree (rest t A B), row19463 h.agree (rest t A B)⟩, ⟨row19464 h.agree (rest t A B), row19561 h.agree (rest t A B)⟩⟩, ⟨⟨row19562 h.agree (rest t A B), row19563 h.agree (rest t A B)⟩, ⟨row19565 h.agree (rest t A B), row19566 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row19567 h.agree (rest t A B), row19568 h.agree (rest t A B)⟩, ⟨row19575 h.agree (rest t A B), row19576 h.agree (rest t A B)⟩⟩, ⟨⟨row19586 h.agree (rest t A B), row19665 h.agree (rest t A B)⟩, ⟨row19666 h.agree (rest t A B), row19667 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19668 h.agree (rest t A B), row19669 h.agree (rest t A B)⟩, ⟨row19673 h.agree (rest t A B), row19675 h.agree (rest t A B)⟩⟩, ⟨⟨row19676 h.agree (rest t A B), row19677 h.agree (rest t A B)⟩, ⟨row19679 h.agree (rest t A B), row19680 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19681 h.agree (rest t A B), row19685 h.agree (rest t A B)⟩, ⟨row19686 h.agree (rest t A B), row19687 h.agree (rest t A B)⟩⟩, ⟨⟨row19688 h.agree (rest t A B), row19701 h.agree (rest t A B)⟩, ⟨row19705 h.agree (rest t A B), row19706 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19853 h.agree (rest t A B), row19854 h.agree (rest t A B)⟩, ⟨row19855 h.agree (rest t A B), row19856 h.agree (rest t A B)⟩⟩, ⟨⟨row19857 h.agree (rest t A B), row19858 h.agree (rest t A B)⟩, ⟨row19861 h.agree (rest t A B), row19862 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19869 h.agree (rest t A B), row19878 h.agree (rest t A B)⟩, ⟨row19918 h.agree (rest t A B), row19997 h.agree (rest t A B)⟩⟩, ⟨⟨row19998 h.agree (rest t A B), row19999 h.agree (rest t A B)⟩, ⟨row20000 h.agree (rest t A B), row20002 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20008 h.agree (rest t A B), row20009 h.agree (rest t A B)⟩, ⟨row20010 h.agree (rest t A B), row20051 h.agree (rest t A B)⟩⟩, ⟨⟨row20052 h.agree (rest t A B), row20147 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20148 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20149 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20150 h.agree (rest t A B), row20154 h.agree (rest t A B)⟩, ⟨row20227 h.agree (rest t A B), row20228 h.agree (rest t A B)⟩⟩, ⟨⟨row20229 h.agree (rest t A B), row20230 h.agree (rest t A B)⟩, ⟨row20232 h.agree (rest t A B), row20240 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20243 h.agree (rest t A B), row20244 h.agree (rest t A B)⟩, ⟨row20264 h.agree (rest t A B), row20282 h.agree (rest t A B)⟩⟩, ⟨⟨row20340 h.agree (rest t A B), row20342 h.agree (rest t A B)⟩, ⟨row20345 h.agree (rest t A B), row20346 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row20347 h.agree (rest t A B), row20348 h.agree (rest t A B)⟩, ⟨row20390 h.agree (rest t A B), row20455 h.agree (rest t A B)⟩⟩, ⟨⟨row20456 h.agree (rest t A B), row20457 h.agree (rest t A B)⟩, ⟨row20458 h.agree (rest t A B), row20459 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20460 h.agree (rest t A B), row20575 h.agree (rest t A B)⟩, ⟨row20576 h.agree (rest t A B), row20584 h.agree (rest t A B)⟩⟩, ⟨⟨row20593 h.agree (rest t A B), row20594 h.agree (rest t A B)⟩, ⟨row20597 h.agree (rest t A B), row20598 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20701 h.agree (rest t A B), row20702 h.agree (rest t A B)⟩, ⟨row20703 h.agree (rest t A B), row20704 h.agree (rest t A B)⟩⟩, ⟨⟨row20705 h.agree (rest t A B), row20706 h.agree (rest t A B)⟩, ⟨row20713 h.agree (rest t A B), row20714 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20726 h.agree (rest t A B), row20734 h.agree (rest t A B)⟩, ⟨row20843 h.agree (rest t A B), row20844 h.agree (rest t A B)⟩⟩, ⟨⟨row20846 h.agree (rest t A B), row20848 h.agree (rest t A B)⟩, ⟨row20853 h.agree (rest t A B), row20854 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20855 h.agree (rest t A B), row20856 h.agree (rest t A B)⟩, ⟨row20860 h.agree (rest t A B), row20862 h.agree (rest t A B)⟩⟩, ⟨⟨row20892 h.agree (rest t A B), row21021 h.agree (rest t A B)⟩, ⟨row21022 h.agree (rest t A B), row21025 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21027 h.agree (rest t A B), row21028 h.agree (rest t A B)⟩, ⟨row21034 h.agree (rest t A B), row21129 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21130 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21131 h.agree (rest t A B)⟩, ⟨row21132 h.agree (rest t A B), row21133 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21134 h.agree (rest t A B), row21140 h.agree (rest t A B)⟩, ⟨row21147 h.agree (rest t A B), row21148 h.agree (rest t A B)⟩⟩, ⟨⟨row21150 h.agree (rest t A B), row21167 h.agree (rest t A B)⟩, ⟨row21168 h.agree (rest t A B), row21249 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21250 h.agree (rest t A B), row21252 h.agree (rest t A B)⟩, ⟨row21253 h.agree (rest t A B), row21254 h.agree (rest t A B)⟩⟩, ⟨⟨row21327 h.agree (rest t A B), row21328 h.agree (rest t A B)⟩, ⟨row21329 h.agree (rest t A B), row21330 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row21333 h.agree (rest t A B), row21334 h.agree (rest t A B)⟩, ⟨row21434 h.agree (rest t A B), row21435 h.agree (rest t A B)⟩⟩, ⟨⟨row21436 h.agree (rest t A B), row21439 h.agree (rest t A B)⟩, ⟨row21440 h.agree (rest t A B), row21441 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21442 h.agree (rest t A B), row21537 h.agree (rest t A B)⟩, ⟨row21538 h.agree (rest t A B), row21539 h.agree (rest t A B)⟩⟩, ⟨⟨row21540 h.agree (rest t A B), row21541 h.agree (rest t A B)⟩, ⟨row21545 h.agree (rest t A B), row21546 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21551 h.agree (rest t A B), row21563 h.agree (rest t A B)⟩, ⟨row21564 h.agree (rest t A B), row21571 h.agree (rest t A B)⟩⟩, ⟨⟨row21572 h.agree (rest t A B), row21575 h.agree (rest t A B)⟩, ⟨row21576 h.agree (rest t A B), row21685 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21686 h.agree (rest t A B), row21687 h.agree (rest t A B)⟩, ⟨row21688 h.agree (rest t A B), row21689 h.agree (rest t A B)⟩⟩, ⟨⟨row21690 h.agree (rest t A B), row21699 h.agree (rest t A B)⟩, ⟨row21700 h.agree (rest t A B), row21821 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21822 h.agree (rest t A B), row21826 h.agree (rest t A B)⟩, ⟨row21827 h.agree (rest t A B), row21828 h.agree (rest t A B)⟩⟩, ⟨⟨row21830 h.agree (rest t A B), row21831 h.agree (rest t A B)⟩, ⟨row21845 h.agree (rest t A B), row21846 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21853 h.agree (rest t A B), row21860 h.agree (rest t A B)⟩, ⟨row21951 h.agree (rest t A B), row21952 h.agree (rest t A B)⟩⟩, ⟨⟨row21953 h.agree (rest t A B), row21954 h.agree (rest t A B)⟩, ⟨row21961 h.agree (rest t A B), row21962 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21963 h.agree (rest t A B), row21964 h.agree (rest t A B)⟩, ⟨row21967 h.agree (rest t A B), row21968 h.agree (rest t A B)⟩⟩, ⟨⟨row21969 h.agree (rest t A B), row21970 h.agree (rest t A B)⟩, ⟨row21971 h.agree (rest t A B), row21989 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21992 h.agree (rest t A B), row22103 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22104 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22105 h.agree (rest t A B)⟩⟩, ⟨⟨row22106 h.agree (rest t A B), row22107 h.agree (rest t A B)⟩, ⟨row22108 h.agree (rest t A B), row22121 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row22205 h.agree (rest t A B), row22206 h.agree (rest t A B)⟩, ⟨row22209 h.agree (rest t A B), row22210 h.agree (rest t A B)⟩⟩, ⟨⟨row22211 h.agree (rest t A B), row22212 h.agree (rest t A B)⟩, ⟨row22313 h.agree (rest t A B), row22314 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22315 h.agree (rest t A B), row22316 h.agree (rest t A B)⟩, ⟨row22320 h.agree (rest t A B), row22445 h.agree (rest t A B)⟩⟩, ⟨⟨row22446 h.agree (rest t A B), row22447 h.agree (rest t A B)⟩, ⟨row22448 h.agree (rest t A B), row22449 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22451 h.agree (rest t A B), row22453 h.agree (rest t A B)⟩, ⟨row22454 h.agree (rest t A B), row22458 h.agree (rest t A B)⟩⟩, ⟨⟨row22477 h.agree (rest t A B), row22482 h.agree (rest t A B)⟩, ⟨row22585 h.agree (rest t A B), row22586 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22587 h.agree (rest t A B), row22588 h.agree (rest t A B)⟩, ⟨row22589 h.agree (rest t A B), row22590 h.agree (rest t A B)⟩⟩, ⟨⟨row22593 h.agree (rest t A B), row22594 h.agree (rest t A B)⟩, ⟨row22603 h.agree (rest t A B), row22604 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22691 h.agree (rest t A B), row22692 h.agree (rest t A B)⟩, ⟨row22694 h.agree (rest t A B), row22695 h.agree (rest t A B)⟩⟩, ⟨⟨row22701 h.agree (rest t A B), row22702 h.agree (rest t A B)⟩, ⟨row22839 h.agree (rest t A B), row22840 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22841 h.agree (rest t A B), row22843 h.agree (rest t A B)⟩, ⟨row22844 h.agree (rest t A B), row22846 h.agree (rest t A B)⟩⟩, ⟨⟨row22849 h.agree (rest t A B), row22855 h.agree (rest t A B)⟩, ⟨row22863 h.agree (rest t A B), row22864 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22977 h.agree (rest t A B), row22978 h.agree (rest t A B)⟩, ⟨row22979 h.agree (rest t A B), row22980 h.agree (rest t A B)⟩⟩, ⟨⟨row22983 h.agree (rest t A B), row22985 h.agree (rest t A B)⟩, ⟨row22986 h.agree (rest t A B), row22987 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22988 h.agree (rest t A B), row22989 h.agree (rest t A B)⟩, ⟨row22993 h.agree (rest t A B), row23000 h.agree (rest t A B)⟩⟩, ⟨⟨row23001 h.agree (rest t A B), row23017 h.agree (rest t A B)⟩, ⟨row23018 h.agree (rest t A B), row23167 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row23168 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23170 h.agree (rest t A B)⟩, ⟨row23248 h.agree (rest t A B), row23356 h.agree (rest t A B)⟩⟩, ⟨⟨row23470 h.agree (rest t A B), row23580 h.agree (rest t A B)⟩, ⟨row23686 h.agree (rest t A B), row23838 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24012 h.agree (rest t A B), row24114 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24119 h.agree (rest t A B), row24120 h.agree (rest t A B)⟩⟩, ⟨⟨row24193 h.agree (rest t A B), row24194 h.agree (rest t A B)⟩, ⟨row24199 h.agree (rest t A B), row24301 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24307 h.agree (rest t A B), row24314 h.agree (rest t A B)⟩, ⟨row24433 h.agree (rest t A B), row24434 h.agree (rest t A B)⟩⟩, ⟨⟨row24563 h.agree (rest t A B), row24567 h.agree (rest t A B)⟩, ⟨row24568 h.agree (rest t A B), row24675 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24677 h.agree (rest t A B), row24692 h.agree (rest t A B)⟩, ⟨row24811 h.agree (rest t A B), row24813 h.agree (rest t A B)⟩⟩, ⟨⟨row24814 h.agree (rest t A B), row24817 h.agree (rest t A B)⟩, ⟨row24998 h.agree (rest t A B), row25007 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25011 h.agree (rest t A B), row25117 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row25118 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25121 h.agree (rest t A B)⟩⟩, ⟨⟨row25245 h.agree (rest t A B), row25401 h.agree (rest t A B)⟩, ⟨row25541 h.agree (rest t A B), row25677 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25777 h.agree (rest t A B), row25931 h.agree (rest t A B)⟩, ⟨row26047 h.agree (rest t A B), row26161 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row26163 h.agree (rest t A B), row26164 h.agree (rest t A B)⟩, ⟨row26165 h.agree (rest t A B), row26166 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26167 h.agree (rest t A B), row26168 h.agree (rest t A B)⟩, ⟨row26247 h.agree (rest t A B), row26248 h.agree (rest t A B)⟩⟩, ⟨⟨row26249 h.agree (rest t A B), row26250 h.agree (rest t A B)⟩, ⟨row26251 h.agree (rest t A B), row26252 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26345 h.agree (rest t A B), row26346 h.agree (rest t A B)⟩, ⟨row26347 h.agree (rest t A B), row26348 h.agree (rest t A B)⟩⟩, ⟨⟨row26349 h.agree (rest t A B), row26350 h.agree (rest t A B)⟩, ⟨row26354 h.agree (rest t A B), row26457 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row26458 h.agree (rest t A B), row26459 h.agree (rest t A B)⟩, ⟨row26460 h.agree (rest t A B), row26462 h.agree (rest t A B)⟩⟩, ⟨⟨row26470 h.agree (rest t A B), row26473 h.agree (rest t A B)⟩, ⟨row26474 h.agree (rest t A B), row26482 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26510 h.agree (rest t A B), row26594 h.agree (rest t A B)⟩, ⟨row26595 h.agree (rest t A B), row26596 h.agree (rest t A B)⟩⟩, ⟨⟨row26597 h.agree (rest t A B), row26598 h.agree (rest t A B)⟩, ⟨row26600 h.agree (rest t A B), row26604 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26607 h.agree (rest t A B), row26610 h.agree (rest t A B)⟩, ⟨row26623 h.agree (rest t A B), row26730 h.agree (rest t A B)⟩⟩, ⟨⟨row26731 h.agree (rest t A B), row26732 h.agree (rest t A B)⟩, ⟨row26733 h.agree (rest t A B), row26734 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26738 h.agree (rest t A B), row26745 h.agree (rest t A B)⟩, ⟨row26746 h.agree (rest t A B), row26776 h.agree (rest t A B)⟩⟩, ⟨⟨row26839 h.agree (rest t A B), row26840 h.agree (rest t A B)⟩, ⟨row26841 h.agree (rest t A B), row26842 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26844 h.agree (rest t A B), row26846 h.agree (rest t A B)⟩, ⟨row26847 h.agree (rest t A B), row26848 h.agree (rest t A B)⟩⟩, ⟨⟨row26853 h.agree (rest t A B), row26854 h.agree (rest t A B)⟩, ⟨row26855 h.agree (rest t A B), row26856 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26858 h.agree (rest t A B), row26872 h.agree (rest t A B)⟩, ⟨row26889 h.agree (rest t A B), row26897 h.agree (rest t A B)⟩⟩, ⟨⟨row26898 h.agree (rest t A B), row26997 h.agree (rest t A B)⟩, ⟨row26998 h.agree (rest t A B), row26999 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27000 h.agree (rest t A B), row27002 h.agree (rest t A B)⟩, ⟨row27004 h.agree (rest t A B), row27006 h.agree (rest t A B)⟩⟩, ⟨⟨row27020 h.agree (rest t A B), row27024 h.agree (rest t A B)⟩, ⟨row27028 h.agree (rest t A B), row27036 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27047 h.agree (rest t A B), row27048 h.agree (rest t A B)⟩, ⟨row27133 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27134 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row27137 h.agree (rest t A B), row27138 h.agree (rest t A B)⟩, ⟨row27139 h.agree (rest t A B), row27140 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row27217 h.agree (rest t A B), row27218 h.agree (rest t A B)⟩, ⟨row27220 h.agree (rest t A B), row27221 h.agree (rest t A B)⟩⟩, ⟨⟨row27222 h.agree (rest t A B), row27223 h.agree (rest t A B)⟩, ⟨row27224 h.agree (rest t A B), row27318 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27319 h.agree (rest t A B), row27320 h.agree (rest t A B)⟩, ⟨row27322 h.agree (rest t A B), row27326 h.agree (rest t A B)⟩⟩, ⟨⟨row27329 h.agree (rest t A B), row27330 h.agree (rest t A B)⟩, ⟨row27333 h.agree (rest t A B), row27334 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27343 h.agree (rest t A B), row27344 h.agree (rest t A B)⟩, ⟨row27394 h.agree (rest t A B), row27453 h.agree (rest t A B)⟩⟩, ⟨⟨row27454 h.agree (rest t A B), row27455 h.agree (rest t A B)⟩, ⟨row27456 h.agree (rest t A B), row27460 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27462 h.agree (rest t A B), row27563 h.agree (rest t A B)⟩, ⟨row27564 h.agree (rest t A B), row27566 h.agree (rest t A B)⟩⟩, ⟨⟨row27568 h.agree (rest t A B), row27570 h.agree (rest t A B)⟩, ⟨row27675 h.agree (rest t A B), row27676 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row27677 h.agree (rest t A B), row27681 h.agree (rest t A B)⟩, ⟨row27685 h.agree (rest t A B), row27686 h.agree (rest t A B)⟩⟩, ⟨⟨row27692 h.agree (rest t A B), row27696 h.agree (rest t A B)⟩, ⟨row27811 h.agree (rest t A B), row27812 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27816 h.agree (rest t A B), row27817 h.agree (rest t A B)⟩, ⟨row27818 h.agree (rest t A B), row27819 h.agree (rest t A B)⟩⟩, ⟨⟨row27824 h.agree (rest t A B), row27826 h.agree (rest t A B)⟩, ⟨row27828 h.agree (rest t A B), row27829 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27830 h.agree (rest t A B), row27862 h.agree (rest t A B)⟩, ⟨row27969 h.agree (rest t A B), row27970 h.agree (rest t A B)⟩⟩, ⟨⟨row27971 h.agree (rest t A B), row27972 h.agree (rest t A B)⟩, ⟨row27973 h.agree (rest t A B), row27979 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27982 h.agree (rest t A B), row28003 h.agree (rest t A B)⟩, ⟨row28006 h.agree (rest t A B), row28105 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row28106 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row28107 h.agree (rest t A B)⟩, ⟨row28108 h.agree (rest t A B), row28109 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row28110 h.agree (rest t A B), row28111 h.agree (rest t A B)⟩, ⟨row28123 h.agree (rest t A B), row28203 h.agree (rest t A B)⟩⟩, ⟨⟨row28205 h.agree (rest t A B), row28206 h.agree (rest t A B)⟩, ⟨row28219 h.agree (rest t A B), row28230 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28234 h.agree (rest t A B), row28243 h.agree (rest t A B)⟩, ⟨row28337 h.agree (rest t A B), row28338 h.agree (rest t A B)⟩⟩, ⟨⟨row28339 h.agree (rest t A B), row28341 h.agree (rest t A B)⟩, ⟨row28345 h.agree (rest t A B), row28377 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row28469 h.agree (rest t A B), row28471 h.agree (rest t A B)⟩, ⟨row28472 h.agree (rest t A B), row28473 h.agree (rest t A B)⟩⟩, ⟨⟨row28475 h.agree (rest t A B), row28591 h.agree (rest t A B)⟩, ⟨row28592 h.agree (rest t A B), row28593 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28632 h.agree (rest t A B), row28723 h.agree (rest t A B)⟩, ⟨row28724 h.agree (rest t A B), row28725 h.agree (rest t A B)⟩⟩, ⟨⟨row28727 h.agree (rest t A B), row28731 h.agree (rest t A B)⟩, ⟨row28733 h.agree (rest t A B), row28737 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row28738 h.agree (rest t A B), row28826 h.agree (rest t A B)⟩, ⟨row28917 h.agree (rest t A B), row28921 h.agree (rest t A B)⟩⟩, ⟨⟨row28926 h.agree (rest t A B), row28930 h.agree (rest t A B)⟩, ⟨row28931 h.agree (rest t A B), row28932 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28941 h.agree (rest t A B), row29043 h.agree (rest t A B)⟩, ⟨row29044 h.agree (rest t A B), row29045 h.agree (rest t A B)⟩⟩, ⟨⟨row29051 h.agree (rest t A B), row29052 h.agree (rest t A B)⟩, ⟨row29056 h.agree (rest t A B), row29081 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29107 h.agree (rest t A B), row29177 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row29178 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row29179 h.agree (rest t A B)⟩⟩, ⟨⟨row29180 h.agree (rest t A B), row29181 h.agree (rest t A B)⟩, ⟨row29182 h.agree (rest t A B), row29183 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29184 h.agree (rest t A B), row29189 h.agree (rest t A B)⟩, ⟨row29190 h.agree (rest t A B), row29202 h.agree (rest t A B)⟩⟩, ⟨⟨row29261 h.agree (rest t A B), row29262 h.agree (rest t A B)⟩, ⟨row29263 h.agree (rest t A B), row29264 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row29265 h.agree (rest t A B), row29266 h.agree (rest t A B)⟩, ⟨row29355 h.agree (rest t A B), row29356 h.agree (rest t A B)⟩⟩, ⟨⟨row29359 h.agree (rest t A B), row29360 h.agree (rest t A B)⟩, ⟨row29363 h.agree (rest t A B), row29364 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29467 h.agree (rest t A B), row29468 h.agree (rest t A B)⟩, ⟨row29469 h.agree (rest t A B), row29470 h.agree (rest t A B)⟩⟩, ⟨⟨row29478 h.agree (rest t A B), row29480 h.agree (rest t A B)⟩, ⟨row29483 h.agree (rest t A B), row29484 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29589 h.agree (rest t A B), row29590 h.agree (rest t A B)⟩, ⟨row29591 h.agree (rest t A B), row29592 h.agree (rest t A B)⟩⟩, ⟨⟨row29594 h.agree (rest t A B), row29595 h.agree (rest t A B)⟩, ⟨row29630 h.agree (rest t A B), row29639 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29640 h.agree (rest t A B), row29695 h.agree (rest t A B)⟩, ⟨row29696 h.agree (rest t A B), row29697 h.agree (rest t A B)⟩⟩, ⟨⟨row29698 h.agree (rest t A B), row29703 h.agree (rest t A B)⟩, ⟨row29711 h.agree (rest t A B), row29712 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row29817 h.agree (rest t A B), row29818 h.agree (rest t A B)⟩, ⟨row29819 h.agree (rest t A B), row29820 h.agree (rest t A B)⟩⟩, ⟨⟨row29824 h.agree (rest t A B), row29825 h.agree (rest t A B)⟩, ⟨row29826 h.agree (rest t A B), row29827 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29832 h.agree (rest t A B), row29852 h.agree (rest t A B)⟩, ⟨row29864 h.agree (rest t A B), row29957 h.agree (rest t A B)⟩⟩, ⟨⟨row29958 h.agree (rest t A B), row29959 h.agree (rest t A B)⟩, ⟨row29960 h.agree (rest t A B), row29962 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29964 h.agree (rest t A B), row29965 h.agree (rest t A B)⟩, ⟨row29966 h.agree (rest t A B), row29970 h.agree (rest t A B)⟩⟩, ⟨⟨row29976 h.agree (rest t A B), row29998 h.agree (rest t A B)⟩, ⟨row30002 h.agree (rest t A B), row30101 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row30102 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30104 h.agree (rest t A B)⟩, ⟨row30117 h.agree (rest t A B), row30118 h.agree (rest t A B)⟩⟩, ⟨⟨row30141 h.agree (rest t A B), row30142 h.agree (rest t A B)⟩, ⟨row30220 h.agree (rest t A B), row30221 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row30229 h.agree (rest t A B), row30230 h.agree (rest t A B)⟩, ⟨row30321 h.agree (rest t A B), row30322 h.agree (rest t A B)⟩⟩, ⟨⟨row30324 h.agree (rest t A B), row30325 h.agree (rest t A B)⟩, ⟨row30326 h.agree (rest t A B), row30421 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30423 h.agree (rest t A B), row30424 h.agree (rest t A B)⟩, ⟨row30537 h.agree (rest t A B), row30538 h.agree (rest t A B)⟩⟩, ⟨⟨row30559 h.agree (rest t A B), row30560 h.agree (rest t A B)⟩, ⟨row30699 h.agree (rest t A B), row30700 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30701 h.agree (rest t A B), row30702 h.agree (rest t A B)⟩, ⟨row30851 h.agree (rest t A B), row30852 h.agree (rest t A B)⟩⟩, ⟨⟨row30853 h.agree (rest t A B), row30854 h.agree (rest t A B)⟩, ⟨row30860 h.agree (rest t A B), row30983 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30988 h.agree (rest t A B), row30992 h.agree (rest t A B)⟩, ⟨row30993 h.agree (rest t A B), row31011 h.agree (rest t A B)⟩⟩, ⟨⟨row31012 h.agree (rest t A B), row31103 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row31104 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row31108 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row31206 h.agree (rest t A B), row31216 h.agree (rest t A B)⟩, ⟨row31332 h.agree (rest t A B), row31478 h.agree (rest t A B)⟩⟩, ⟨⟨row31492 h.agree (rest t A B), row31646 h.agree (rest t A B)⟩, ⟨row31752 h.agree (rest t A B), row31882 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31888 h.agree (rest t A B), row32004 h.agree (rest t A B)⟩, ⟨row32136 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row32137 h.agree (rest t A B)⟩⟩, ⟨⟨row32138 h.agree (rest t A B), row32139 h.agree (rest t A B)⟩, ⟨row32140 h.agree (rest t A B), row32141 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row32142 h.agree (rest t A B), row32147 h.agree (rest t A B)⟩, ⟨row32148 h.agree (rest t A B), row32157 h.agree (rest t A B)⟩⟩, ⟨⟨row32158 h.agree (rest t A B), row32219 h.agree (rest t A B)⟩, ⟨row32220 h.agree (rest t A B), row32221 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32222 h.agree (rest t A B), row32223 h.agree (rest t A B)⟩, ⟨row32224 h.agree (rest t A B), row32313 h.agree (rest t A B)⟩⟩, ⟨⟨row32314 h.agree (rest t A B), row32315 h.agree (rest t A B)⟩, ⟨row32316 h.agree (rest t A B), row32317 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row32319 h.agree (rest t A B), row32323 h.agree (rest t A B)⟩, ⟨row32325 h.agree (rest t A B), row32326 h.agree (rest t A B)⟩⟩, ⟨⟨row32329 h.agree (rest t A B), row32330 h.agree (rest t A B)⟩, ⟨row32337 h.agree (rest t A B), row32363 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32364 h.agree (rest t A B), row32419 h.agree (rest t A B)⟩, ⟨row32420 h.agree (rest t A B), row32421 h.agree (rest t A B)⟩⟩, ⟨⟨row32423 h.agree (rest t A B), row32424 h.agree (rest t A B)⟩, ⟨row32427 h.agree (rest t A B), row32541 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row32542 h.agree (rest t A B), row32543 h.agree (rest t A B)⟩, ⟨row32546 h.agree (rest t A B), row32547 h.agree (rest t A B)⟩⟩, ⟨⟨row32653 h.agree (rest t A B), row32654 h.agree (rest t A B)⟩, ⟨row32655 h.agree (rest t A B), row32658 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32659 h.agree (rest t A B), row32660 h.agree (rest t A B)⟩, ⟨row32661 h.agree (rest t A B), row32662 h.agree (rest t A B)⟩⟩, ⟨⟨row32775 h.agree (rest t A B), row32776 h.agree (rest t A B)⟩, ⟨row32777 h.agree (rest t A B), row32778 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row32779 h.agree (rest t A B), row32780 h.agree (rest t A B)⟩, ⟨row32783 h.agree (rest t A B), row32784 h.agree (rest t A B)⟩⟩, ⟨⟨row32801 h.agree (rest t A B), row32809 h.agree (rest t A B)⟩, ⟨row32810 h.agree (rest t A B), row32813 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32814 h.agree (rest t A B), row32915 h.agree (rest t A B)⟩, ⟨row32916 h.agree (rest t A B), row32917 h.agree (rest t A B)⟩⟩, ⟨⟨row32923 h.agree (rest t A B), row32924 h.agree (rest t A B)⟩, ⟨row32926 h.agree (rest t A B), row32927 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row32929 h.agree (rest t A B), row32930 h.agree (rest t A B)⟩, ⟨row32953 h.agree (rest t A B), row32956 h.agree (rest t A B)⟩⟩, ⟨⟨row33059 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row33060 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row33073 h.agree (rest t A B), row33159 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row33161 h.agree (rest t A B), row33289 h.agree (rest t A B)⟩, ⟨row33393 h.agree (rest t A B), row33523 h.agree (rest t A B)⟩⟩, ⟨⟨row33524 h.agree (rest t A B), row33669 h.agree (rest t A B)⟩, ⟨row33670 h.agree (rest t A B), row33681 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row33682 h.agree (rest t A B), row33859 h.agree (rest t A B)⟩, ⟨row33860 h.agree (rest t A B), row33948 h.agree (rest t A B)⟩⟩, ⟨⟨row33949 h.agree (rest t A B), row33959 h.agree (rest t A B)⟩, ⟨row33962 h.agree (rest t A B), row34091 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row34093 h.agree (rest t A B), row34095 h.agree (rest t A B)⟩, ⟨row34101 h.agree (rest t A B), row34104 h.agree (rest t A B)⟩⟩, ⟨⟨row34105 h.agree (rest t A B), row34107 h.agree (rest t A B)⟩, ⟨row34210 h.agree (rest t A B), row34211 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row34212 h.agree (rest t A B), row34311 h.agree (rest t A B)⟩, ⟨row34312 h.agree (rest t A B), row34314 h.agree (rest t A B)⟩⟩, ⟨⟨row34315 h.agree (rest t A B), row34319 h.agree (rest t A B)⟩, ⟨row34323 h.agree (rest t A B), row34324 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row34325 h.agree (rest t A B), row34335 h.agree (rest t A B)⟩, ⟨row34475 h.agree (rest t A B), row34476 h.agree (rest t A B)⟩⟩, ⟨⟨row34478 h.agree (rest t A B), row34625 h.agree (rest t A B)⟩, ⟨row34626 h.agree (rest t A B), row34627 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row34629 h.agree (rest t A B), row34725 h.agree (rest t A B)⟩, ⟨row34726 h.agree (rest t A B), row34727 h.agree (rest t A B)⟩⟩, ⟨⟨row34728 h.agree (rest t A B), row34729 h.agree (rest t A B)⟩, ⟨row34841 h.agree (rest t A B), row34843 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row34845 h.agree (rest t A B), row34875 h.agree (rest t A B)⟩, ⟨row34879 h.agree (rest t A B), row34880 h.agree (rest t A B)⟩⟩, ⟨⟨row34973 h.agree (rest t A B), row34977 h.agree (rest t A B)⟩, ⟨row34978 h.agree (rest t A B), row34979 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row34982 h.agree (rest t A B), row35093 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row35094 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row35104 h.agree (rest t A B)⟩⟩, ⟨⟨row35198 h.agree (rest t A B), row35330 h.agree (rest t A B)⟩, ⟨row35438 h.agree (rest t A B), row35578 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row35686 h.agree (rest t A B), row35832 h.agree (rest t A B)⟩, ⟨row35938 h.agree (rest t A B), row36072 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨c36073 h, c36074 h⟩, ⟨c36075, c36076⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨c36077, c36080⟩, ⟨c36081, c36082⟩⟩, ⟨⟨c36084, c36085 h⟩, ⟨c36086, c36087 h⟩⟩⟩, ⟨⟨⟨c36088, c36089 h⟩, ⟨c36090, c36092⟩⟩, ⟨⟨c36093, c36096⟩, ⟨c36097, c36104 h⟩⟩⟩⟩, ⟨⟨⟨⟨c36105 h, c36106⟩, ⟨c36107, c36108⟩⟩, ⟨⟨c36111, c36112⟩, ⟨c36113, c36115⟩⟩⟩, ⟨⟨⟨c36117, c36119⟩, ⟨c36120 h, c36121⟩⟩, ⟨⟨c36123, c36124⟩, ⟨c36127, c36128⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36130, c36132⟩, ⟨c36134, c36135 h⟩⟩, ⟨⟨c36136 h, c36137⟩, ⟨c36138, c36140⟩⟩⟩, ⟨⟨⟨c36142, c36144⟩, ⟨c36146, c36148⟩⟩, ⟨⟨c36150, c36151 h⟩, ⟨c36152, c36154⟩⟩⟩⟩, ⟨⟨⟨⟨c36158, c36166 h⟩, ⟨c36167 h, c36168⟩⟩, ⟨⟨c36169, c36171⟩, ⟨c36173, c36175⟩⟩⟩, ⟨⟨⟨c36177, c36179⟩, ⟨c36181, c36182 h⟩⟩, ⟨⟨c36185, c36187⟩, ⟨c36189, c36197 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c36198 h, c36199⟩, ⟨c36201, c36205⟩⟩, ⟨⟨c36206, c36213 h⟩, ⟨c36217, c36220⟩⟩⟩, ⟨⟨⟨c36221, c36228 h⟩, ⟨c36229 h, c36230⟩⟩, ⟨⟨c36232, c36244 h⟩, ⟨c36248, c36251⟩⟩⟩⟩, ⟨⟨⟨⟨c36252, c36259 h⟩, ⟨c36261 h, c36263 h⟩⟩, ⟨⟨c36264 h, c36266⟩, ⟨c36270, c36279 h⟩⟩⟩, ⟨⟨⟨c36280, c36282⟩, ⟨c36286, c36294 h⟩⟩, ⟨⟨c36295 h, c36296⟩, ⟨c36297, c36299⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36301, c36305⟩, ⟨c36307, c36309⟩⟩, ⟨⟨c36310 h, c36313⟩, ⟨c36316, c36317⟩⟩⟩, ⟨⟨⟨c36325 h, c36326 h⟩, ⟨c36328, c36330⟩⟩, ⟨⟨c36332, c36333⟩, ⟨c36341 h, c36342⟩⟩⟩⟩, ⟨⟨⟨⟨c36345, c36346⟩, ⟨c36348, c36349⟩⟩, ⟨⟨c36356 h, c36357 h⟩, ⟨c36359, c36363⟩⟩⟩, ⟨⟨⟨c36365, c36367⟩, ⟨c36369, c36371⟩⟩, ⟨⟨c36372 h, c36373⟩, ⟨c36376, c36380⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c36387 h, c36389 h⟩, ⟨c36391 h, c36392 h⟩⟩, ⟨⟨c36393, c36402⟩, ⟨c36404, c36406⟩⟩⟩, ⟨⟨⟨c36407 h, c36408⟩, ⟨c36410, c36414⟩⟩, ⟨⟨c36422 h, c36423 h⟩, ⟨c36425, c36429⟩⟩⟩⟩, ⟨⟨⟨⟨c36433, c36435⟩, ⟨c36437, c36438 h⟩⟩, ⟨⟨c36441, c36445⟩, ⟨c36453 h, c36454 h⟩⟩⟩, ⟨⟨⟨c36455, c36456⟩, ⟨c36460, c36469 h⟩⟩, ⟨⟨c36471, c36472⟩, ⟨c36473, c36475⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36479, c36481⟩, ⟨c36483, c36484 h⟩⟩, ⟨⟨c36485 h, c36486⟩, ⟨c36493, c36500 h⟩⟩⟩, ⟨⟨⟨c36503, c36508⟩, ⟨c36515 h, c36516 h⟩⟩, ⟨⟨c36517, c36531 h⟩, ⟨c36532, c36533⟩⟩⟩⟩, ⟨⟨⟨⟨c36534, c36535⟩, ⟨c36537, c36539⟩⟩, ⟨⟨c36546 h, c36562 h⟩, ⟨c36563, c36565⟩⟩⟩, ⟨⟨⟨c36566, c36570⟩, ⟨c36577 h, c36578 h⟩⟩, ⟨⟨c36579 h, c36580 h⟩, ⟨c36582 h, c36583 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c36584 h, c36585 h⟩, ⟨c36586 h, c36587 h⟩⟩, ⟨⟨c36589 h, c36590 h⟩, ⟨c36591 h, c36592 h⟩⟩⟩, ⟨⟨⟨c36593, c36621⟩, ⟨c36622, c36624⟩⟩, ⟨⟨c36626, c36630⟩, ⟨c36631, c36632⟩⟩⟩⟩, ⟨⟨⟨⟨c36634, c36636⟩, ⟨c36637 h, c36638 h⟩⟩, ⟨⟨c36640, c36668⟩, ⟨c36669, c36670⟩⟩⟩, ⟨⟨⟨c36671, c36673⟩, ⟨c36676, c36677⟩⟩, ⟨⟨c36678, c36679⟩, ⟨c36681, c36683⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36684 h, c36685 h⟩, ⟨c36686 h, c36687⟩⟩, ⟨⟨c36716, c36718⟩, ⟨c36720, c36724⟩⟩⟩, ⟨⟨⟨c36726, c36728⟩, ⟨c36731 h, c36734⟩⟩, ⟨⟨c36762, c36763⟩, ⟨c36765, c36767⟩⟩⟩⟩, ⟨⟨⟨⟨c36771, c36773⟩, ⟨c36775, c36778 h⟩⟩, ⟨⟨c36779 h, c36784⟩, ⟨c36786, c36789⟩⟩⟩, ⟨⟨⟨c36790, c36793 h⟩, ⟨c36795, c36798⟩⟩, ⟨⟨c36803, c36810⟩, ⟨c36816, c36820⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c36822, c36825 h⟩, ⟨c36826 h, c36831⟩⟩, ⟨⟨c36833, c36836⟩, ⟨c36867, c36869⟩⟩⟩, ⟨⟨⟨c36873 h, c36875⟩, ⟨c36876, c36878⟩⟩, ⟨⟨c36879, c36880⟩, ⟨c36883 h, c36884 h⟩⟩⟩⟩, ⟨⟨⟨⟨c36885 h, c36886⟩, ⟨c36887, c36889⟩⟩, ⟨⟨c36890, c36891⟩, ⟨c36894 h, c36895 h⟩⟩⟩, ⟨⟨⟨c36896 h, c36897⟩, ⟨c36898, c36901 h⟩⟩, ⟨⟨c36904 h, c36906⟩, ⟨c36913, c36920⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36924, c36926⟩, ⟨c36928, c36930⟩⟩, ⟨⟨c36933, c36934⟩, ⟨c36935, c36936⟩⟩⟩, ⟨⟨⟨c36938, c36941 h⟩, ⟨c36944, c36972⟩⟩, ⟨⟨c36973, c36974⟩, ⟨c36975, c36977⟩⟩⟩⟩, ⟨⟨⟨⟨c36980, c36981⟩, ⟨c36982, c36983⟩⟩, ⟨⟨c36985, c36988 h⟩, ⟨c36990 h, c36991⟩⟩⟩, ⟨⟨⟨c37020, c37022⟩, ⟨c37024, c37028⟩⟩, ⟨⟨c37030, c37032⟩, ⟨c37035 h, c37038⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c37067, c37069⟩, ⟨c37071, c37075⟩⟩, ⟨⟨c37077, c37079⟩, ⟨c37082 h, c37088⟩⟩⟩, ⟨⟨⟨c37096, c37101⟩, ⟨c37131 h, c37135⟩⟩, ⟨⟨c37137, c37143⟩, ⟨c37145, c37148⟩⟩⟩⟩, ⟨⟨⟨⟨c37178 h, c37179⟩, ⟨c37180, c37181⟩⟩, ⟨⟨c37182, c37184⟩, ⟨c37185, c37187 h⟩⟩⟩, ⟨⟨⟨c37188 h, c37189 h⟩, ⟨c37190, c37191⟩⟩, ⟨⟨c37192, c37193⟩, ⟨c37195, c37196⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c37198 h, c37199 h⟩, ⟨c37200 h, c37201⟩⟩, ⟨⟨c37202, c37204⟩, ⟨c37206, c37207⟩⟩⟩, ⟨⟨⟨c37210, c37212⟩, ⟨c37214, c37215⟩⟩, ⟨⟨c37217, c37218⟩, ⟨c37219, c37224 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37225, c37232⟩, ⟨c37239, c37244⟩⟩, ⟨⟨c37245 h, c37247 h⟩, ⟨c37251, c37253⟩⟩⟩, ⟨⟨⟨c37254, c37259⟩, ⟨c37261, c37264⟩⟩, ⟨⟨c37265, c37266⟩, ⟨c37271 h, c37274 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c37275, c37282⟩, ⟨c37291, c37294 h⟩⟩, ⟨⟨c37295, c37296⟩, ⟨c37298, c37300⟩⟩⟩, ⟨⟨⟨c37301, c37303⟩, ⟨c37304, c37306⟩⟩, ⟨⟨c37308, c37310⟩, ⟨c37311, c37312⟩⟩⟩⟩, ⟨⟨⟨⟨c37315 h, c37316⟩, ⟨c37319, c37326⟩⟩, ⟨⟨c37333, c37338⟩, ⟨c37339 h, c37340 h⟩⟩⟩, ⟨⟨⟨c37341 h, c37343⟩, ⟨c37347, c37348⟩⟩, ⟨⟨c37351, c37353⟩, ⟨c37355, c37358⟩⟩⟩⟩⟩, c37388 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104100
