import Section6Pilot.Attach39587
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch14
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39587
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39587 Attach39587 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 821 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,2,4,6⟩
  | 824 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,1,2⟩
  | 830 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,1,2⟩
  | 833 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩
  | 839 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩
  | 842 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩
  | 857 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩
  | 863 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩
  | 866 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩
  | 869 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,4,2⟩
  | 870 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,6,4,2⟩ 1
  | 871 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,6,4,2⟩ 6
  | 872 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,2,1,6⟩
  | 875 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,6,4,2⟩
  | 878 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,2,1,6⟩
  | 881 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,6⟩
  | 884 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,1⟩
  | 885 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,1⟩ 2
  | 886 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,1⟩ 6
  | 887 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,6⟩
  | 890 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,1⟩
  | 893 => endFull t A B {0,3,5} {1,2,6} 4 1
  | 900 => ordFull t A {0,3,5} {1,2,6} 4 2
  | 901 => ordFull t A {0,3,5} {1,2,6} 4 6
  | 902 => endFull t B A {0,3,5} {1,2,6} 4 1
  | 903 => endC1 t A {0,3,5} {1,2,6} 4 1
  | 904 => endC2 t B A {0,3,5} {1,2,6} 4 1 0
  | 905 => endC2 t B A {0,3,5} {1,2,6} 4 1 3
  | 906 => endC2 t B A {0,3,5} {1,2,6} 4 1 5
  | 907 => False
  | 908 => endC3b t B A {0,3,5} {1,2,6} 4 1
  | 909 => ordFull t B {0,3,5} {1,2,6} 4 2
  | 910 => ordFull t B {0,3,5} {1,2,6} 4 6
  | 911 => ordFull t A {1,2,6} {0,3,5} 4 0
  | 912 => endFull t A B {1,2,6} {0,3,5} 4 3
  | 913 => endC1 t B {1,2,6} {0,3,5} 4 3
  | 914 => endC2 t A B {1,2,6} {0,3,5} 4 3 1
  | 915 => endC2 t A B {1,2,6} {0,3,5} 4 3 2
  | 916 => endC2 t A B {1,2,6} {0,3,5} 4 3 6
  | 917 => False
  | 918 => endC3b t A B {1,2,6} {0,3,5} 4 3
  | 919 => ordFull t A {1,2,6} {0,3,5} 4 5
  | 920 => ordFull t B {1,2,6} {0,3,5} 4 0
  | 921 => endFull t B A {1,2,6} {0,3,5} 4 3
  | 928 => ordFull t B {1,2,6} {0,3,5} 4 5
  | 929 => ordFull t A {0,4,5} {1,2,6} 3 1
  | 930 => endFull t A B {0,4,5} {1,2,6} 3 2
  | 937 => ordFull t A {0,4,5} {1,2,6} 3 6
  | 938 => ordFull t B {0,4,5} {1,2,6} 3 1
  | 939 => endFull t B A {0,4,5} {1,2,6} 3 2
  | 946 => ordFull t B {0,4,5} {1,2,6} 3 6
  | 947 => ordFull t A {1,2,6} {0,4,5} 3 0
  | 948 => endFull t A B {1,2,6} {0,4,5} 3 4
  | 949 => endC1 t B {1,2,6} {0,4,5} 3 4
  | 950 => endC2 t A B {1,2,6} {0,4,5} 3 4 1
  | 951 => endC2 t A B {1,2,6} {0,4,5} 3 4 2
  | 952 => endC2 t A B {1,2,6} {0,4,5} 3 4 6
  | 953 => False
  | 954 => endC3b t A B {1,2,6} {0,4,5} 3 4
  | 955 => ordFull t A {1,2,6} {0,4,5} 3 5
  | 956 => ordFull t B {1,2,6} {0,4,5} 3 0
  | 957 => endFull t B A {1,2,6} {0,4,5} 3 4
  | 964 => ordFull t B {1,2,6} {0,4,5} 3 5
  | 974 => ordFull t B {0,3,5} {2,4,6} 1 2
  | 975 => endFull t B A {0,3,5} {2,4,6} 1 4
  | 982 => ordFull t B {0,3,5} {2,4,6} 1 6
  | 983 => ordFull t A {2,4,6} {0,3,5} 1 3
  | 984 => ordFull t B {2,4,6} {0,3,5} 1 3
  | 985 => ordFull t A {0,4,5} {1,3,6} 2 1
  | 986 => endFull t A B {0,4,5} {1,3,6} 2 3
  | 993 => ordFull t A {0,4,5} {1,3,6} 2 6
  | 1003 => ordFull t A {1,3,6} {0,4,5} 2 4
  | 1004 => ordFull t B {1,3,6} {0,4,5} 2 4
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39587.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach39587.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach39587.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach39587.val Selector.valuation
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

private theorem aux821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 821 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,2,4,6⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 821 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,1,2⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,1,2⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

private theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

private theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

private theorem aux857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 857 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 857 (by decide)]
  rfl

private theorem aux863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 863 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 863 (by decide)]
  rfl

private theorem aux866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 866 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 866 (by decide)]
  rfl

private theorem aux869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 869 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,4,2⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 869 (by decide)]
  rfl

private theorem aux870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 870 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,6,4,2⟩ 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 870 (by decide)]
  rfl

private theorem aux871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 871 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,6,4,2⟩ 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 871 (by decide)]
  rfl

private theorem aux872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 872 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,2,1,6⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 872 (by decide)]
  rfl

private theorem aux875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 875 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,6,4,2⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 875 (by decide)]
  rfl

private theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,2,1,6⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

private theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,6⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

private theorem aux884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 884 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,1⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 884 (by decide)]
  rfl

private theorem aux885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 885 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,1⟩ 2 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 885 (by decide)]
  rfl

private theorem aux886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 886 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,1⟩ 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 886 (by decide)]
  rfl

private theorem aux887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 887 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,6⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 887 (by decide)]
  rfl

private theorem aux890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 890 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,1⟩ := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 890 (by decide)]
  rfl

private theorem aux893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 893 ↔ endFull t A B {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 893 (by decide)]
  rfl

private theorem aux900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 900 ↔ ordFull t A {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 900 (by decide)]
  rfl

private theorem aux901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 901 ↔ ordFull t A {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 901 (by decide)]
  rfl

private theorem aux902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 902 ↔ endFull t B A {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 902 (by decide)]
  rfl

private theorem aux903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 903 ↔ endC1 t A {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 903 (by decide)]
  rfl

private theorem aux904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 904 ↔ endC2 t B A {0,3,5} {1,2,6} 4 1 0 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 904 (by decide)]
  rfl

private theorem aux905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 905 ↔ endC2 t B A {0,3,5} {1,2,6} 4 1 3 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 905 (by decide)]
  rfl

private theorem aux906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 906 ↔ endC2 t B A {0,3,5} {1,2,6} 4 1 5 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 906 (by decide)]
  rfl

private theorem aux907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 907 ↔ False := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 907 (by decide)]
  rfl

private theorem aux908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 908 ↔ endC3b t B A {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 908 (by decide)]
  rfl

private theorem aux909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 909 ↔ ordFull t B {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 909 (by decide)]
  rfl

private theorem aux910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 910 ↔ ordFull t B {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 910 (by decide)]
  rfl

private theorem aux911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 911 ↔ ordFull t A {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 911 (by decide)]
  rfl

private theorem aux912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 912 ↔ endFull t A B {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 912 (by decide)]
  rfl

private theorem aux913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 913 ↔ endC1 t B {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 913 (by decide)]
  rfl

private theorem aux914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 914 ↔ endC2 t A B {1,2,6} {0,3,5} 4 3 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 914 (by decide)]
  rfl

private theorem aux915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 915 ↔ endC2 t A B {1,2,6} {0,3,5} 4 3 2 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 915 (by decide)]
  rfl

private theorem aux916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 916 ↔ endC2 t A B {1,2,6} {0,3,5} 4 3 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 916 (by decide)]
  rfl

private theorem aux917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 917 ↔ False := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 917 (by decide)]
  rfl

private theorem aux918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 918 ↔ endC3b t A B {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 918 (by decide)]
  rfl

private theorem aux919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 919 ↔ ordFull t A {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 919 (by decide)]
  rfl

private theorem aux920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 920 ↔ ordFull t B {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 920 (by decide)]
  rfl

private theorem aux921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 921 ↔ endFull t B A {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 921 (by decide)]
  rfl

private theorem aux928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 928 ↔ ordFull t B {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 928 (by decide)]
  rfl

private theorem aux929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 929 ↔ ordFull t A {0,4,5} {1,2,6} 3 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 929 (by decide)]
  rfl

private theorem aux930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 930 ↔ endFull t A B {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 930 (by decide)]
  rfl

private theorem aux937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 937 ↔ ordFull t A {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 937 (by decide)]
  rfl

private theorem aux938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 938 ↔ ordFull t B {0,4,5} {1,2,6} 3 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 938 (by decide)]
  rfl

private theorem aux939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 939 ↔ endFull t B A {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 939 (by decide)]
  rfl

private theorem aux946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 946 ↔ ordFull t B {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 946 (by decide)]
  rfl

private theorem aux947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 947 ↔ ordFull t A {1,2,6} {0,4,5} 3 0 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 947 (by decide)]
  rfl

private theorem aux948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 948 ↔ endFull t A B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 948 (by decide)]
  rfl

private theorem aux949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 949 ↔ endC1 t B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 949 (by decide)]
  rfl

private theorem aux950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 950 ↔ endC2 t A B {1,2,6} {0,4,5} 3 4 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 950 (by decide)]
  rfl

private theorem aux951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 951 ↔ endC2 t A B {1,2,6} {0,4,5} 3 4 2 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 951 (by decide)]
  rfl

private theorem aux952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 952 ↔ endC2 t A B {1,2,6} {0,4,5} 3 4 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 952 (by decide)]
  rfl

private theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ False := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

private theorem aux954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 954 ↔ endC3b t A B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 954 (by decide)]
  rfl

private theorem aux955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 955 ↔ ordFull t A {1,2,6} {0,4,5} 3 5 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 955 (by decide)]
  rfl

private theorem aux956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 956 ↔ ordFull t B {1,2,6} {0,4,5} 3 0 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 956 (by decide)]
  rfl

private theorem aux957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 957 ↔ endFull t B A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 957 (by decide)]
  rfl

private theorem aux964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 964 ↔ ordFull t B {1,2,6} {0,4,5} 3 5 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 964 (by decide)]
  rfl

private theorem aux974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 974 ↔ ordFull t B {0,3,5} {2,4,6} 1 2 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 974 (by decide)]
  rfl

private theorem aux975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 975 ↔ endFull t B A {0,3,5} {2,4,6} 1 4 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 975 (by decide)]
  rfl

private theorem aux982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 982 ↔ ordFull t B {0,3,5} {2,4,6} 1 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 982 (by decide)]
  rfl

private theorem aux983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 983 ↔ ordFull t A {2,4,6} {0,3,5} 1 3 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 983 (by decide)]
  rfl

private theorem aux984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 984 ↔ ordFull t B {2,4,6} {0,3,5} 1 3 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 984 (by decide)]
  rfl

private theorem aux985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 985 ↔ ordFull t A {0,4,5} {1,3,6} 2 1 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 985 (by decide)]
  rfl

private theorem aux986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 986 ↔ endFull t A B {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 986 (by decide)]
  rfl

private theorem aux993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 993 ↔ ordFull t A {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 993 (by decide)]
  rfl

private theorem aux1003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1003 ↔ ordFull t A {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 1003 (by decide)]
  rfl

private theorem aux1004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1004 ↔ ordFull t B {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach39587.val Selector.valuation
  rw [Membership.selector 1004 (by decide)]
  rfl

private theorem c35706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 2 → ¬ v t A B 47 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 46 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 2 → ¬ v t A B 47 → ¬ v t A B 1 → ¬ v t A B 821 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,2,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 46 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux821.mpr h3)

private theorem c35708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.paint ⟨1,2,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux821.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 39 → ¬ v t A B 824 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,1,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 38 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux824.mpr h3)

private theorem c35724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat false 118 [0, 1, 2, 3, 4, 3, 4] (TradeIndex.paint ⟨4,6,1,2⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux824.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,1,2⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux824.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c35737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 132 → ¬ v t A B 177 → ¬ v t A B 133 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 46 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 132 → ¬ v t A B 133 → ¬ v t A B 169 → ¬ v t A B 830 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,1,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 38 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux830.mpr h3)

private theorem c35755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 249 → False := by
  intro p deny
  exact deny ((litPat true 118 [0, 1, 2, 3, 4, 3, 4] (TradeIndex.paint ⟨4,6,1,2⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux830.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,1,2⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux830.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c35768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 4 → ¬ v t A B 29 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 4 → ¬ v t A B 29 → ¬ v t A B 1 → ¬ v t A B 833 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux833.mpr h3)

private theorem c35771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c35775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux833.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c35799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 134 → ¬ v t A B 159 → ¬ v t A B 137 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 134 → ¬ v t A B 159 → ¬ v t A B 131 → ¬ v t A B 839 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux839.mpr h3)

private theorem c35801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux839.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 134 → ¬ v t A B 137 → ¬ v t A B 141 → ¬ v t A B 842 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux842.mpr h3)

private theorem c35818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 251 → False := by
  intro p deny
  exact deny ((litPat true 120 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux842.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c35822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 179 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux842.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c35838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 12 → ¬ v t A B 87 → ¬ v t A B 13 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide)
    ((litPat false 11 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 86 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 142 → ¬ v t A B 217 → ¬ v t A B 143 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 11 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 86 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 14 → ¬ v t A B 25 → ¬ v t A B 17 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide)
    ((litPat false 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 14 → ¬ v t A B 25 → ¬ v t A B 11 → ¬ v t A B 857 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux857.mpr h3)

private theorem c35904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat false 92 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c35908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat false 88 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux857.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c35931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 144 → ¬ v t A B 155 → ¬ v t A B 147 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 144 → ¬ v t A B 155 → ¬ v t A B 141 → ¬ v t A B 863 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux863.mpr h3)

private theorem c35933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 223 → False := by
  intro p deny
  exact deny ((litPat true 92 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c35939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 219 → False := by
  intro p deny
  exact deny ((litPat true 88 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux863.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c35947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 144 → ¬ v t A B 147 → ¬ v t A B 131 → ¬ v t A B 866 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 16 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux866.mpr h3)

private theorem c35948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat true 116 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c35953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 220 → False := by
  intro p deny
  exact deny ((litPat true 89 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux866.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c35970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 38 → ¬ v t A B 40 → ¬ v t A B 45 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,2,4⟩) h (by decide) (by decide)
    ((litPat false 37 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 39 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 44 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 38 → ¬ v t A B 40 → ¬ v t A B 1 → ¬ v t A B 869 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,4,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 37 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 39 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,4,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux869.mpr h3)

private theorem c35974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat false 110 [0, 1, 2, 3, 4, 0, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux869.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c35978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat false 97 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux869.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c35981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.armFace ⟨1,6,4,2⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux870.mp p).1)

private theorem c35983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.armFace ⟨1,6,4,2⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux871.mp p).1)

private theorem c35985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 870 → ¬ v t A B 871 → ¬ v t A B 131 → False := by
  intro p n0 n1 nb
  rcases (aux869.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux870.mpr hp)
  · exact n1 (aux871.mpr hq)

private theorem c35986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 38 → ¬ v t A B 45 → ¬ v t A B 39 → ¬ v t A B 872 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,2,1,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 37 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 44 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 38 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux872.mpr h3)

private theorem c35988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat false 104 [0, 1, 2, 3, 2, 3, 4] (TradeIndex.paint ⟨4,2,1,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux872.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c35992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat false 101 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨4,2,1,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux872.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 168 → ¬ v t A B 170 → ¬ v t A B 175 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide)
    ((litPat true 37 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 39 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 44 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c36002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 168 → ¬ v t A B 170 → ¬ v t A B 131 → ¬ v t A B 875 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,4,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 37 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 39 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,4,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux875.mpr h3)

private theorem c36004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 246 → False := by
  intro p deny
  exact deny ((litPat true 115 [0, 1, 2, 3, 4, 3, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux875.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 241 → False := by
  intro p deny
  exact deny ((litPat true 110 [0, 1, 2, 3, 4, 0, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux875.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c36008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 232 → False := by
  intro p deny
  exact deny ((litPat true 101 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux875.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 228 → False := by
  intro p deny
  exact deny ((litPat true 97 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux875.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 168 → ¬ v t A B 175 → ¬ v t A B 169 → ¬ v t A B 878 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,2,1,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 37 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 44 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 38 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux878.mpr h3)

private theorem c36018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 170 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.paint ⟨4,2,1,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux878.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 235 → False := by
  intro p deny
  exact deny ((litPat true 104 [0, 1, 2, 3, 2, 3, 4] (TradeIndex.paint ⟨4,2,1,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux878.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 232 → False := by
  intro p deny
  exact deny ((litPat true 101 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨4,2,1,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux878.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 59 → ¬ v t A B 86 → ¬ v t A B 60 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide)
    ((litPat false 58 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 85 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 59 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c36033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 59 → ¬ v t A B 86 → ¬ v t A B 58 → ¬ v t A B 881 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 58 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 85 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 57 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux881.mpr h3)

private theorem c36034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.paint ⟨3,1,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux881.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 59 → ¬ v t A B 60 → ¬ v t A B 11 → ¬ v t A B 884 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 58 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 59 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux884.mpr h3)

private theorem c36049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat false 111 [0, 1, 2, 3, 4, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c36053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c36055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 1, 3, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux884.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c36058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 885 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat false 84 [0, 1, 2, 3, 0, 0, 1] (TradeIndex.armFace ⟨2,6,3,1⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux885.mp p).1)

private theorem c36060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.armFace ⟨2,6,3,1⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux886.mp p).1)

private theorem c36062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 885 → ¬ v t A B 886 → ¬ v t A B 141 → False := by
  intro p n0 n1 nb
  rcases (aux884.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux885.mpr hp)
  · exact n1 (aux886.mpr hq)

private theorem c36063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 189 → ¬ v t A B 216 → ¬ v t A B 190 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 58 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 85 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 59 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c36064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 189 → ¬ v t A B 216 → ¬ v t A B 188 → ¬ v t A B 887 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 58 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 85 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 57 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux887.mpr h3)

private theorem c36065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 190 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.paint ⟨3,1,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux887.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 189 → ¬ v t A B 190 → ¬ v t A B 141 → ¬ v t A B 890 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 58 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 59 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux890.mpr h3)

private theorem c36082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 242 → False := by
  intro p deny
  exact deny ((litPat true 111 [0, 1, 2, 3, 4, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux890.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c36094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 65 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat false 71 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,0,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,5⟩) h (by decide) (by decide) ((litPat false 64 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,0,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 195 → ¬ v t A B 202 → False := by
  intro p deny
  exact deny ((litPat true 71 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,0,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,5⟩) h.flip (by decide) (by decide) ((litPat true 64 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,0,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 66 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat false 98 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,5⟩) h (by decide) (by decide) ((litPat false 65 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 196 → ¬ v t A B 229 → False := by
  intro p deny
  exact deny ((litPat true 98 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,5⟩) h.flip (by decide) (by decide) ((litPat true 65 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 1 → ¬ v t A B 45 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 44 2 {0,3,5} {1,2,6} 4 1 2 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c36103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 131 → ¬ v t A B 175 → ¬ v t A B 133 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 44 2 {0,3,5} {1,2,6} 4 1 2 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c36104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 1 → ¬ v t A B 25 → ¬ v t A B 7 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 24 6 {1,2,6} {0,3,5} 4 3 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 3, 1] rfl (by decide +kernel))

private theorem c36105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 131 → ¬ v t A B 155 → ¬ v t A B 137 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 24 6 {1,2,6} {0,3,5} 4 3 0 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 3, 1] rfl (by decide +kernel))

private theorem c36106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 11 → ¬ v t A B 86 → ¬ v t A B 13 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 85 12 {0,4,5} {1,2,6} 3 2 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 3] rfl (by decide +kernel))

private theorem c36107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 141 → ¬ v t A B 216 → ¬ v t A B 143 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 85 12 {0,4,5} {1,2,6} 3 2 1 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 3] rfl (by decide +kernel))

private theorem c36108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 11 → ¬ v t A B 29 → ¬ v t A B 17 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 28 16 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c36109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 141 → ¬ v t A B 159 → ¬ v t A B 147 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 28 16 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c36114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 893 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := (aux893.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 25 → False := by
  intro p deny
  have mem := ((aux900.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 24 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := ((aux900.mp p).2.1 3 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth false 110 (by decide) [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux900.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 25 → False := by
  intro p deny
  have mem := ((aux901.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 24 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux901.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 1 → ¬ v t A B 893 → ¬ v t A B 900 → ¬ v t A B 901 → ¬ v t A B 46 → False := by
  intro p na893 na900 na901 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth false 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39587 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39587 4 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na893 (aux893.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39587 4 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na900 (aux900.mpr hand)
    · exact na901 (aux901.mpr hand)

private theorem c36161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 902 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := (aux902.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 903 → ¬ v t A B 39 → False := by
  intro p deny
  have mem := aux903.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 1) = {2,4,6} by decide] at mem
  exact deny ((litBoth false 38 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 904 → ¬ v t A B 39 → ¬ v t A B 103 → False := by
  intro p
  have hw := (aux904.mp p).2.2
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 1) = Joint.decode 84 by decide,
      show ({0,3,5} : Finset V).erase 0 = Joint.decode 40 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 84 40 2)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [39, 103] (by decide +kernel) hw

private theorem c36167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 905 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := (aux905.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 906 → ¬ v t A B 39 → ¬ v t A B 42 → False := by
  intro p
  have hw := (aux906.mp p).2.2
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 1) = Joint.decode 84 by decide,
      show ({0,3,5} : Finset V).erase 5 = Joint.decode 9 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 84 9 2)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [39, 42] (by decide +kernel) hw

private theorem c36175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 151 → False := by
  intro p; exact (aux907.mp p).elim

private theorem c36182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 908 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := ((aux908.mp p).1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 902 → ¬ v t A B 903 → ¬ v t A B 904 → ¬ v t A B 905 → ¬ v t A B 906 → ¬ v t A B 907 → ¬ v t A B 908 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux902.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux903.mpr h1)
  · have hcases : ∀ d ∈ ({0,3,5} : Finset V), d = 0 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux904.mpr h2)
    · exact n2b (aux905.mpr h2)
    · exact n2c (aux906.mpr h2)
  · exact n3b (aux908.mpr h3)

private theorem c36190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 909 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := ((aux909.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 24 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 909 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := ((aux909.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 909 → ¬ v t A B 241 → False := by
  intro p deny
  have mem := ((aux909.mp p).2.1 3 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 110 (by decide) [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 909 → ¬ v t A B 137 → False := by
  intro p deny
  have mem := ((aux909.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := (aux910.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := ((aux910.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 24 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := ((aux910.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 137 → False := by
  intro p deny
  have mem := ((aux910.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → v t A B 132 → ¬ v t A B 163 → False := by
  intro p hd deny
  have htr : triple t B {0,3,5} (({1,2,6} : Finset V).erase 6) {4,6} := by
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
        show ({4,6} : Finset V) = {4,6} by decide]
    exact (litTriple true 1 (by decide) [0, 1, 1, 0, 2, 0, 2] rfl {0,3,5} {1,2} {4,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle true 32 (by decide) [0, 1, 1, 2, 3, 4, 1] rfl {1,2,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux910.mp p).2.2 htr))

private theorem c36205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 131 → ¬ v t A B 902 → ¬ v t A B 909 → ¬ v t A B 910 → ¬ v t A B 176 → False := by
  intro p na902 na909 na910 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth true 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39587 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39587 4 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na902 (aux902.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39587 4 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na909 (aux909.mpr hand)
    · exact na910 (aux910.mpr hand)

private theorem c36209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 911 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := ((aux911.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 912 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux912.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := aux913.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = {0,4,5} by decide] at mem
  exact deny ((litBoth true 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 914 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := (aux914.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 914 → ¬ v t A B 141 → ¬ v t A B 189 → ¬ v t A B 216 → False := by
  intro p
  have hw := (aux914.mp p).2.2
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 49 by decide,
      show ({1,2,6} : Finset V).erase 1 = Joint.decode 68 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 49 68 8)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [141, 189, 216] (by decide +kernel) hw

private theorem c36221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 915 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := (aux915.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 110 (by decide) [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 916 → ¬ v t A B 141 → ¬ v t A B 142 → ¬ v t A B 143 → False := by
  intro p
  have hw := (aux916.mp p).2.2
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 49 by decide,
      show ({1,2,6} : Finset V).erase 6 = Joint.decode 6 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 49 6 8)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [141, 142, 143] (by decide +kernel) hw

private theorem c36228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 917 → ¬ v t A B 46 → False := by
  intro p; exact (aux917.mp p).elim

private theorem c36229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 917 → ¬ v t A B 111 → False := by
  intro p; exact (aux917.mp p).elim

private theorem c36235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 918 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := ((aux918.mp p).1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 918 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := ((aux918.mp p).1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 110 (by decide) [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 912 → ¬ v t A B 913 → ¬ v t A B 914 → ¬ v t A B 915 → ¬ v t A B 916 → ¬ v t A B 917 → ¬ v t A B 918 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux912.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux913.mpr h1)
  · have hcases : ∀ d ∈ ({1,2,6} : Finset V), d = 1 ∨ d = 2 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux914.mpr h2)
    · exact n2b (aux915.mpr h2)
    · exact n2c (aux916.mpr h2)
  · exact n3b (aux918.mpr h3)

private theorem c36245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := ((aux919.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 1 → ¬ v t A B 911 → ¬ v t A B 912 → ¬ v t A B 919 → ¬ v t A B 25 → False := by
  intro p na911 na912 na919 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth false 24 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {1,2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na912 (aux912.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na911 (aux911.mpr hand)
    · exact na919 (aux919.mpr hand)

private theorem c36253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 1 → ¬ v t A B 911 → ¬ v t A B 912 → ¬ v t A B 919 → ¬ v t A B 21 → False := by
  intro p na911 na912 na919 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na912 (aux912.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na911 (aux911.mpr hand)
    · exact na919 (aux919.mpr hand)

private theorem c36254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 1 → ¬ v t A B 911 → ¬ v t A B 912 → ¬ v t A B 919 → ¬ v t A B 7 → False := by
  intro p na911 na912 na919 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth false 6 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na912 (aux912.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na911 (aux911.mpr hand)
    · exact na919 (aux919.mpr hand)

private theorem c36256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := ((aux920.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux920.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux920.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 921 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := (aux921.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := ((aux928.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux928.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux928.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 131 → ¬ v t A B 920 → ¬ v t A B 921 → ¬ v t A B 928 → ¬ v t A B 151 → False := by
  intro p na920 na921 na928 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na921 (aux921.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na920 (aux920.mpr hand)
    · exact na928 (aux928.mpr hand)

private theorem c36303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 29 → False := by
  intro p deny
  have mem := ((aux929.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 28 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux929.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := ((aux929.mp p).2.1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 111 (by decide) [0, 1, 2, 3, 4, 0, 2] rfl {0,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux929.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → v t A B 59 → ¬ v t A B 33 → False := by
  intro p hd deny
  have htr : triple t A {0,4,5} (({1,2,6} : Finset V).erase 1) {3,1} := by
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
        show ({3,1} : Finset V) = {1,3} by decide]
    exact (litTriple false 58 (by decide) [0, 1, 2, 1, 0, 0, 2] rfl {0,4,5} {2,6} {1,3} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 32 (by decide) [0, 1, 1, 2, 3, 4, 1] rfl {1,2,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux929.mp p).2.2 htr))

private theorem c36310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 930 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := (aux930.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux937.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 29 → False := by
  intro p deny
  have mem := ((aux937.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 28 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux937.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux937.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → v t A B 12 → ¬ v t A B 33 → False := by
  intro p hd deny
  have htr : triple t A {0,4,5} (({1,2,6} : Finset V).erase 6) {3,6} := by
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
        show ({3,6} : Finset V) = {3,6} by decide]
    exact (litTriple false 11 (by decide) [0, 1, 1, 2, 0, 0, 2] rfl {0,4,5} {1,2} {3,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 32 (by decide) [0, 1, 1, 2, 3, 4, 1] rfl {1,2,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux937.mp p).2.2 htr))

private theorem c36347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 11 → ¬ v t A B 929 → ¬ v t A B 930 → ¬ v t A B 937 → ¬ v t A B 85 → False := by
  intro p na929 na930 na937 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth false 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39587 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39587 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na930 (aux930.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39587 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na929 (aux929.mpr hand)
    · exact na937 (aux937.mpr hand)

private theorem c36350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux938.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 28 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := ((aux938.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 242 → False := by
  intro p deny
  have mem := ((aux938.mp p).2.1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 111 (by decide) [0, 1, 2, 3, 4, 0, 2] rfl {0,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := ((aux938.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 939 → ¬ v t A B 215 → False := by
  intro p deny
  have mem := (aux939.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux946.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 28 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := ((aux946.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := ((aux946.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 141 → ¬ v t A B 938 → ¬ v t A B 939 → ¬ v t A B 946 → ¬ v t A B 215 → False := by
  intro p na938 na939 na946 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth true 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39587 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39587 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na939 (aux939.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39587 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na938 (aux938.mpr hand)
    · exact na946 (aux946.mpr hand)

private theorem c36397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux947.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 85 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux947.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux947.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 948 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux948.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := aux949.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = {0,3,5} by decide] at mem
  exact deny ((litBoth true 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 950 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := (aux950.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 111 (by decide) [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 951 → ¬ v t A B 131 → ¬ v t A B 168 → ¬ v t A B 175 → False := by
  intro p
  have hw := (aux951.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 2 = Joint.decode 66 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 41 66 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [131, 168, 175] (by decide +kernel) hw

private theorem c36414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 952 → ¬ v t A B 131 → ¬ v t A B 132 → ¬ v t A B 133 → False := by
  intro p
  have hw := (aux952.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 6 = Joint.decode 6 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 41 6 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [131, 132, 133] (by decide +kernel) hw

private theorem c36415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 112 → False := by
  intro p; exact (aux953.mp p).elim

private theorem c36422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := ((aux954.mp p).1 1 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 111 (by decide) [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 948 → ¬ v t A B 949 → ¬ v t A B 950 → ¬ v t A B 951 → ¬ v t A B 952 → ¬ v t A B 953 → ¬ v t A B 954 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux948.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux949.mpr h1)
  · have hcases : ∀ d ∈ ({1,2,6} : Finset V), d = 1 ∨ d = 2 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux950.mpr h2)
    · exact n2b (aux951.mpr h2)
    · exact n2c (aux952.mpr h2)
  · exact n3b (aux954.mpr h3)

private theorem c36432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := (aux955.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux955.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux955.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 11 → ¬ v t A B 947 → ¬ v t A B 948 → ¬ v t A B 955 → ¬ v t A B 21 → False := by
  intro p na947 na948 na955 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39587 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na948 (aux948.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na947 (aux947.mpr hand)
    · exact na955 (aux955.mpr hand)

private theorem c36446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 956 → ¬ v t A B 215 → False := by
  intro p deny
  have mem := ((aux956.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 957 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := (aux957.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 215 → False := by
  intro p deny
  have mem := ((aux964.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 141 → ¬ v t A B 956 → ¬ v t A B 957 → ¬ v t A B 964 → ¬ v t A B 151 → False := by
  intro p na956 na957 na964 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39587 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na957 (aux957.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na956 (aux956.mpr hand)
    · exact na964 (aux964.mpr hand)

private theorem c36538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 233 → False := by
  intro p deny
  have mem := ((aux974.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 102 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 975 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := (aux975.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 233 → False := by
  intro p deny
  have mem := ((aux982.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 102 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 169 → ¬ v t A B 974 → ¬ v t A B 975 → ¬ v t A B 982 → ¬ v t A B 176 → False := by
  intro p na974 na975 na982 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 38 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth true 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39587 1 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39587 1 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na975 (aux975.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39587 1 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na974 (aux974.mpr hand)
    · exact na982 (aux982.mpr hand)

private theorem c36584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 99 → False := by
  intro p deny
  have mem := (aux983.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 98 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 47 → False := by
  intro p deny
  have mem := ((aux983.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 46 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := ((aux983.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := ((aux983.mp p).2.1 4 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 111 (by decide) [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 40 → False := by
  intro p deny
  have mem := ((aux983.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 39 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {2,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 39 → ¬ v t A B 983 → ¬ v t A B 103 → False := by
  intro p na983 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 38 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth false 102 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na983 (aux983.mpr hand)

private theorem c36593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 39 → ¬ v t A B 983 → ¬ v t A B 99 → False := by
  intro p na983 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 38 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth false 98 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na983 (aux983.mpr hand)

private theorem c36594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 39 → ¬ v t A B 983 → ¬ v t A B 42 → False := by
  intro p na983 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 38 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth false 41 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na983 (aux983.mpr hand)

private theorem c36595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 984 → ¬ v t A B 229 → False := by
  intro p deny
  have mem := (aux984.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 98 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 984 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := ((aux984.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 46 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 984 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := ((aux984.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 984 → ¬ v t A B 242 → False := by
  intro p deny
  have mem := ((aux984.mp p).2.1 4 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 111 (by decide) [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 984 → ¬ v t A B 170 → False := by
  intro p deny
  have mem := ((aux984.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 39 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {2,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 169 → ¬ v t A B 984 → ¬ v t A B 233 → False := by
  intro p na984 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 38 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth true 102 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na984 (aux984.mpr hand)

private theorem c36604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 169 → ¬ v t A B 984 → ¬ v t A B 229 → False := by
  intro p na984 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 38 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth true 98 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na984 (aux984.mpr hand)

private theorem c36605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 169 → ¬ v t A B 984 → ¬ v t A B 172 → False := by
  intro p na984 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 38 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth true 41 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39587 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39587 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na984 (aux984.mpr hand)

private theorem c36607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := ((aux985.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 75 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux985.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 60 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 986 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := (aux986.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 993 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := ((aux993.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 75 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 993 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux993.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 60 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 58 → ¬ v t A B 985 → ¬ v t A B 986 → ¬ v t A B 993 → ¬ v t A B 85 → False := by
  intro p na985 na986 na993 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 57 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth false 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39587 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39587 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na986 (aux986.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39587 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na985 (aux985.mpr hand)
    · exact na993 (aux993.mpr hand)

private theorem c36700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := (aux1003.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 71 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux1003.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 86 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux1003.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := ((aux1003.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 110 (by decide) [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 60 → False := by
  intro p deny
  have mem := ((aux1003.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 59 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 58 → ¬ v t A B 1003 → ¬ v t A B 76 → False := by
  intro p na1003 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 57 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth false 75 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39587 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1003 (aux1003.mpr hand)

private theorem c36709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 58 → ¬ v t A B 1003 → ¬ v t A B 72 → False := by
  intro p na1003 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 57 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth false 71 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39587 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1003 (aux1003.mpr hand)

private theorem c36710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 58 → ¬ v t A B 1003 → ¬ v t A B 61 → False := by
  intro p na1003 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 57 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth false 60 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39587 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1003 (aux1003.mpr hand)

private theorem c36711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1004 → ¬ v t A B 202 → False := by
  intro p deny
  have mem := (aux1004.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1004 → ¬ v t A B 217 → False := by
  intro p deny
  have mem := ((aux1004.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 86 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1004 → ¬ v t A B 215 → False := by
  intro p deny
  have mem := ((aux1004.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 84 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1004 → ¬ v t A B 241 → False := by
  intro p deny
  have mem := ((aux1004.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 110 (by decide) [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1004 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := ((aux1004.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 59 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 188 → ¬ v t A B 1004 → ¬ v t A B 206 → False := by
  intro p na1004 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 57 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth true 75 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39587 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1004 (aux1004.mpr hand)

private theorem c36720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 188 → ¬ v t A B 1004 → ¬ v t A B 202 → False := by
  intro p na1004 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 57 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth true 71 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39587 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1004 (aux1004.mpr hand)

private theorem c36721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39587) : v t A B 188 → ¬ v t A B 1004 → ¬ v t A B 191 → False := by
  intro p na1004 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 57 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth true 60 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39587 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39587 2 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1004 (aux1004.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39587 i j = true) : False := by
  have agree : Realizes G t 39587 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39587 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39587.unsat (v t A B) (show R39587.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 6 (by decide), no 10 (by decide)⟩, ⟨no 11 (by decide), no 12 (by decide)⟩⟩⟩, ⟨⟨⟨no 13 (by decide), no 16 (by decide)⟩, ⟨no 20 (by decide), no 24 (by decide)⟩⟩, ⟨⟨no 26 (by decide), no 28 (by decide)⟩, ⟨no 32 (by decide), no 37 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 38 (by decide), no 39 (by decide)⟩, ⟨no 41 (by decide), no 44 (by decide)⟩⟩, ⟨⟨no 45 (by decide), no 46 (by decide)⟩, ⟨no 48 (by decide), no 49 (by decide)⟩⟩⟩, ⟨⟨⟨no 53 (by decide), no 57 (by decide)⟩, ⟨no 58 (by decide), no 59 (by decide)⟩⟩, ⟨⟨no 60 (by decide), no 71 (by decide)⟩, ⟨no 72 (by decide), no 75 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 77 (by decide), no 84 (by decide)⟩, ⟨no 85 (by decide), no 86 (by decide)⟩⟩, ⟨⟨no 88 (by decide), no 89 (by decide)⟩, ⟨no 92 (by decide), no 97 (by decide)⟩⟩⟩, ⟨⟨⟨no 98 (by decide), no 101 (by decide)⟩, ⟨no 102 (by decide), no 103 (by decide)⟩⟩, ⟨⟨no 104 (by decide), no 110 (by decide)⟩, ⟨no 111 (by decide), no 115 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 116 (by decide), no 118 (by decide)⟩, ⟨no 120 (by decide), row606 h.agree (rest t A B)⟩⟩, ⟨⟨row612 h.agree (rest t A B), row613 h.agree (rest t A B)⟩, ⟨row714 h.agree (rest t A B), row720 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row721 h.agree (rest t A B), row734 h.agree (rest t A B)⟩, ⟨row820 h.agree (rest t A B), row821 h.agree (rest t A B)⟩⟩, ⟨⟨row826 h.agree (rest t A B), row828 h.agree (rest t A B)⟩, ⟨row848 h.agree (rest t A B), row962 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row965 h.agree (rest t A B), row968 h.agree (rest t A B)⟩, ⟨row974 h.agree (rest t A B), row976 h.agree (rest t A B)⟩⟩, ⟨⟨row1156 h.agree (rest t A B), row1157 h.agree (rest t A B)⟩, ⟨row1164 h.agree (rest t A B), row1278 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1286 h.agree (rest t A B), row1302 h.agree (rest t A B)⟩, ⟨row1303 h.agree (rest t A B), row1310 h.agree (rest t A B)⟩⟩, ⟨⟨row1426 h.agree (rest t A B), row1427 h.agree (rest t A B)⟩, ⟨row1524 h.agree (rest t A B), row1526 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1532 h.agree (rest t A B), row1534 h.agree (rest t A B)⟩, ⟨row1535 h.agree (rest t A B), row1582 h.agree (rest t A B)⟩⟩, ⟨⟨row1682 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1683 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1684 h.agree (rest t A B), row1690 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1697 h.agree (rest t A B), row1792 h.agree (rest t A B)⟩, ⟨row1794 h.agree (rest t A B), row1805 h.agree (rest t A B)⟩⟩, ⟨⟨row1932 h.agree (rest t A B), row1933 h.agree (rest t A B)⟩, ⟨row1936 h.agree (rest t A B), row2042 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2050 h.agree (rest t A B), row2052 h.agree (rest t A B)⟩, ⟨row2075 h.agree (rest t A B), row2234 h.agree (rest t A B)⟩⟩, ⟨⟨row2242 h.agree (rest t A B), row2249 h.agree (rest t A B)⟩, ⟨row2358 h.agree (rest t A B), row2366 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2367 h.agree (rest t A B), row2465 h.agree (rest t A B)⟩, ⟨row2468 h.agree (rest t A B), row2488 h.agree (rest t A B)⟩⟩, ⟨⟨row2602 h.agree (rest t A B), row2604 h.agree (rest t A B)⟩, ⟨row2609 h.agree (rest t A B), row2610 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2658 h.agree (rest t A B), row2760 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2761 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2762 h.agree (rest t A B)⟩⟩, ⟨⟨row2763 h.agree (rest t A B), row2764 h.agree (rest t A B)⟩, ⟨row2765 h.agree (rest t A B), row2770 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2862 h.agree (rest t A B), row2863 h.agree (rest t A B)⟩, ⟨row2864 h.agree (rest t A B), row2865 h.agree (rest t A B)⟩⟩, ⟨⟨row2867 h.agree (rest t A B), row2870 h.agree (rest t A B)⟩, ⟨row2872 h.agree (rest t A B), row2886 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2887 h.agree (rest t A B), row2889 h.agree (rest t A B)⟩, ⟨row2890 h.agree (rest t A B), row2998 h.agree (rest t A B)⟩⟩, ⟨⟨row2999 h.agree (rest t A B), row3004 h.agree (rest t A B)⟩, ⟨row3005 h.agree (rest t A B), row3010 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3012 h.agree (rest t A B), row3013 h.agree (rest t A B)⟩, ⟨row3104 h.agree (rest t A B), row3105 h.agree (rest t A B)⟩⟩, ⟨⟨row3106 h.agree (rest t A B), row3107 h.agree (rest t A B)⟩, ⟨row3108 h.agree (rest t A B), row3110 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3111 h.agree (rest t A B), row3113 h.agree (rest t A B)⟩, ⟨row3115 h.agree (rest t A B), row3116 h.agree (rest t A B)⟩⟩, ⟨⟨row3117 h.agree (rest t A B), row3142 h.agree (rest t A B)⟩, ⟨row3152 h.agree (rest t A B), row3153 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3276 h.agree (rest t A B), row3277 h.agree (rest t A B)⟩, ⟨row3282 h.agree (rest t A B), row3283 h.agree (rest t A B)⟩⟩, ⟨⟨row3306 h.agree (rest t A B), row3307 h.agree (rest t A B)⟩, ⟨row3422 h.agree (rest t A B), row3424 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3425 h.agree (rest t A B), row3429 h.agree (rest t A B)⟩, ⟨row3431 h.agree (rest t A B), row3438 h.agree (rest t A B)⟩⟩, ⟨⟨row3456 h.agree (rest t A B), row3457 h.agree (rest t A B)⟩, ⟨row3576 h.agree (rest t A B), row3580 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3581 h.agree (rest t A B), row3586 h.agree (rest t A B)⟩, ⟨row3678 h.agree (rest t A B), row3679 h.agree (rest t A B)⟩⟩, ⟨⟨row3681 h.agree (rest t A B), row3682 h.agree (rest t A B)⟩, ⟨row3683 h.agree (rest t A B), row3796 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row3797 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3798 h.agree (rest t A B)⟩, ⟨row3799 h.agree (rest t A B), row3800 h.agree (rest t A B)⟩⟩, ⟨⟨row3801 h.agree (rest t A B), row3898 h.agree (rest t A B)⟩, ⟨row3899 h.agree (rest t A B), row3900 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3901 h.agree (rest t A B), row3921 h.agree (rest t A B)⟩, ⟨row3922 h.agree (rest t A B), row3923 h.agree (rest t A B)⟩⟩, ⟨⟨row3924 h.agree (rest t A B), row3925 h.agree (rest t A B)⟩, ⟨row4034 h.agree (rest t A B), row4035 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4039 h.agree (rest t A B), row4040 h.agree (rest t A B)⟩, ⟨row4041 h.agree (rest t A B), row4042 h.agree (rest t A B)⟩⟩, ⟨⟨row4052 h.agree (rest t A B), row4060 h.agree (rest t A B)⟩, ⟨row4061 h.agree (rest t A B), row4068 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4180 h.agree (rest t A B), row4181 h.agree (rest t A B)⟩, ⟨row4182 h.agree (rest t A B), row4183 h.agree (rest t A B)⟩⟩, ⟨⟨row4187 h.agree (rest t A B), row4188 h.agree (rest t A B)⟩, ⟨row4189 h.agree (rest t A B), row4190 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4191 h.agree (rest t A B), row4328 h.agree (rest t A B)⟩, ⟨row4329 h.agree (rest t A B), row4334 h.agree (rest t A B)⟩⟩, ⟨⟨row4335 h.agree (rest t A B), row4340 h.agree (rest t A B)⟩, ⟨row4341 h.agree (rest t A B), row4342 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4343 h.agree (rest t A B), row4434 h.agree (rest t A B)⟩, ⟨row4435 h.agree (rest t A B), row4436 h.agree (rest t A B)⟩⟩, ⟨⟨row4437 h.agree (rest t A B), row4442 h.agree (rest t A B)⟩, ⟨row4443 h.agree (rest t A B), row4444 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4446 h.agree (rest t A B), row4453 h.agree (rest t A B)⟩, ⟨row4461 h.agree (rest t A B), row4474 h.agree (rest t A B)⟩⟩, ⟨⟨row4475 h.agree (rest t A B), row4610 h.agree (rest t A B)⟩, ⟨row4611 h.agree (rest t A B), row4612 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4613 h.agree (rest t A B), row4616 h.agree (rest t A B)⟩, ⟨row4617 h.agree (rest t A B), row4714 h.agree (rest t A B)⟩⟩, ⟨⟨row4715 h.agree (rest t A B), row4716 h.agree (rest t A B)⟩, ⟨row4717 h.agree (rest t A B), row4832 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row4833 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4834 h.agree (rest t A B)⟩, ⟨row4836 h.agree (rest t A B), row4837 h.agree (rest t A B)⟩⟩, ⟨⟨row4838 h.agree (rest t A B), row4839 h.agree (rest t A B)⟩, ⟨row4938 h.agree (rest t A B), row4939 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4940 h.agree (rest t A B), row4941 h.agree (rest t A B)⟩, ⟨row5049 h.agree (rest t A B), row5050 h.agree (rest t A B)⟩⟩, ⟨⟨row5051 h.agree (rest t A B), row5054 h.agree (rest t A B)⟩, ⟨row5055 h.agree (rest t A B), row5056 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5058 h.agree (rest t A B), row5084 h.agree (rest t A B)⟩, ⟨row5085 h.agree (rest t A B), row5109 h.agree (rest t A B)⟩⟩, ⟨⟨row5208 h.agree (rest t A B), row5209 h.agree (rest t A B)⟩, ⟨row5216 h.agree (rest t A B), row5217 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5298 h.agree (rest t A B), row5299 h.agree (rest t A B)⟩, ⟨row5300 h.agree (rest t A B), row5301 h.agree (rest t A B)⟩⟩, ⟨⟨row5305 h.agree (rest t A B), row5307 h.agree (rest t A B)⟩, ⟨row5308 h.agree (rest t A B), row5309 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5452 h.agree (rest t A B), row5453 h.agree (rest t A B)⟩, ⟨row5456 h.agree (rest t A B), row5461 h.agree (rest t A B)⟩⟩, ⟨⟨row5466 h.agree (rest t A B), row5471 h.agree (rest t A B)⟩, ⟨row5485 h.agree (rest t A B), row5492 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5493 h.agree (rest t A B), row5500 h.agree (rest t A B)⟩, ⟨row5501 h.agree (rest t A B), row5614 h.agree (rest t A B)⟩⟩, ⟨⟨row5615 h.agree (rest t A B), row5617 h.agree (rest t A B)⟩, ⟨row5639 h.agree (rest t A B), row5640 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5641 h.agree (rest t A B), row5754 h.agree (rest t A B)⟩, ⟨row5755 h.agree (rest t A B), row5756 h.agree (rest t A B)⟩⟩, ⟨⟨row5757 h.agree (rest t A B), row5862 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5863 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5866 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5958 h.agree (rest t A B), row6074 h.agree (rest t A B)⟩, ⟨row6078 h.agree (rest t A B), row6196 h.agree (rest t A B)⟩⟩, ⟨⟨row6212 h.agree (rest t A B), row6400 h.agree (rest t A B)⟩, ⟨row6402 h.agree (rest t A B), row6414 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6544 h.agree (rest t A B), row6556 h.agree (rest t A B)⟩, ⟨row6670 h.agree (rest t A B), row6672 h.agree (rest t A B)⟩⟩, ⟨⟨row6796 h.agree (rest t A B), row6934 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6936 h.agree (rest t A B), row6937 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6938 h.agree (rest t A B), row6939 h.agree (rest t A B)⟩, ⟨row6940 h.agree (rest t A B), row6942 h.agree (rest t A B)⟩⟩, ⟨⟨row6943 h.agree (rest t A B), row6954 h.agree (rest t A B)⟩, ⟨row7042 h.agree (rest t A B), row7045 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7048 h.agree (rest t A B), row7049 h.agree (rest t A B)⟩, ⟨row7050 h.agree (rest t A B), row7051 h.agree (rest t A B)⟩⟩, ⟨⟨row7054 h.agree (rest t A B), row7056 h.agree (rest t A B)⟩, ⟨row7057 h.agree (rest t A B), row7062 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7217 h.agree (rest t A B), row7220 h.agree (rest t A B)⟩, ⟨row7221 h.agree (rest t A B), row7314 h.agree (rest t A B)⟩⟩, ⟨⟨row7315 h.agree (rest t A B), row7316 h.agree (rest t A B)⟩, ⟨row7319 h.agree (rest t A B), row7320 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7321 h.agree (rest t A B), row7323 h.agree (rest t A B)⟩, ⟨row7374 h.agree (rest t A B), row7375 h.agree (rest t A B)⟩⟩, ⟨⟨row7472 h.agree (rest t A B), row7473 h.agree (rest t A B)⟩, ⟨row7476 h.agree (rest t A B), row7477 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7484 h.agree (rest t A B), row7485 h.agree (rest t A B)⟩, ⟨row7614 h.agree (rest t A B), row7615 h.agree (rest t A B)⟩⟩, ⟨⟨row7618 h.agree (rest t A B), row7619 h.agree (rest t A B)⟩, ⟨row7620 h.agree (rest t A B), row7621 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7752 h.agree (rest t A B), row7753 h.agree (rest t A B)⟩, ⟨row7760 h.agree (rest t A B), row7761 h.agree (rest t A B)⟩⟩, ⟨⟨row7872 h.agree (rest t A B), row7873 h.agree (rest t A B)⟩, ⟨row7882 h.agree (rest t A B), row7883 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7988 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7989 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7990 h.agree (rest t A B), row7994 h.agree (rest t A B)⟩⟩, ⟨⟨row7995 h.agree (rest t A B), row8006 h.agree (rest t A B)⟩, ⟨row8091 h.agree (rest t A B), row8092 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8093 h.agree (rest t A B), row8095 h.agree (rest t A B)⟩, ⟨row8096 h.agree (rest t A B), row8097 h.agree (rest t A B)⟩⟩, ⟨⟨row8100 h.agree (rest t A B), row8102 h.agree (rest t A B)⟩, ⟨row8104 h.agree (rest t A B), row8122 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8135 h.agree (rest t A B), row8280 h.agree (rest t A B)⟩, ⟨row8281 h.agree (rest t A B), row8284 h.agree (rest t A B)⟩⟩, ⟨⟨row8285 h.agree (rest t A B), row8286 h.agree (rest t A B)⟩, ⟨row8287 h.agree (rest t A B), row8303 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row8384 h.agree (rest t A B), row8385 h.agree (rest t A B)⟩, ⟨row8386 h.agree (rest t A B), row8387 h.agree (rest t A B)⟩⟩, ⟨⟨row8391 h.agree (rest t A B), row8393 h.agree (rest t A B)⟩, ⟨row8394 h.agree (rest t A B), row8395 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8528 h.agree (rest t A B), row8529 h.agree (rest t A B)⟩, ⟨row8534 h.agree (rest t A B), row8535 h.agree (rest t A B)⟩⟩, ⟨⟨row8540 h.agree (rest t A B), row8644 h.agree (rest t A B)⟩, ⟨row8645 h.agree (rest t A B), row8647 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8654 h.agree (rest t A B), row8655 h.agree (rest t A B)⟩, ⟨row8662 h.agree (rest t A B), row8784 h.agree (rest t A B)⟩⟩, ⟨⟨row8785 h.agree (rest t A B), row8790 h.agree (rest t A B)⟩, ⟨row8791 h.agree (rest t A B), row8798 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8799 h.agree (rest t A B), row8924 h.agree (rest t A B)⟩, ⟨row8925 h.agree (rest t A B), row8928 h.agree (rest t A B)⟩⟩, ⟨⟨row8929 h.agree (rest t A B), row9036 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9037 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9042 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9043 h.agree (rest t A B), row9136 h.agree (rest t A B)⟩, ⟨row9137 h.agree (rest t A B), row9270 h.agree (rest t A B)⟩⟩, ⟨⟨row9271 h.agree (rest t A B), row9404 h.agree (rest t A B)⟩, ⟨row9405 h.agree (rest t A B), row9508 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9511 h.agree (rest t A B), row9522 h.agree (rest t A B)⟩, ⟨row9670 h.agree (rest t A B), row9671 h.agree (rest t A B)⟩⟩, ⟨⟨row9810 h.agree (rest t A B), row9811 h.agree (rest t A B)⟩, ⟨row9996 h.agree (rest t A B), row9998 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9999 h.agree (rest t A B), row10094 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10095 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10096 h.agree (rest t A B)⟩⟩, ⟨⟨row10097 h.agree (rest t A B), row10099 h.agree (rest t A B)⟩, ⟨row10119 h.agree (rest t A B), row10196 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10197 h.agree (rest t A B), row10202 h.agree (rest t A B)⟩, ⟨row10208 h.agree (rest t A B), row10209 h.agree (rest t A B)⟩⟩, ⟨⟨row10211 h.agree (rest t A B), row10230 h.agree (rest t A B)⟩, ⟨row10231 h.agree (rest t A B), row10386 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10387 h.agree (rest t A B), row10388 h.agree (rest t A B)⟩, ⟨row10389 h.agree (rest t A B), row10390 h.agree (rest t A B)⟩⟩, ⟨⟨row10391 h.agree (rest t A B), row10392 h.agree (rest t A B)⟩, ⟨row10393 h.agree (rest t A B), row10396 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10490 h.agree (rest t A B), row10492 h.agree (rest t A B)⟩, ⟨row10493 h.agree (rest t A B), row10495 h.agree (rest t A B)⟩⟩, ⟨⟨row10496 h.agree (rest t A B), row10497 h.agree (rest t A B)⟩, ⟨row10498 h.agree (rest t A B), row10499 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10501 h.agree (rest t A B), row10541 h.agree (rest t A B)⟩, ⟨row10634 h.agree (rest t A B), row10635 h.agree (rest t A B)⟩⟩, ⟨⟨row10640 h.agree (rest t A B), row10641 h.agree (rest t A B)⟩, ⟨row10750 h.agree (rest t A B), row10751 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10760 h.agree (rest t A B), row10761 h.agree (rest t A B)⟩, ⟨row10766 h.agree (rest t A B), row10890 h.agree (rest t A B)⟩⟩, ⟨⟨row10891 h.agree (rest t A B), row10896 h.agree (rest t A B)⟩, ⟨row10897 h.agree (rest t A B), row10904 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11030 h.agree (rest t A B), row11031 h.agree (rest t A B)⟩, ⟨row11034 h.agree (rest t A B), row11142 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11143 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11144 h.agree (rest t A B)⟩, ⟨row11145 h.agree (rest t A B), row11146 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11147 h.agree (rest t A B), row11148 h.agree (rest t A B)⟩, ⟨row11150 h.agree (rest t A B), row11151 h.agree (rest t A B)⟩⟩, ⟨⟨row11158 h.agree (rest t A B), row11159 h.agree (rest t A B)⟩, ⟨row11250 h.agree (rest t A B), row11252 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11256 h.agree (rest t A B), row11257 h.agree (rest t A B)⟩, ⟨row11258 h.agree (rest t A B), row11259 h.agree (rest t A B)⟩⟩, ⟨⟨row11260 h.agree (rest t A B), row11262 h.agree (rest t A B)⟩, ⟨row11263 h.agree (rest t A B), row11265 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11272 h.agree (rest t A B), row11283 h.agree (rest t A B)⟩, ⟨row11284 h.agree (rest t A B), row11285 h.agree (rest t A B)⟩⟩, ⟨⟨row11424 h.agree (rest t A B), row11425 h.agree (rest t A B)⟩, ⟨row11428 h.agree (rest t A B), row11429 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row11520 h.agree (rest t A B), row11521 h.agree (rest t A B)⟩, ⟨row11522 h.agree (rest t A B), row11523 h.agree (rest t A B)⟩⟩, ⟨⟨row11525 h.agree (rest t A B), row11526 h.agree (rest t A B)⟩, ⟨row11527 h.agree (rest t A B), row11528 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11529 h.agree (rest t A B), row11530 h.agree (rest t A B)⟩, ⟨row11531 h.agree (rest t A B), row11537 h.agree (rest t A B)⟩⟩, ⟨⟨row11539 h.agree (rest t A B), row11545 h.agree (rest t A B)⟩, ⟨row11580 h.agree (rest t A B), row11581 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11680 h.agree (rest t A B), row11681 h.agree (rest t A B)⟩, ⟨row11684 h.agree (rest t A B), row11685 h.agree (rest t A B)⟩⟩, ⟨⟨row11692 h.agree (rest t A B), row11693 h.agree (rest t A B)⟩, ⟨row11700 h.agree (rest t A B), row11822 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11823 h.agree (rest t A B), row11826 h.agree (rest t A B)⟩, ⟨row11827 h.agree (rest t A B), row11829 h.agree (rest t A B)⟩⟩, ⟨⟨row11960 h.agree (rest t A B), row11961 h.agree (rest t A B)⟩, ⟨row11968 h.agree (rest t A B), row11969 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12080 h.agree (rest t A B), row12081 h.agree (rest t A B)⟩, ⟨row12090 h.agree (rest t A B), row12091 h.agree (rest t A B)⟩⟩, ⟨⟨row12196 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12197 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12202 h.agree (rest t A B), row12203 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12298 h.agree (rest t A B), row12299 h.agree (rest t A B)⟩, ⟨row12402 h.agree (rest t A B), row12403 h.agree (rest t A B)⟩⟩, ⟨⟨row12552 h.agree (rest t A B), row12553 h.agree (rest t A B)⟩, ⟨row12671 h.agree (rest t A B), row12696 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12832 h.agree (rest t A B), row12833 h.agree (rest t A B)⟩, ⟨row12944 h.agree (rest t A B), row12973 h.agree (rest t A B)⟩⟩, ⟨⟨row13126 h.agree (rest t A B), row13145 h.agree (rest t A B)⟩, ⟨row13254 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13255 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row13256 h.agree (rest t A B), row13257 h.agree (rest t A B)⟩, ⟨row13258 h.agree (rest t A B), row13376 h.agree (rest t A B)⟩⟩, ⟨⟨row13377 h.agree (rest t A B), row13383 h.agree (rest t A B)⟩, ⟨row13384 h.agree (rest t A B), row13385 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13387 h.agree (rest t A B), row13527 h.agree (rest t A B)⟩, ⟨row13529 h.agree (rest t A B), row13534 h.agree (rest t A B)⟩⟩, ⟨⟨row13535 h.agree (rest t A B), row13537 h.agree (rest t A B)⟩, ⟨row13543 h.agree (rest t A B), row13544 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13676 h.agree (rest t A B), row13677 h.agree (rest t A B)⟩, ⟨row13788 h.agree (rest t A B), row13789 h.agree (rest t A B)⟩⟩, ⟨⟨row13898 h.agree (rest t A B), row13899 h.agree (rest t A B)⟩, ⟨row13911 h.agree (rest t A B), row13918 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13919 h.agree (rest t A B), row14034 h.agree (rest t A B)⟩, ⟨row14035 h.agree (rest t A B), row14039 h.agree (rest t A B)⟩⟩, ⟨⟨row14046 h.agree (rest t A B), row14047 h.agree (rest t A B)⟩, ⟨row14107 h.agree (rest t A B), row14174 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14175 h.agree (rest t A B), row14248 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14249 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14252 h.agree (rest t A B)⟩⟩, ⟨⟨row14340 h.agree (rest t A B), row14434 h.agree (rest t A B)⟩, ⟨row14568 h.agree (rest t A B), row14674 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14788 h.agree (rest t A B), row14936 h.agree (rest t A B)⟩, ⟨row15132 h.agree (rest t A B), row15218 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row15222 h.agree (rest t A B), row15223 h.agree (rest t A B)⟩, ⟨row15227 h.agree (rest t A B), row15300 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15355 h.agree (rest t A B), row15432 h.agree (rest t A B)⟩, ⟨row15433 h.agree (rest t A B), row15534 h.agree (rest t A B)⟩⟩, ⟨⟨row15535 h.agree (rest t A B), row15644 h.agree (rest t A B)⟩, ⟨row15649 h.agree (rest t A B), row15758 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15761 h.agree (rest t A B), row15931 h.agree (rest t A B)⟩, ⟨row15946 h.agree (rest t A B), row16078 h.agree (rest t A B)⟩⟩, ⟨⟨row16099 h.agree (rest t A B), row16188 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16189 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16190 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16191 h.agree (rest t A B), row16192 h.agree (rest t A B)⟩, ⟨row16193 h.agree (rest t A B), row16194 h.agree (rest t A B)⟩⟩, ⟨⟨row16195 h.agree (rest t A B), row16196 h.agree (rest t A B)⟩, ⟨row16197 h.agree (rest t A B), row16205 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row16212 h.agree (rest t A B), row16213 h.agree (rest t A B)⟩, ⟨row16292 h.agree (rest t A B), row16293 h.agree (rest t A B)⟩⟩, ⟨⟨row16298 h.agree (rest t A B), row16299 h.agree (rest t A B)⟩, ⟨row16300 h.agree (rest t A B), row16301 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16310 h.agree (rest t A B), row16318 h.agree (rest t A B)⟩, ⟨row16319 h.agree (rest t A B), row16396 h.agree (rest t A B)⟩⟩, ⟨⟨row16397 h.agree (rest t A B), row16400 h.agree (rest t A B)⟩, ⟨row16401 h.agree (rest t A B), row16404 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16405 h.agree (rest t A B), row16426 h.agree (rest t A B)⟩, ⟨row16500 h.agree (rest t A B), row16501 h.agree (rest t A B)⟩⟩, ⟨⟨row16502 h.agree (rest t A B), row16503 h.agree (rest t A B)⟩, ⟨row16514 h.agree (rest t A B), row16518 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16519 h.agree (rest t A B), row16521 h.agree (rest t A B)⟩, ⟨row16654 h.agree (rest t A B), row16655 h.agree (rest t A B)⟩⟩, ⟨⟨row16656 h.agree (rest t A B), row16657 h.agree (rest t A B)⟩, ⟨row16676 h.agree (rest t A B), row16684 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16782 h.agree (rest t A B), row16783 h.agree (rest t A B)⟩, ⟨row16784 h.agree (rest t A B), row16786 h.agree (rest t A B)⟩⟩, ⟨⟨row16787 h.agree (rest t A B), row16788 h.agree (rest t A B)⟩, ⟨row16789 h.agree (rest t A B), row16793 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16800 h.agree (rest t A B), row16915 h.agree (rest t A B)⟩, ⟨row16917 h.agree (rest t A B), row16918 h.agree (rest t A B)⟩⟩, ⟨⟨row16919 h.agree (rest t A B), row16920 h.agree (rest t A B)⟩, ⟨row16921 h.agree (rest t A B), row16922 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16926 h.agree (rest t A B), row16927 h.agree (rest t A B)⟩, ⟨row17046 h.agree (rest t A B), row17047 h.agree (rest t A B)⟩⟩, ⟨⟨row17048 h.agree (rest t A B), row17049 h.agree (rest t A B)⟩, ⟨row17052 h.agree (rest t A B), row17053 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17055 h.agree (rest t A B), row17058 h.agree (rest t A B)⟩, ⟨row17059 h.agree (rest t A B), row17063 h.agree (rest t A B)⟩⟩, ⟨⟨row17065 h.agree (rest t A B), row17066 h.agree (rest t A B)⟩, ⟨row17067 h.agree (rest t A B), row17072 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row17080 h.agree (rest t A B), row17084 h.agree (rest t A B)⟩, ⟨row17096 h.agree (rest t A B), row17228 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17229 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17230 h.agree (rest t A B)⟩, ⟨row17231 h.agree (rest t A B), row17330 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17331 h.agree (rest t A B), row17340 h.agree (rest t A B)⟩, ⟨row17452 h.agree (rest t A B), row17454 h.agree (rest t A B)⟩⟩, ⟨⟨row17455 h.agree (rest t A B), row17456 h.agree (rest t A B)⟩, ⟨row17457 h.agree (rest t A B), row17460 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17552 h.agree (rest t A B), row17564 h.agree (rest t A B)⟩, ⟨row17565 h.agree (rest t A B), row17688 h.agree (rest t A B)⟩⟩, ⟨⟨row17691 h.agree (rest t A B), row17692 h.agree (rest t A B)⟩, ⟨row17694 h.agree (rest t A B), row17832 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17836 h.agree (rest t A B), row17839 h.agree (rest t A B)⟩, ⟨row17856 h.agree (rest t A B), row17992 h.agree (rest t A B)⟩⟩, ⟨⟨row17993 h.agree (rest t A B), row18104 h.agree (rest t A B)⟩, ⟨row18108 h.agree (rest t A B), row18114 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18115 h.agree (rest t A B), row18244 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18245 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18251 h.agree (rest t A B)⟩⟩, ⟨⟨row18381 h.agree (rest t A B), row18453 h.agree (rest t A B)⟩, ⟨row18557 h.agree (rest t A B), row18687 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18811 h.agree (rest t A B), row18979 h.agree (rest t A B)⟩, ⟨row19125 h.agree (rest t A B), row19219 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19220 h.agree (rest t A B), row19268 h.agree (rest t A B)⟩, ⟨row19336 h.agree (rest t A B), row19338 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19460 h.agree (rest t A B), row19614 h.agree (rest t A B)⟩, ⟨row19620 h.agree (rest t A B), row19712 h.agree (rest t A B)⟩⟩, ⟨⟨row19722 h.agree (rest t A B), row19848 h.agree (rest t A B)⟩, ⟨row19992 h.agree (rest t A B), row19996 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20128 h.agree (rest t A B), row20192 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20194 h.agree (rest t A B), row20197 h.agree (rest t A B)⟩⟩, ⟨⟨row20207 h.agree (rest t A B), row20273 h.agree (rest t A B)⟩, ⟨row20282 h.agree (rest t A B), row20283 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row20287 h.agree (rest t A B), row20401 h.agree (rest t A B)⟩, ⟨row20412 h.agree (rest t A B), row20505 h.agree (rest t A B)⟩⟩, ⟨⟨row20511 h.agree (rest t A B), row20512 h.agree (rest t A B)⟩, ⟨row20635 h.agree (rest t A B), row20644 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20753 h.agree (rest t A B), row20755 h.agree (rest t A B)⟩, ⟨row20758 h.agree (rest t A B), row20927 h.agree (rest t A B)⟩⟩, ⟨⟨row20929 h.agree (rest t A B), row20933 h.agree (rest t A B)⟩, ⟨row20938 h.agree (rest t A B), row21057 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21073 h.agree (rest t A B), row21074 h.agree (rest t A B)⟩, ⟨row21166 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21167 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21175 h.agree (rest t A B), row21277 h.agree (rest t A B)⟩, ⟨row21393 h.agree (rest t A B), row21503 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21627 h.agree (rest t A B), row21775 h.agree (rest t A B)⟩, ⟨row21931 h.agree (rest t A B), row22053 h.agree (rest t A B)⟩⟩, ⟨⟨row22183 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22185 h.agree (rest t A B)⟩, ⟨row22187 h.agree (rest t A B), row22231 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22303 h.agree (rest t A B), row22311 h.agree (rest t A B)⟩, ⟨row22375 h.agree (rest t A B), row22381 h.agree (rest t A B)⟩⟩, ⟨⟨row22387 h.agree (rest t A B), row22411 h.agree (rest t A B)⟩, ⟨row22531 h.agree (rest t A B), row22539 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22543 h.agree (rest t A B), row22549 h.agree (rest t A B)⟩, ⟨row22661 h.agree (rest t A B), row22671 h.agree (rest t A B)⟩⟩, ⟨⟨row22673 h.agree (rest t A B), row22675 h.agree (rest t A B)⟩, ⟨row22799 h.agree (rest t A B), row22803 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22829 h.agree (rest t A B), row22899 h.agree (rest t A B)⟩, ⟨row22923 h.agree (rest t A B), row23039 h.agree (rest t A B)⟩⟩, ⟨⟨row23045 h.agree (rest t A B), row23073 h.agree (rest t A B)⟩, ⟨row23157 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23164 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23252 h.agree (rest t A B), row23356 h.agree (rest t A B)⟩, ⟨row23472 h.agree (rest t A B), row23580 h.agree (rest t A B)⟩⟩, ⟨⟨row23712 h.agree (rest t A B), row23854 h.agree (rest t A B)⟩, ⟨row24004 h.agree (rest t A B), row24100 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row24102 h.agree (rest t A B), row24106 h.agree (rest t A B)⟩, ⟨row24107 h.agree (rest t A B), row24114 h.agree (rest t A B)⟩⟩, ⟨⟨row24186 h.agree (rest t A B), row24187 h.agree (rest t A B)⟩, ⟨row24188 h.agree (rest t A B), row24189 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24190 h.agree (rest t A B), row24192 h.agree (rest t A B)⟩, ⟨row24194 h.agree (rest t A B), row24196 h.agree (rest t A B)⟩⟩, ⟨⟨row24200 h.agree (rest t A B), row24240 h.agree (rest t A B)⟩, ⟨row24290 h.agree (rest t A B), row24292 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24294 h.agree (rest t A B), row24297 h.agree (rest t A B)⟩, ⟨row24299 h.agree (rest t A B), row24337 h.agree (rest t A B)⟩⟩, ⟨⟨row24432 h.agree (rest t A B), row24433 h.agree (rest t A B)⟩, ⟨row24434 h.agree (rest t A B), row24442 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24452 h.agree (rest t A B), row24456 h.agree (rest t A B)⟩, ⟨row24552 h.agree (rest t A B), row24553 h.agree (rest t A B)⟩⟩, ⟨⟨row24554 h.agree (rest t A B), row24658 h.agree (rest t A B)⟩, ⟨row24668 h.agree (rest t A B), row24670 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24671 h.agree (rest t A B), row24672 h.agree (rest t A B)⟩, ⟨row24782 h.agree (rest t A B), row24783 h.agree (rest t A B)⟩⟩, ⟨⟨row24786 h.agree (rest t A B), row24816 h.agree (rest t A B)⟩, ⟨row24926 h.agree (rest t A B), row24930 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24931 h.agree (rest t A B), row25022 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row25023 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25024 h.agree (rest t A B)⟩⟩, ⟨⟨row25025 h.agree (rest t A B), row25026 h.agree (rest t A B)⟩, ⟨row25027 h.agree (rest t A B), row25034 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25035 h.agree (rest t A B), row25108 h.agree (rest t A B)⟩, ⟨row25109 h.agree (rest t A B), row25110 h.agree (rest t A B)⟩⟩, ⟨⟨row25111 h.agree (rest t A B), row25130 h.agree (rest t A B)⟩, ⟨row25164 h.agree (rest t A B), row25165 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25250 h.agree (rest t A B), row25251 h.agree (rest t A B)⟩, ⟨row25252 h.agree (rest t A B), row25253 h.agree (rest t A B)⟩⟩, ⟨⟨row25254 h.agree (rest t A B), row25257 h.agree (rest t A B)⟩, ⟨row25258 h.agree (rest t A B), row25259 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row25265 h.agree (rest t A B), row25354 h.agree (rest t A B)⟩, ⟨row25355 h.agree (rest t A B), row25356 h.agree (rest t A B)⟩⟩, ⟨⟨row25357 h.agree (rest t A B), row25359 h.agree (rest t A B)⟩, ⟨row25364 h.agree (rest t A B), row25372 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25376 h.agree (rest t A B), row25377 h.agree (rest t A B)⟩, ⟨row25474 h.agree (rest t A B), row25475 h.agree (rest t A B)⟩⟩, ⟨⟨row25476 h.agree (rest t A B), row25477 h.agree (rest t A B)⟩, ⟨row25580 h.agree (rest t A B), row25581 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25582 h.agree (rest t A B), row25585 h.agree (rest t A B)⟩, ⟨row25586 h.agree (rest t A B), row25587 h.agree (rest t A B)⟩⟩, ⟨⟨row25591 h.agree (rest t A B), row25595 h.agree (rest t A B)⟩, ⟨row25599 h.agree (rest t A B), row25718 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25719 h.agree (rest t A B), row25728 h.agree (rest t A B)⟩, ⟨row25729 h.agree (rest t A B), row25730 h.agree (rest t A B)⟩⟩, ⟨⟨row25731 h.agree (rest t A B), row25738 h.agree (rest t A B)⟩, ⟨row25739 h.agree (rest t A B), row25846 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25847 h.agree (rest t A B), row25848 h.agree (rest t A B)⟩, ⟨row25849 h.agree (rest t A B), row25852 h.agree (rest t A B)⟩⟩, ⟨⟨row25853 h.agree (rest t A B), row25944 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row25945 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27481 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27483 h.agree (rest t A B), row27497 h.agree (rest t A B)⟩, ⟨row29946 h.agree (rest t A B), row29958 h.agree (rest t A B)⟩⟩, ⟨⟨row29959 h.agree (rest t A B), row30044 h.agree (rest t A B)⟩, ⟨row30048 h.agree (rest t A B), row30050 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30051 h.agree (rest t A B), row30155 h.agree (rest t A B)⟩, ⟨row30160 h.agree (rest t A B), row30194 h.agree (rest t A B)⟩⟩, ⟨⟨row30283 h.agree (rest t A B), row30288 h.agree (rest t A B)⟩, ⟨row30428 h.agree (rest t A B), row30429 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30544 h.agree (rest t A B), row30545 h.agree (rest t A B)⟩, ⟨row30650 h.agree (rest t A B), row30666 h.agree (rest t A B)⟩⟩, ⟨⟨row30667 h.agree (rest t A B), row30812 h.agree (rest t A B)⟩, ⟨row30813 h.agree (rest t A B), row30816 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row30926 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30927 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row30928 h.agree (rest t A B), row31006 h.agree (rest t A B)⟩⟩, ⟨⟨row31120 h.agree (rest t A B), row31242 h.agree (rest t A B)⟩, ⟨row31398 h.agree (rest t A B), row31486 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31600 h.agree (rest t A B), row31740 h.agree (rest t A B)⟩, ⟨row31876 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row33841 h.agree (rest t A B)⟩⟩, ⟨⟨row33921 h.agree (rest t A B), row34069 h.agree (rest t A B)⟩, ⟨row34167 h.agree (rest t A B), row34307 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row34421 h.agree (rest t A B), row34531 h.agree (rest t A B)⟩, ⟨row34695 h.agree (rest t A B), row34803 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row34810 h.agree (rest t A B), row34811 h.agree (rest t A B)⟩, ⟨row34886 h.agree (rest t A B), row34887 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row34904 h.agree (rest t A B), row35010 h.agree (rest t A B)⟩, ⟨row35011 h.agree (rest t A B), row35112 h.agree (rest t A B)⟩⟩, ⟨⟨row35115 h.agree (rest t A B), row35238 h.agree (rest t A B)⟩, ⟨row35239 h.agree (rest t A B), row35240 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row35250 h.agree (rest t A B), row35340 h.agree (rest t A B)⟩, ⟨row35341 h.agree (rest t A B), row35342 h.agree (rest t A B)⟩⟩, ⟨⟨row35345 h.agree (rest t A B), row35354 h.agree (rest t A B)⟩, ⟨row35470 h.agree (rest t A B), row35471 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row35472 h.agree (rest t A B), row35581 h.agree (rest t A B)⟩, ⟨row35598 h.agree (rest t A B), row35599 h.agree (rest t A B)⟩⟩, ⟨⟨row35704 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row35705 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c35706 h, c35707 h⟩⟩⟩⟩, ⟨⟨⟨⟨c35708, c35722 h⟩, ⟨c35724, c35728⟩⟩, ⟨⟨c35737 h, c35753 h⟩, ⟨c35755, c35759⟩⟩⟩, ⟨⟨⟨c35768 h, c35769 h⟩, ⟨c35771, c35775⟩⟩, ⟨⟨c35799 h, c35800 h⟩, ⟨c35801, c35815 h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c35818, c35822⟩, ⟨c35838 h, c35869 h⟩⟩, ⟨⟨c35900 h, c35901 h⟩, ⟨c35904, c35908⟩⟩⟩, ⟨⟨⟨c35931 h, c35932 h⟩, ⟨c35933, c35935⟩⟩, ⟨⟨c35939, c35947 h⟩, ⟨c35948, c35949⟩⟩⟩⟩, ⟨⟨⟨⟨c35953, c35970 h⟩, ⟨c35971 h, c35974⟩⟩, ⟨⟨c35978, c35981⟩, ⟨c35983, c35985⟩⟩⟩, ⟨⟨⟨c35986 h, c35988⟩, ⟨c35992, c36001 h⟩⟩, ⟨⟨c36002 h, c36004⟩, ⟨c36005, c36008⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36009, c36017 h⟩, ⟨c36018, c36019⟩⟩, ⟨⟨c36023, c36032 h⟩, ⟨c36033 h, c36034⟩⟩⟩, ⟨⟨⟨c36048 h, c36049⟩, ⟨c36051, c36053⟩⟩, ⟨⟨c36055, c36058⟩, ⟨c36060, c36062⟩⟩⟩⟩, ⟨⟨⟨⟨c36063 h, c36064 h⟩, ⟨c36065, c36079 h⟩⟩, ⟨⟨c36082, c36094 h⟩, ⟨c36096 h, c36098 h⟩⟩⟩, ⟨⟨⟨c36100 h, c36102 h⟩, ⟨c36103 h, c36104 h⟩⟩, ⟨⟨c36105 h, c36106 h⟩, ⟨c36107 h, c36108 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c36109 h, c36114⟩, ⟨c36143, c36146⟩⟩, ⟨⟨c36147, c36151⟩, ⟨c36155, c36158 h⟩⟩⟩, ⟨⟨⟨c36161, c36162⟩, ⟨c36165 h, c36167⟩⟩, ⟨⟨c36171 h, c36175⟩, ⟨c36182, c36188⟩⟩⟩⟩, ⟨⟨⟨⟨c36190, c36192⟩, ⟨c36193, c36194⟩⟩, ⟨⟨c36197, c36198⟩, ⟨c36200, c36202⟩⟩⟩, ⟨⟨⟨c36204, c36205 h⟩, ⟨c36209, c36216⟩⟩, ⟨⟨c36217, c36219⟩, ⟨c36220 h, c36221⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36226 h, c36228⟩, ⟨c36229, c36235⟩⟩, ⟨⟨c36236, c36243⟩, ⟨c36245, c36252 h⟩⟩⟩, ⟨⟨⟨c36253 h, c36254 h⟩, ⟨c36256, c36258⟩⟩, ⟨⟨c36260, c36263⟩, ⟨c36292, c36294⟩⟩⟩⟩, ⟨⟨⟨⟨c36296, c36300 h⟩, ⟨c36303, c36305⟩⟩, ⟨⟨c36306, c36307⟩, ⟨c36309, c36310⟩⟩⟩, ⟨⟨⟨c36338, c36339⟩, ⟨c36341, c36343⟩⟩, ⟨⟨c36345, c36347 h⟩, ⟨c36350, c36352⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c36353, c36354⟩, ⟨c36357, c36386⟩⟩, ⟨⟨c36388, c36390⟩, ⟨c36394 h, c36397⟩⟩⟩, ⟨⟨⟨c36399, c36401⟩, ⟨c36404, c36405⟩⟩, ⟨⟨c36406, c36411 h⟩, ⟨c36414 h, c36415⟩⟩⟩⟩, ⟨⟨⟨⟨c36422, c36431⟩, ⟨c36432, c36435⟩⟩, ⟨⟨c36437, c36441 h⟩, ⟨c36446, c36451⟩⟩⟩, ⟨⟨⟨c36482, c36488 h⟩, ⟨c36538, c36545⟩⟩, ⟨⟨c36574, c36582 h⟩, ⟨c36584, c36585⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36587, c36588⟩, ⟨c36589, c36592 h⟩⟩, ⟨⟨c36593 h, c36594 h⟩, ⟨c36595, c36596⟩⟩⟩, ⟨⟨⟨c36598, c36599⟩, ⟨c36600, c36603 h⟩⟩, ⟨⟨c36604 h, c36605 h⟩, ⟨c36607, c36611⟩⟩⟩⟩, ⟨⟨⟨⟨c36614, c36643⟩, ⟨c36647, c36651 h⟩⟩, ⟨⟨c36700, c36701⟩, ⟨c36703, c36704⟩⟩⟩, ⟨⟨⟨c36705, c36708 h⟩, ⟨c36709 h, c36710 h⟩⟩, ⟨⟨c36711, c36712⟩, ⟨c36714, c36715⟩⟩⟩⟩⟩⟩, ⟨⟨c36716, c36719 h⟩, ⟨c36720 h, c36721 h⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39587
