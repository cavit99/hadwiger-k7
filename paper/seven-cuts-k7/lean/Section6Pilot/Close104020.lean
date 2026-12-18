import Section6Pilot.Attach104020
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch11
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104020
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104020 Attach104020 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 817 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,4,6,5⟩
  | 818 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 1
  | 819 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 4
  | 820 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,4⟩
  | 823 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,4,6,5⟩
  | 824 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 1
  | 825 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 4
  | 826 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,4⟩
  | 829 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,4⟩
  | 832 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,1,5⟩
  | 835 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,4⟩
  | 836 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,4⟩ 1
  | 837 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,4⟩ 5
  | 838 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,1,5⟩
  | 841 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,3⟩
  | 847 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,3⟩
  | 848 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 0
  | 849 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 2
  | 850 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,0,2⟩
  | 853 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,6,2⟩
  | 854 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 0
  | 855 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 3
  | 859 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,6,2⟩
  | 865 => endFull t A B {0,2,3} {1,4,5} 6 1
  | 872 => ordFull t A {0,2,3} {1,4,5} 6 4
  | 873 => ordFull t A {0,2,3} {1,4,5} 6 5
  | 874 => endFull t B A {0,2,3} {1,4,5} 6 1
  | 875 => endC1 t A {0,2,3} {1,4,5} 6 1
  | 876 => endC2 t B A {0,2,3} {1,4,5} 6 1 0
  | 877 => endC2 t B A {0,2,3} {1,4,5} 6 1 2
  | 878 => endC2 t B A {0,2,3} {1,4,5} 6 1 3
  | 879 => False
  | 880 => endC3b t B A {0,2,3} {1,4,5} 6 1
  | 881 => ordFull t B {0,2,3} {1,4,5} 6 4
  | 882 => ordFull t B {0,2,3} {1,4,5} 6 5
  | 883 => endFull t A B {1,4,5} {0,2,3} 6 0
  | 890 => ordFull t A {1,4,5} {0,2,3} 6 2
  | 891 => ordFull t A {1,4,5} {0,2,3} 6 3
  | 892 => endFull t B A {1,4,5} {0,2,3} 6 0
  | 899 => ordFull t B {1,4,5} {0,2,3} 6 2
  | 900 => ordFull t B {1,4,5} {0,2,3} 6 3
  | 901 => ordFull t A {0,2,3} {4,5,6} 1 4
  | 902 => ordFull t A {0,2,3} {4,5,6} 1 5
  | 903 => endFull t A B {0,2,3} {4,5,6} 1 6
  | 910 => ordFull t B {0,2,3} {4,5,6} 1 4
  | 911 => ordFull t B {0,2,3} {4,5,6} 1 5
  | 912 => endFull t B A {0,2,3} {4,5,6} 1 6
  | 913 => endC1 t A {0,2,3} {4,5,6} 1 6
  | 914 => endC2 t B A {0,2,3} {4,5,6} 1 6 0
  | 915 => endC2 t B A {0,2,3} {4,5,6} 1 6 2
  | 916 => endC2 t B A {0,2,3} {4,5,6} 1 6 3
  | 917 => False
  | 918 => endC3b t B A {0,2,3} {4,5,6} 1 6
  | 919 => ordFull t A {4,5,6} {0,2,3} 1 0
  | 920 => ordFull t B {4,5,6} {0,2,3} 1 0
  | 921 => ordFull t A {1,4,5} {2,3,6} 0 2
  | 922 => ordFull t A {1,4,5} {2,3,6} 0 3
  | 923 => endFull t A B {1,4,5} {2,3,6} 0 6
  | 939 => ordFull t A {2,3,6} {1,4,5} 0 1
  | 940 => ordFull t B {2,3,6} {1,4,5} 0 1
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104020.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104020.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104020.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104020.val Selector.valuation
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

private theorem aux817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 817 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,4,6,5⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 817 (by decide)]
  rfl

private theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 1 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

private theorem aux819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 819 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 4 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 819 (by decide)]
  rfl

private theorem aux820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 820 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,4⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 820 (by decide)]
  rfl

private theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,4,6,5⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 1 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 825 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 4 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 825 (by decide)]
  rfl

private theorem aux826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 826 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,4⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 826 (by decide)]
  rfl

private theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,4⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

private theorem aux832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 832 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,1,5⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 832 (by decide)]
  rfl

private theorem aux835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 835 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,4⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 835 (by decide)]
  rfl

private theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,4⟩ 1 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

private theorem aux837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 837 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,4⟩ 5 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 837 (by decide)]
  rfl

private theorem aux838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 838 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,1,5⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 838 (by decide)]
  rfl

private theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,3⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

private theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,3⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

private theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 0 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

private theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 2 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

private theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,0,2⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

private theorem aux853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 853 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,6,2⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 853 (by decide)]
  rfl

private theorem aux854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 854 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 0 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 854 (by decide)]
  rfl

private theorem aux855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 855 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 3 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 855 (by decide)]
  rfl

private theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,6,2⟩ := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

private theorem aux865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 865 ↔ endFull t A B {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 865 (by decide)]
  rfl

private theorem aux872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 872 ↔ ordFull t A {0,2,3} {1,4,5} 6 4 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 872 (by decide)]
  rfl

private theorem aux873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 873 ↔ ordFull t A {0,2,3} {1,4,5} 6 5 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 873 (by decide)]
  rfl

private theorem aux874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 874 ↔ endFull t B A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 874 (by decide)]
  rfl

private theorem aux875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 875 ↔ endC1 t A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 875 (by decide)]
  rfl

private theorem aux876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 876 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 0 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 876 (by decide)]
  rfl

private theorem aux877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 877 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 2 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 877 (by decide)]
  rfl

private theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 3 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

private theorem aux879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 879 ↔ False := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 879 (by decide)]
  rfl

private theorem aux880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 880 ↔ endC3b t B A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 880 (by decide)]
  rfl

private theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ ordFull t B {0,2,3} {1,4,5} 6 4 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

private theorem aux882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 882 ↔ ordFull t B {0,2,3} {1,4,5} 6 5 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 882 (by decide)]
  rfl

private theorem aux883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 883 ↔ endFull t A B {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 883 (by decide)]
  rfl

private theorem aux890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 890 ↔ ordFull t A {1,4,5} {0,2,3} 6 2 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 890 (by decide)]
  rfl

private theorem aux891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 891 ↔ ordFull t A {1,4,5} {0,2,3} 6 3 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 891 (by decide)]
  rfl

private theorem aux892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 892 ↔ endFull t B A {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 892 (by decide)]
  rfl

private theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ ordFull t B {1,4,5} {0,2,3} 6 2 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

private theorem aux900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 900 ↔ ordFull t B {1,4,5} {0,2,3} 6 3 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 900 (by decide)]
  rfl

private theorem aux901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 901 ↔ ordFull t A {0,2,3} {4,5,6} 1 4 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 901 (by decide)]
  rfl

private theorem aux902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 902 ↔ ordFull t A {0,2,3} {4,5,6} 1 5 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 902 (by decide)]
  rfl

private theorem aux903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 903 ↔ endFull t A B {0,2,3} {4,5,6} 1 6 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 903 (by decide)]
  rfl

private theorem aux910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 910 ↔ ordFull t B {0,2,3} {4,5,6} 1 4 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 910 (by decide)]
  rfl

private theorem aux911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 911 ↔ ordFull t B {0,2,3} {4,5,6} 1 5 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 911 (by decide)]
  rfl

private theorem aux912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 912 ↔ endFull t B A {0,2,3} {4,5,6} 1 6 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 912 (by decide)]
  rfl

private theorem aux913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 913 ↔ endC1 t A {0,2,3} {4,5,6} 1 6 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 913 (by decide)]
  rfl

private theorem aux914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 914 ↔ endC2 t B A {0,2,3} {4,5,6} 1 6 0 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 914 (by decide)]
  rfl

private theorem aux915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 915 ↔ endC2 t B A {0,2,3} {4,5,6} 1 6 2 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 915 (by decide)]
  rfl

private theorem aux916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 916 ↔ endC2 t B A {0,2,3} {4,5,6} 1 6 3 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 916 (by decide)]
  rfl

private theorem aux917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 917 ↔ False := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 917 (by decide)]
  rfl

private theorem aux918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 918 ↔ endC3b t B A {0,2,3} {4,5,6} 1 6 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 918 (by decide)]
  rfl

private theorem aux919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 919 ↔ ordFull t A {4,5,6} {0,2,3} 1 0 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 919 (by decide)]
  rfl

private theorem aux920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 920 ↔ ordFull t B {4,5,6} {0,2,3} 1 0 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 920 (by decide)]
  rfl

private theorem aux921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 921 ↔ ordFull t A {1,4,5} {2,3,6} 0 2 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 921 (by decide)]
  rfl

private theorem aux922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 922 ↔ ordFull t A {1,4,5} {2,3,6} 0 3 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 922 (by decide)]
  rfl

private theorem aux923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 923 ↔ endFull t A B {1,4,5} {2,3,6} 0 6 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 923 (by decide)]
  rfl

private theorem aux939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 939 ↔ ordFull t A {2,3,6} {1,4,5} 0 1 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 939 (by decide)]
  rfl

private theorem aux940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 940 ↔ ordFull t B {2,3,6} {1,4,5} 0 1 := by
  unfold v Attach104020.val Selector.valuation
  rw [Membership.selector 940 (by decide)]
  rfl

private theorem c36928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 1 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 2, 3, 3, 2] (TradeIndex.face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((litPat false 0 [0, 0, 1, 1, 2, 2, 1] (TradeIndex.face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 129 → ¬ v t A B 214 → False := by
  intro p deny
  exact deny ((litPat true 85 [0, 1, 2, 2, 3, 3, 2] (TradeIndex.face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((litPat true 0 [0, 0, 1, 1, 2, 2, 1] (TradeIndex.face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 2 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat false 86 [0, 1, 2, 2, 3, 3, 3] (TradeIndex.face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((litPat false 1 [0, 0, 1, 1, 2, 2, 2] (TradeIndex.face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 130 → ¬ v t A B 215 → False := by
  intro p deny
  exact deny ((litPat true 86 [0, 1, 2, 2, 3, 3, 3] (TradeIndex.face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((litPat true 1 [0, 0, 1, 1, 2, 2, 2] (TradeIndex.face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 29 → ¬ v t A B 36 → ¬ v t A B 30 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,5,6⟩) h (by decide) (by decide)
    ((litPat false 28 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 35 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 29 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c36953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 29 → ¬ v t A B 36 → ¬ v t A B 28 → ¬ v t A B 817 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,4,6,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 28 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 35 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux817.mpr h3)

private theorem c36954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.paint ⟨1,4,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux817.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux818.mp p).1)

private theorem c36965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux819.mp p).1)

private theorem c36967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 818 → ¬ v t A B 819 → ¬ v t A B 156 → False := by
  intro p n0 n1 nb
  rcases (aux817.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux818.mpr hp)
  · exact n1 (aux819.mpr hq)

private theorem c36968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 29 → ¬ v t A B 30 → ¬ v t A B 33 → ¬ v t A B 820 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 28 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 29 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face ⟨6,5,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 32 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux820.mpr h3)

private theorem c36969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux820.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux820.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c36976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux820.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c36983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 157 → ¬ v t A B 164 → ¬ v t A B 158 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 28 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 35 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 29 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c36984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 157 → ¬ v t A B 164 → ¬ v t A B 156 → ¬ v t A B 823 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,4,6,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 28 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 35 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux823.mpr h3)

private theorem c36985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.paint ⟨1,4,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux823.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c36986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 210 → False := by
  intro p deny
  exact deny ((litPat true 81 [0, 1, 2, 2, 1, 3, 4] (TradeIndex.paint ⟨1,4,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux823.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c36990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 209 → False := by
  intro p deny
  exact deny ((litPat true 80 [0, 1, 2, 2, 1, 3, 3] (TradeIndex.paint ⟨1,4,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux823.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c36994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 162 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux824.mp p).1)

private theorem c36996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 825 → ¬ v t A B 160 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux825.mp p).1)

private theorem c36998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 824 → ¬ v t A B 825 → ¬ v t A B 28 → False := by
  intro p n0 n1 nb
  rcases (aux823.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux824.mpr hp)
  · exact n1 (aux825.mpr hq)

private theorem c36999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 157 → ¬ v t A B 158 → ¬ v t A B 161 → ¬ v t A B 826 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 28 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 29 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face ⟨6,5,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 32 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux826.mpr h3)

private theorem c37003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux826.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c37007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux826.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c37014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 31 → ¬ v t A B 35 → ¬ v t A B 32 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 30 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 34 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 31 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 31 → ¬ v t A B 35 → ¬ v t A B 28 → ¬ v t A B 829 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 34 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux829.mpr h3)

private theorem c37017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat false 84 [0, 1, 2, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux829.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c37018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 70 → False := by
  intro p deny
  exact deny ((litPat false 69 [0, 1, 2, 0, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux829.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c37021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux829.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 31 → ¬ v t A B 32 → ¬ v t A B 33 → ¬ v t A B 832 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,1,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 31 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face ⟨6,4,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 32 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux832.mpr h3)

private theorem c37033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux832.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c37037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 832 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 0, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux832.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c37045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 159 → ¬ v t A B 163 → ¬ v t A B 160 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 30 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 34 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 31 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 159 → ¬ v t A B 163 → ¬ v t A B 156 → ¬ v t A B 835 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 34 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux835.mpr h3)

private theorem c37047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 160 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux835.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 213 → False := by
  intro p deny
  exact deny ((litPat true 84 [0, 1, 2, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux835.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c37052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 212 → False := by
  intro p deny
  exact deny ((litPat true 83 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux835.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c37056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 162 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨1,5,6,4⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux836.mp p).1)

private theorem c37058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.armFace ⟨1,5,6,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux837.mp p).1)

private theorem c37060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 836 → ¬ v t A B 837 → ¬ v t A B 28 → False := by
  intro p n0 n1 nb
  rcases (aux835.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux836.mpr hp)
  · exact n1 (aux837.mpr hq)

private theorem c37061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 159 → ¬ v t A B 160 → ¬ v t A B 161 → ¬ v t A B 838 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,1,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 31 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face ⟨6,4,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 32 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux838.mpr h3)

private theorem c37064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 203 → False := by
  intro p deny
  exact deny ((litPat true 74 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux838.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c37068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 197 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 0, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux838.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c37076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 38 → ¬ v t A B 94 → ¬ v t A B 39 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,6⟩) h (by decide) (by decide)
    ((litPat false 37 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 93 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 38 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 38 → ¬ v t A B 94 → ¬ v t A B 28 → ¬ v t A B 841 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 37 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 93 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux841.mpr h3)

private theorem c37079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux841.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 841 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux841.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 166 → ¬ v t A B 222 → ¬ v t A B 167 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 37 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 93 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 38 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 166 → ¬ v t A B 222 → ¬ v t A B 156 → ¬ v t A B 847 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 37 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 93 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux847.mpr h3)

private theorem c37118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 207 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux848.mp p).1)

private theorem c37120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 187 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux849.mp p).1)

private theorem c37122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 848 → ¬ v t A B 849 → ¬ v t A B 28 → False := by
  intro p n0 n1 nb
  rcases (aux847.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux848.mpr hp)
  · exact n1 (aux849.mpr hq)

private theorem c37123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 166 → ¬ v t A B 167 → ¬ v t A B 206 → ¬ v t A B 850 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,0,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 37 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 38 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face ⟨6,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 77 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux850.mpr h3)

private theorem c37127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 228 → False := by
  intro p deny
  exact deny ((litPat true 99 [0, 1, 2, 3, 1, 4, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux850.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c37131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 170 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux850.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c37146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 58 → ¬ v t A B 93 → ¬ v t A B 59 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,6⟩) h (by decide) (by decide)
    ((litPat false 57 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 92 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 58 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 58 → ¬ v t A B 93 → ¬ v t A B 28 → ¬ v t A B 853 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,6,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 57 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 92 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux853.mpr h3)

private theorem c37148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 853 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.paint ⟨0,3,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux853.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c37149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 853 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux853.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 853 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.paint ⟨0,3,6,2⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux853.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c37153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 853 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat false 70 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux853.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,3,6,2⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux854.mp p).1)

private theorem c37159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 855 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,3,6,2⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux855.mp p).1)

private theorem c37161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 853 → ¬ v t A B 854 → ¬ v t A B 855 → ¬ v t A B 156 → False := by
  intro p n0 n1 nb
  rcases (aux853.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux854.mpr hp)
  · exact n1 (aux855.mpr hq)

private theorem c37177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 186 → ¬ v t A B 221 → ¬ v t A B 187 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 57 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 92 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 58 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c37178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 186 → ¬ v t A B 221 → ¬ v t A B 156 → ¬ v t A B 859 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,6,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 57 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 92 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 27 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux859.mpr h3)

private theorem c37180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 201 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux859.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c37181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 198 → False := by
  intro p deny
  exact deny ((litPat true 69 [0, 1, 2, 0, 3, 1, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux859.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c37184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 199 → False := by
  intro p deny
  exact deny ((litPat true 70 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux859.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c37216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 28 → ¬ v t A B 32 → ¬ v t A B 30 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 27 31 29 {0,2,3} {1,4,5} 6 1 4 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c37217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 156 → ¬ v t A B 160 → ¬ v t A B 158 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 27 31 29 {0,2,3} {1,4,5} 6 1 4 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c37218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 28 → ¬ v t A B 59 → ¬ v t A B 39 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 27 58 38 {1,4,5} {0,2,3} 6 0 2 3
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 1, 3] rfl (by decide +kernel))

private theorem c37219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 156 → ¬ v t A B 187 → ¬ v t A B 167 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 27 58 38 {1,4,5} {0,2,3} 6 0 2 3
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 1, 3] rfl (by decide +kernel))

private theorem c37221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 161 → ¬ v t A B 164 → ¬ v t A B 163 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 32 35 34 {0,2,3} {4,5,6} 1 6 4 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 3, 2] rfl (by decide +kernel))

private theorem c37224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 865 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux865.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := (aux872.mp p).1
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 59 → False := by
  intro p deny
  have mem := ((aux872.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 58 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 39 → False := by
  intro p deny
  have mem := ((aux872.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 38 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → v t A B 31 → ¬ v t A B 95 → False := by
  intro p hd deny
  have htr : triple t A {0,2,3} (({1,4,5} : Finset V).erase 4) {6,4} := by
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide,
        show ({6,4} : Finset V) = {4,6} by decide]
    exact (litTriple false 30 (by decide) [0, 1, 0, 0, 2, 1, 2] rfl {0,2,3} {1,5} {4,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 94 (by decide) [0, 1, 2, 3, 1, 1, 4] rfl {1,4,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux872.mp p).2.2 htr))

private theorem c37260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 873 → ¬ v t A B 30 → False := by
  intro p deny
  have mem := (aux873.mp p).1
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 29 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {0,2,3} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 873 → ¬ v t A B 59 → False := by
  intro p deny
  have mem := ((aux873.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 58 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 873 → ¬ v t A B 39 → False := by
  intro p deny
  have mem := ((aux873.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 38 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 28 → ¬ v t A B 865 → ¬ v t A B 872 → ¬ v t A B 873 → ¬ v t A B 34 → False := by
  intro p na865 na872 na873 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 27 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na865 (aux865.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na872 (aux872.mpr hand)
    · exact na873 (aux873.mpr hand)

private theorem c37269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 28 → ¬ v t A B 865 → ¬ v t A B 872 → ¬ v t A B 873 → ¬ v t A B 32 → False := by
  intro p na865 na872 na873 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 27 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth false 31 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na865 (aux865.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na872 (aux872.mpr hand)
    · exact na873 (aux873.mpr hand)

private theorem c37271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := (aux874.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := aux875.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = {4,5,6} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 876 → ¬ v t A B 2 → ¬ v t A B 33 → ¬ v t A B 87 → False := by
  intro p
  have hw := (aux876.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 0 = Joint.decode 12 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 12 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 12 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [2, 33, 87] (by decide +kernel) hw

private theorem c37277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 187 → False := by
  intro p deny
  have mem := (aux877.mp p).2.1
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 58 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 878 → ¬ v t A B 33 → ¬ v t A B 52 → False := by
  intro p
  have hw := (aux878.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 3 = Joint.decode 5 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 5 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [33, 52] (by decide +kernel) hw

private theorem c37285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 187 → False := by
  intro p; exact (aux879.mp p).elim

private theorem c37292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 187 → False := by
  intro p deny
  have mem := ((aux880.mp p).1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 58 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 875 → ¬ v t A B 876 → ¬ v t A B 877 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 880 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux874.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux875.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,3} : Finset V), d = 0 ∨ d = 2 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux876.mpr h2)
    · exact n2b (aux877.mpr h2)
    · exact n2c (aux878.mpr h2)
  · exact n3b (aux880.mpr h3)

private theorem c37299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := (aux881.mp p).1
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux881.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 187 → False := by
  intro p deny
  have mem := ((aux881.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 58 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux881.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 38 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → v t A B 159 → ¬ v t A B 223 → False := by
  intro p hd deny
  have htr : triple t B {0,2,3} (({1,4,5} : Finset V).erase 4) {6,4} := by
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide,
        show ({6,4} : Finset V) = {4,6} by decide]
    exact (litTriple true 30 (by decide) [0, 1, 0, 0, 2, 1, 2] rfl {0,2,3} {1,5} {4,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle true 94 (by decide) [0, 1, 2, 3, 1, 1, 4] rfl {1,4,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux881.mp p).2.2 htr))

private theorem c37307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := (aux882.mp p).1
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 29 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {0,2,3} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux882.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 187 → False := by
  intro p deny
  have mem := ((aux882.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 58 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux882.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 38 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 156 → ¬ v t A B 874 → ¬ v t A B 881 → ¬ v t A B 882 → ¬ v t A B 162 → False := by
  intro p na874 na881 na882 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 27 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na874 (aux874.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na881 (aux881.mpr hand)
    · exact na882 (aux882.mpr hand)

private theorem c37316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 156 → ¬ v t A B 874 → ¬ v t A B 881 → ¬ v t A B 882 → ¬ v t A B 160 → False := by
  intro p na874 na881 na882 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 27 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth true 31 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na874 (aux874.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na881 (aux881.mpr hand)
    · exact na882 (aux882.mpr hand)

private theorem c37318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := (aux883.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 59 → False := by
  intro p deny
  have mem := (aux890.mp p).1
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 58 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {1,4,5} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux890.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := ((aux890.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 30 → False := by
  intro p deny
  have mem := ((aux890.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 29 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → v t A B 58 → ¬ v t A B 37 → False := by
  intro p hd deny
  have htr : triple t A {1,4,5} (({0,2,3} : Finset V).erase 2) {6,2} := by
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide,
        show ({6,2} : Finset V) = {2,6} by decide]
    exact (litTriple false 57 (by decide) [0, 1, 2, 0, 1, 1, 2] rfl {1,4,5} {0,3} {2,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 36 (by decide) [0, 1, 0, 0, 2, 3, 4] rfl {0,2,3} (by unfold matchesSingle; decide +kernel)).mpr ((aux890.mp p).2.2 htr))

private theorem c37354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 39 → False := by
  intro p deny
  have mem := (aux891.mp p).1
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 38 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux891.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := ((aux891.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 30 → False := by
  intro p deny
  have mem := ((aux891.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 29 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → v t A B 38 → ¬ v t A B 37 → False := by
  intro p hd deny
  have htr : triple t A {1,4,5} (({0,2,3} : Finset V).erase 3) {6,3} := by
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide,
        show ({6,3} : Finset V) = {3,6} by decide]
    exact (litTriple false 37 (by decide) [0, 1, 0, 2, 1, 1, 2] rfl {1,4,5} {0,2} {3,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 36 (by decide) [0, 1, 0, 0, 2, 3, 4] rfl {0,2,3} (by unfold matchesSingle; decide +kernel)).mpr ((aux891.mp p).2.2 htr))

private theorem c37362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 28 → ¬ v t A B 883 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 79 → False := by
  intro p na883 na890 na891 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 27 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth false 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na883 (aux883.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na890 (aux890.mpr hand)
    · exact na891 (aux891.mpr hand)

private theorem c37363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 28 → ¬ v t A B 883 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 59 → False := by
  intro p na883 na890 na891 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 27 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth false 58 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {1,4,5} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na883 (aux883.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na890 (aux890.mpr hand)
    · exact na891 (aux891.mpr hand)

private theorem c37364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 28 → ¬ v t A B 883 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 39 → False := by
  intro p na883 na890 na891 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 27 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth false 38 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na883 (aux883.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na890 (aux890.mpr hand)
    · exact na891 (aux891.mpr hand)

private theorem c37365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := (aux892.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := ((aux899.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux899.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux899.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 29 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := ((aux900.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux900.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux900.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 29 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 156 → ¬ v t A B 892 → ¬ v t A B 899 → ¬ v t A B 900 → ¬ v t A B 207 → False := by
  intro p na892 na899 na900 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 27 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth true 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na892 (aux892.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na899 (aux899.mpr hand)
    · exact na900 (aux900.mpr hand)

private theorem c37415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := ((aux901.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 71 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 902 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := ((aux902.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 71 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 903 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux903.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 33 → ¬ v t A B 901 → ¬ v t A B 902 → ¬ v t A B 903 → ¬ v t A B 34 → False := by
  intro p na901 na902 na903 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104020 1 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104020 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na903 (aux903.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104020 1 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na901 (aux901.mpr hand)
    · exact na902 (aux902.mpr hand)

private theorem c37462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 200 → False := by
  intro p deny
  have mem := ((aux910.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 180 → False := by
  intro p deny
  have mem := ((aux910.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 911 → ¬ v t A B 200 → False := by
  intro p deny
  have mem := ((aux911.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 911 → ¬ v t A B 180 → False := by
  intro p deny
  have mem := ((aux911.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 912 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := (aux912.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 28 → False := by
  intro p deny
  have mem := aux913.mp p
  unfold endC1 at mem
  rw [show insert (1 : V) (({4,5,6} : Finset V).erase 6) = {1,4,5} by decide] at mem
  exact deny ((litBoth false 27 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 914 → ¬ v t A B 28 → ¬ v t A B 78 → ¬ v t A B 79 → False := by
  intro p
  have hw := (aux914.mp p).2.2
  rw [show insert (1 : V) (({4,5,6} : Finset V).erase 6) = Joint.decode 50 by decide,
      show ({0,2,3} : Finset V).erase 0 = Joint.decode 12 by decide,
      show ({6} : Finset V) = Joint.decode 64 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 50 12 64)
    (fun q => Joint.decode 50 ∈ q ∧ (∃ s ∈ q, Joint.decode 12 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 50).Nonempty ∧ (s ∩ Joint.decode 64).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [28, 78, 79] (by decide +kernel) hw

private theorem c37481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 915 → ¬ v t A B 200 → False := by
  intro p deny
  have mem := (aux915.mp p).2.1
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 180 → False := by
  intro p deny
  have mem := (aux916.mp p).2.1
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 917 → ¬ v t A B 200 → False := by
  intro p; exact (aux917.mp p).elim

private theorem c37496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 918 → ¬ v t A B 200 → False := by
  intro p deny
  have mem := ((aux918.mp p).1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 912 → ¬ v t A B 913 → ¬ v t A B 914 → ¬ v t A B 915 → ¬ v t A B 916 → ¬ v t A B 917 → ¬ v t A B 918 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux912.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux913.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,3} : Finset V), d = 0 ∨ d = 2 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux914.mpr h2)
    · exact n2b (aux915.mpr h2)
    · exact n2c (aux916.mpr h2)
  · exact n3b (aux918.mpr h3)

private theorem c37503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 161 → ¬ v t A B 910 → ¬ v t A B 911 → ¬ v t A B 912 → ¬ v t A B 164 → False := by
  intro p na910 na911 na912 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 35 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {0,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104020 1 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104020 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na912 (aux912.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104020 1 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na910 (aux910.mpr hand)
    · exact na911 (aux911.mpr hand)

private theorem c37504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 161 → ¬ v t A B 910 → ¬ v t A B 911 → ¬ v t A B 912 → ¬ v t A B 163 → False := by
  intro p na910 na911 na912 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth true 34 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {0,2,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104020 1 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104020 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na912 (aux912.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104020 1 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na910 (aux910.mpr hand)
    · exact na911 (aux911.mpr hand)

private theorem c37505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 161 → ¬ v t A B 910 → ¬ v t A B 911 → ¬ v t A B 912 → ¬ v t A B 162 → False := by
  intro p na910 na911 na912 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104020 1 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104020 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na912 (aux912.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104020 1 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na910 (aux910.mpr hand)
    · exact na911 (aux911.mpr hand)

private theorem c37506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := (aux919.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 86 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := ((aux919.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 35 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := ((aux919.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 34 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {4,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux919.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := ((aux919.mp p).2.1 6 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide,
      show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 87 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 33 → ¬ v t A B 919 → ¬ v t A B 87 → False := by
  intro p na919 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth false 86 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na919 (aux919.mpr hand)

private theorem c37515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 33 → ¬ v t A B 919 → ¬ v t A B 72 → False := by
  intro p na919 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth false 71 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na919 (aux919.mpr hand)

private theorem c37516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 33 → ¬ v t A B 919 → ¬ v t A B 52 → False := by
  intro p na919 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth false 51 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na919 (aux919.mpr hand)

private theorem c37517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 215 → False := by
  intro p deny
  have mem := (aux920.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 86 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 164 → False := by
  intro p deny
  have mem := ((aux920.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 35 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux920.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {4,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := ((aux920.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 216 → False := by
  intro p deny
  have mem := ((aux920.mp p).2.1 6 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide,
      show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 161 → ¬ v t A B 920 → ¬ v t A B 215 → False := by
  intro p na920 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth true 86 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na920 (aux920.mpr hand)

private theorem c37526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 161 → ¬ v t A B 920 → ¬ v t A B 200 → False := by
  intro p na920 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth true 71 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na920 (aux920.mpr hand)

private theorem c37527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 161 → ¬ v t A B 920 → ¬ v t A B 180 → False := by
  intro p na920 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth true 51 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104020 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104020 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na920 (aux920.mpr hand)

private theorem c37531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 921 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := ((aux921.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 82 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 921 → ¬ v t A B 80 → False := by
  intro p deny
  have mem := ((aux921.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 79 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {1,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 922 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := ((aux922.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 82 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 922 → ¬ v t A B 80 → False := by
  intro p deny
  have mem := ((aux922.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 79 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {1,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 923 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := (aux923.mp p).1
  rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 78 → ¬ v t A B 921 → ¬ v t A B 922 → ¬ v t A B 923 → ¬ v t A B 79 → False := by
  intro p na921 na922 na923 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 77 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
    exact deny ((litBoth false 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104020 0 j = true → (∀ u ∈ ({2,3,6} : Finset V).erase j, Census.bit 104020 0 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na923 (aux923.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104020 0 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na921 (aux921.mpr hand)
    · exact na922 (aux922.mpr hand)

private theorem c37622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 939 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := (aux939.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 85 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 939 → ¬ v t A B 94 → False := by
  intro p deny
  have mem := ((aux939.mp p).2.1 2 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
  exact deny ((litBoth false 93 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 939 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := ((aux939.mp p).2.1 3 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
  exact deny ((litBoth false 92 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 939 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := ((aux939.mp p).2.1 6 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 939 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := ((aux939.mp p).2.1 6 (by decide)).1
  rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide,
      show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 87 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 78 → ¬ v t A B 939 → ¬ v t A B 86 → False := by
  intro p na939 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 77 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth false 85 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na939 (aux939.mpr hand)

private theorem c37631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 78 → ¬ v t A B 939 → ¬ v t A B 83 → False := by
  intro p na939 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 77 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth false 82 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na939 (aux939.mpr hand)

private theorem c37632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 78 → ¬ v t A B 939 → ¬ v t A B 80 → False := by
  intro p na939 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 77 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth false 79 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na939 (aux939.mpr hand)

private theorem c37633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 214 → False := by
  intro p deny
  have mem := (aux940.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 85 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 222 → False := by
  intro p deny
  have mem := ((aux940.mp p).2.1 2 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
  exact deny ((litBoth true 93 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := ((aux940.mp p).2.1 3 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
  exact deny ((litBoth true 92 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux940.mp p).2.1 6 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 216 → False := by
  intro p deny
  have mem := ((aux940.mp p).2.1 6 (by decide)).1
  rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide,
      show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 206 → ¬ v t A B 940 → ¬ v t A B 214 → False := by
  intro p na940 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 77 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth true 85 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na940 (aux940.mpr hand)

private theorem c37642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 206 → ¬ v t A B 940 → ¬ v t A B 211 → False := by
  intro p na940 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 77 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth true 82 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na940 (aux940.mpr hand)

private theorem c37643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104020) : v t A B 206 → ¬ v t A B 940 → ¬ v t A B 208 → False := by
  intro p na940 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 77 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth true 79 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104020 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104020 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na940 (aux940.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104020 i j = true) : False := by
  have agree : Realizes G t 104020 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104020 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104020.unsat (v t A B) (show R104020.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 27 (by decide), no 28 (by decide)⟩, ⟨no 29 (by decide), no 30 (by decide)⟩⟩, ⟨⟨no 31 (by decide), no 32 (by decide)⟩, ⟨no 33 (by decide), no 34 (by decide)⟩⟩⟩, ⟨⟨⟨no 35 (by decide), no 36 (by decide)⟩, ⟨no 37 (by decide), no 38 (by decide)⟩⟩, ⟨⟨no 41 (by decide), no 42 (by decide)⟩, ⟨no 50 (by decide), no 51 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 52 (by decide), no 55 (by decide)⟩, ⟨no 57 (by decide), no 58 (by decide)⟩⟩, ⟨⟨no 68 (by decide), no 69 (by decide)⟩, ⟨no 70 (by decide), no 71 (by decide)⟩⟩⟩, ⟨⟨⟨no 72 (by decide), no 74 (by decide)⟩, ⟨no 77 (by decide), no 78 (by decide)⟩⟩, ⟨⟨no 79 (by decide), no 80 (by decide)⟩, ⟨no 81 (by decide), no 82 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 83 (by decide), no 84 (by decide)⟩, ⟨no 85 (by decide), no 86 (by decide)⟩⟩, ⟨⟨no 87 (by decide), no 92 (by decide)⟩, ⟨no 93 (by decide), no 94 (by decide)⟩⟩⟩, ⟨⟨⟨no 99 (by decide), row608 h.agree (rest t A B)⟩, ⟨row609 h.agree (rest t A B), row611 h.agree (rest t A B)⟩⟩, ⟨⟨row612 h.agree (rest t A B), row613 h.agree (rest t A B)⟩, ⟨row617 h.agree (rest t A B), row622 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row623 h.agree (rest t A B), row630 h.agree (rest t A B)⟩, ⟨row631 h.agree (rest t A B), row719 h.agree (rest t A B)⟩⟩, ⟨⟨row720 h.agree (rest t A B), row721 h.agree (rest t A B)⟩, ⟨row723 h.agree (rest t A B), row725 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row726 h.agree (rest t A B), row727 h.agree (rest t A B)⟩, ⟨row731 h.agree (rest t A B), row733 h.agree (rest t A B)⟩⟩, ⟨⟨row734 h.agree (rest t A B), row756 h.agree (rest t A B)⟩, ⟨row757 h.agree (rest t A B), row758 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row759 h.agree (rest t A B), row890 h.agree (rest t A B)⟩, ⟨row891 h.agree (rest t A B), row904 h.agree (rest t A B)⟩⟩, ⟨⟨row928 h.agree (rest t A B), row1036 h.agree (rest t A B)⟩, ⟨row1037 h.agree (rest t A B), row1052 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1070 h.agree (rest t A B), row1152 h.agree (rest t A B)⟩, ⟨row1153 h.agree (rest t A B), row1166 h.agree (rest t A B)⟩⟩, ⟨⟨row1190 h.agree (rest t A B), row1298 h.agree (rest t A B)⟩, ⟨row1299 h.agree (rest t A B), row1314 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1332 h.agree (rest t A B), row1408 h.agree (rest t A B)⟩, ⟨row1409 h.agree (rest t A B), row1411 h.agree (rest t A B)⟩⟩, ⟨⟨row1412 h.agree (rest t A B), row1413 h.agree (rest t A B)⟩, ⟨row1423 h.agree (rest t A B), row1424 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1425 h.agree (rest t A B), row1448 h.agree (rest t A B)⟩, ⟨row1449 h.agree (rest t A B), row1562 h.agree (rest t A B)⟩⟩, ⟨⟨row1563 h.agree (rest t A B), row1564 h.agree (rest t A B)⟩, ⟨row1565 h.agree (rest t A B), row1634 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1635 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1648 h.agree (rest t A B)⟩, ⟨row1649 h.agree (rest t A B), row1654 h.agree (rest t A B)⟩⟩, ⟨⟨row1655 h.agree (rest t A B), row1748 h.agree (rest t A B)⟩, ⟨row1749 h.agree (rest t A B), row1758 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1761 h.agree (rest t A B), row1854 h.agree (rest t A B)⟩, ⟨row1855 h.agree (rest t A B), row1857 h.agree (rest t A B)⟩⟩, ⟨⟨row1858 h.agree (rest t A B), row1859 h.agree (rest t A B)⟩, ⟨row1866 h.agree (rest t A B), row1867 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1873 h.agree (rest t A B), row1998 h.agree (rest t A B)⟩, ⟨row1999 h.agree (rest t A B), row2000 h.agree (rest t A B)⟩⟩, ⟨⟨row2001 h.agree (rest t A B), row2094 h.agree (rest t A B)⟩, ⟨row2098 h.agree (rest t A B), row2099 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2109 h.agree (rest t A B), row2115 h.agree (rest t A B)⟩, ⟨row2127 h.agree (rest t A B), row2238 h.agree (rest t A B)⟩⟩, ⟨⟨row2240 h.agree (rest t A B), row2246 h.agree (rest t A B)⟩, ⟨row2247 h.agree (rest t A B), row2249 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2251 h.agree (rest t A B), row2263 h.agree (rest t A B)⟩, ⟨row2281 h.agree (rest t A B), row2289 h.agree (rest t A B)⟩⟩, ⟨⟨row2414 h.agree (rest t A B), row2415 h.agree (rest t A B)⟩, ⟨row2416 h.agree (rest t A B), row2417 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2596 h.agree (rest t A B), row2597 h.agree (rest t A B)⟩, ⟨row2613 h.agree (rest t A B), row2702 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2703 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2704 h.agree (rest t A B)⟩, ⟨row2705 h.agree (rest t A B), row2706 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2707 h.agree (rest t A B), row2804 h.agree (rest t A B)⟩, ⟨row2805 h.agree (rest t A B), row2810 h.agree (rest t A B)⟩⟩, ⟨⟨row2811 h.agree (rest t A B), row2910 h.agree (rest t A B)⟩, ⟨row2911 h.agree (rest t A B), row2913 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2914 h.agree (rest t A B), row2915 h.agree (rest t A B)⟩, ⟨row2923 h.agree (rest t A B), row2924 h.agree (rest t A B)⟩⟩, ⟨⟨row2925 h.agree (rest t A B), row2928 h.agree (rest t A B)⟩, ⟨row2946 h.agree (rest t A B), row2947 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3082 h.agree (rest t A B), row3083 h.agree (rest t A B)⟩, ⟨row3084 h.agree (rest t A B), row3085 h.agree (rest t A B)⟩⟩, ⟨⟨row3170 h.agree (rest t A B), row3171 h.agree (rest t A B)⟩, ⟨row3172 h.agree (rest t A B), row3173 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3175 h.agree (rest t A B), row3184 h.agree (rest t A B)⟩, ⟨row3185 h.agree (rest t A B), row3190 h.agree (rest t A B)⟩⟩, ⟨⟨row3191 h.agree (rest t A B), row3210 h.agree (rest t A B)⟩, ⟨row3211 h.agree (rest t A B), row3330 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3331 h.agree (rest t A B), row3332 h.agree (rest t A B)⟩, ⟨row3335 h.agree (rest t A B), row3336 h.agree (rest t A B)⟩⟩, ⟨⟨row3337 h.agree (rest t A B), row3341 h.agree (rest t A B)⟩, ⟨row3342 h.agree (rest t A B), row3343 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3345 h.agree (rest t A B), row3347 h.agree (rest t A B)⟩, ⟨row3354 h.agree (rest t A B), row3355 h.agree (rest t A B)⟩⟩, ⟨⟨row3372 h.agree (rest t A B), row3375 h.agree (rest t A B)⟩, ⟨row3378 h.agree (rest t A B), row3514 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3515 h.agree (rest t A B), row3516 h.agree (rest t A B)⟩, ⟨row3517 h.agree (rest t A B), row3540 h.agree (rest t A B)⟩⟩, ⟨⟨row3541 h.agree (rest t A B), row3660 h.agree (rest t A B)⟩, ⟨row3661 h.agree (rest t A B), row3663 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3668 h.agree (rest t A B), row3669 h.agree (rest t A B)⟩, ⟨row3670 h.agree (rest t A B), row3671 h.agree (rest t A B)⟩⟩, ⟨⟨row3764 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3765 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3767 h.agree (rest t A B), row3869 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3993 h.agree (rest t A B), row4117 h.agree (rest t A B)⟩, ⟨row4271 h.agree (rest t A B), row4421 h.agree (rest t A B)⟩⟩, ⟨⟨row4571 h.agree (rest t A B), row4697 h.agree (rest t A B)⟩, ⟨row4809 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4811 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4897 h.agree (rest t A B), row4999 h.agree (rest t A B)⟩, ⟨row5141 h.agree (rest t A B), row5307 h.agree (rest t A B)⟩⟩, ⟨⟨row5405 h.agree (rest t A B), row5563 h.agree (rest t A B)⟩, ⟨row5683 h.agree (rest t A B), row5803 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5804 h.agree (rest t A B), row5805 h.agree (rest t A B)⟩, ⟨row5806 h.agree (rest t A B), row5807 h.agree (rest t A B)⟩⟩, ⟨⟨row5904 h.agree (rest t A B), row5905 h.agree (rest t A B)⟩, ⟨row5910 h.agree (rest t A B), row5911 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5921 h.agree (rest t A B), row6010 h.agree (rest t A B)⟩, ⟨row6013 h.agree (rest t A B), row6023 h.agree (rest t A B)⟩⟩, ⟨⟨row6024 h.agree (rest t A B), row6025 h.agree (rest t A B)⟩, ⟨row6030 h.agree (rest t A B), row6047 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6182 h.agree (rest t A B), row6183 h.agree (rest t A B)⟩, ⟨row6184 h.agree (rest t A B), row6185 h.agree (rest t A B)⟩⟩, ⟨⟨row6225 h.agree (rest t A B), row6270 h.agree (rest t A B)⟩, ⟨row6273 h.agree (rest t A B), row6274 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6282 h.agree (rest t A B), row6283 h.agree (rest t A B)⟩, ⟨row6291 h.agree (rest t A B), row6310 h.agree (rest t A B)⟩⟩, ⟨⟨row6311 h.agree (rest t A B), row6338 h.agree (rest t A B)⟩, ⟨row6432 h.agree (rest t A B), row6437 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row6438 h.agree (rest t A B), row6440 h.agree (rest t A B)⟩, ⟨row6443 h.agree (rest t A B), row6445 h.agree (rest t A B)⟩⟩, ⟨⟨row6452 h.agree (rest t A B), row6453 h.agree (rest t A B)⟩, ⟨row6472 h.agree (rest t A B), row6480 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6614 h.agree (rest t A B), row6615 h.agree (rest t A B)⟩, ⟨row6616 h.agree (rest t A B), row6617 h.agree (rest t A B)⟩⟩, ⟨⟨row6640 h.agree (rest t A B), row6641 h.agree (rest t A B)⟩, ⟨row6643 h.agree (rest t A B), row6760 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6761 h.agree (rest t A B), row6762 h.agree (rest t A B)⟩, ⟨row6763 h.agree (rest t A B), row6768 h.agree (rest t A B)⟩⟩, ⟨⟨row6769 h.agree (rest t A B), row6770 h.agree (rest t A B)⟩, ⟨row6771 h.agree (rest t A B), row6864 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row6865 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6878 h.agree (rest t A B)⟩, ⟨row6879 h.agree (rest t A B), row6884 h.agree (rest t A B)⟩⟩, ⟨⟨row6885 h.agree (rest t A B), row6978 h.agree (rest t A B)⟩, ⟨row6979 h.agree (rest t A B), row6990 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6991 h.agree (rest t A B), row7084 h.agree (rest t A B)⟩, ⟨row7086 h.agree (rest t A B), row7087 h.agree (rest t A B)⟩⟩, ⟨⟨row7095 h.agree (rest t A B), row7097 h.agree (rest t A B)⟩, ⟨row7100 h.agree (rest t A B), row7101 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7111 h.agree (rest t A B), row7228 h.agree (rest t A B)⟩, ⟨row7229 h.agree (rest t A B), row7230 h.agree (rest t A B)⟩⟩, ⟨⟨row7231 h.agree (rest t A B), row7324 h.agree (rest t A B)⟩, ⟨row7326 h.agree (rest t A B), row7327 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7335 h.agree (rest t A B), row7336 h.agree (rest t A B)⟩, ⟨row7337 h.agree (rest t A B), row7344 h.agree (rest t A B)⟩⟩, ⟨⟨row7345 h.agree (rest t A B), row7356 h.agree (rest t A B)⟩, ⟨row7357 h.agree (rest t A B), row7469 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7474 h.agree (rest t A B), row7475 h.agree (rest t A B)⟩, ⟨row7478 h.agree (rest t A B), row7481 h.agree (rest t A B)⟩⟩, ⟨⟨row7482 h.agree (rest t A B), row7491 h.agree (rest t A B)⟩, ⟨row7513 h.agree (rest t A B), row7516 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7517 h.agree (rest t A B), row7644 h.agree (rest t A B)⟩, ⟨row7645 h.agree (rest t A B), row7646 h.agree (rest t A B)⟩⟩, ⟨⟨row7647 h.agree (rest t A B), row7826 h.agree (rest t A B)⟩, ⟨row7827 h.agree (rest t A B), row7842 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7843 h.agree (rest t A B), row7932 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7933 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9972 h.agree (rest t A B)⟩⟩, ⟨⟨row9973 h.agree (rest t A B), row9974 h.agree (rest t A B)⟩, ⟨row9975 h.agree (rest t A B), row9976 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9977 h.agree (rest t A B), row9981 h.agree (rest t A B)⟩, ⟨row9983 h.agree (rest t A B), row9991 h.agree (rest t A B)⟩⟩, ⟨⟨row10082 h.agree (rest t A B), row10083 h.agree (rest t A B)⟩, ⟨row10084 h.agree (rest t A B), row10085 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10160 h.agree (rest t A B), row10161 h.agree (rest t A B)⟩, ⟨row10172 h.agree (rest t A B), row10173 h.agree (rest t A B)⟩⟩, ⟨⟨row10224 h.agree (rest t A B), row10306 h.agree (rest t A B)⟩, ⟨row10307 h.agree (rest t A B), row10316 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10318 h.agree (rest t A B), row10422 h.agree (rest t A B)⟩, ⟨row10423 h.agree (rest t A B), row10434 h.agree (rest t A B)⟩⟩, ⟨⟨row10568 h.agree (rest t A B), row10569 h.agree (rest t A B)⟩, ⟨row10578 h.agree (rest t A B), row10579 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10580 h.agree (rest t A B), row10581 h.agree (rest t A B)⟩, ⟨row10678 h.agree (rest t A B), row10679 h.agree (rest t A B)⟩⟩, ⟨⟨row10680 h.agree (rest t A B), row10681 h.agree (rest t A B)⟩, ⟨row10682 h.agree (rest t A B), row10683 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10707 h.agree (rest t A B), row10727 h.agree (rest t A B)⟩, ⟨row10833 h.agree (rest t A B), row10835 h.agree (rest t A B)⟩⟩, ⟨⟨row10837 h.agree (rest t A B), row10839 h.agree (rest t A B)⟩, ⟨row10841 h.agree (rest t A B), row10842 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10843 h.agree (rest t A B), row10845 h.agree (rest t A B)⟩, ⟨row10847 h.agree (rest t A B), row10848 h.agree (rest t A B)⟩⟩, ⟨⟨row10849 h.agree (rest t A B), row10853 h.agree (rest t A B)⟩, ⟨row10879 h.agree (rest t A B), row10881 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row10998 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10999 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16082 h.agree (rest t A B), row16083 h.agree (rest t A B)⟩⟩, ⟨⟨row16084 h.agree (rest t A B), row16085 h.agree (rest t A B)⟩, ⟨row16098 h.agree (rest t A B), row16099 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16180 h.agree (rest t A B), row16181 h.agree (rest t A B)⟩, ⟨row16182 h.agree (rest t A B), row16183 h.agree (rest t A B)⟩⟩, ⟨⟨row16185 h.agree (rest t A B), row16186 h.agree (rest t A B)⟩, ⟨row16188 h.agree (rest t A B), row16195 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16199 h.agree (rest t A B), row16204 h.agree (rest t A B)⟩, ⟨row16205 h.agree (rest t A B), row16310 h.agree (rest t A B)⟩⟩, ⟨⟨row16311 h.agree (rest t A B), row16312 h.agree (rest t A B)⟩, ⟨row16313 h.agree (rest t A B), row16357 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16452 h.agree (rest t A B), row16453 h.agree (rest t A B)⟩, ⟨row16454 h.agree (rest t A B), row16455 h.agree (rest t A B)⟩⟩, ⟨⟨row16456 h.agree (rest t A B), row16457 h.agree (rest t A B)⟩, ⟨row16556 h.agree (rest t A B), row16557 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16561 h.agree (rest t A B), row16566 h.agree (rest t A B)⟩, ⟨row16576 h.agree (rest t A B), row16577 h.agree (rest t A B)⟩⟩, ⟨⟨row16616 h.agree (rest t A B), row16617 h.agree (rest t A B)⟩, ⟨row16718 h.agree (rest t A B), row16719 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16720 h.agree (rest t A B), row16721 h.agree (rest t A B)⟩, ⟨row16722 h.agree (rest t A B), row16723 h.agree (rest t A B)⟩⟩, ⟨⟨row16724 h.agree (rest t A B), row16727 h.agree (rest t A B)⟩, ⟨row16736 h.agree (rest t A B), row16748 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16750 h.agree (rest t A B), row16751 h.agree (rest t A B)⟩, ⟨row16856 h.agree (rest t A B), row16857 h.agree (rest t A B)⟩⟩, ⟨⟨row16858 h.agree (rest t A B), row16860 h.agree (rest t A B)⟩, ⟨row16861 h.agree (rest t A B), row16872 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16873 h.agree (rest t A B), row16874 h.agree (rest t A B)⟩, ⟨row16875 h.agree (rest t A B), row16876 h.agree (rest t A B)⟩⟩, ⟨⟨row16877 h.agree (rest t A B), row16963 h.agree (rest t A B)⟩, ⟨row17048 h.agree (rest t A B), row17049 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row17052 h.agree (rest t A B), row17053 h.agree (rest t A B)⟩, ⟨row17058 h.agree (rest t A B), row17059 h.agree (rest t A B)⟩⟩, ⟨⟨row17146 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17147 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17150 h.agree (rest t A B), row17151 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17152 h.agree (rest t A B), row17153 h.agree (rest t A B)⟩, ⟨row17248 h.agree (rest t A B), row17249 h.agree (rest t A B)⟩⟩, ⟨⟨row17250 h.agree (rest t A B), row17254 h.agree (rest t A B)⟩, ⟨row17256 h.agree (rest t A B), row17257 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17262 h.agree (rest t A B), row17263 h.agree (rest t A B)⟩, ⟨row17264 h.agree (rest t A B), row17378 h.agree (rest t A B)⟩⟩, ⟨⟨row17379 h.agree (rest t A B), row17380 h.agree (rest t A B)⟩, ⟨row17381 h.agree (rest t A B), row17424 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17520 h.agree (rest t A B), row17522 h.agree (rest t A B)⟩, ⟨row17523 h.agree (rest t A B), row17524 h.agree (rest t A B)⟩⟩, ⟨⟨row17525 h.agree (rest t A B), row17624 h.agree (rest t A B)⟩, ⟨row17625 h.agree (rest t A B), row17626 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17627 h.agree (rest t A B), row17634 h.agree (rest t A B)⟩, ⟨row17635 h.agree (rest t A B), row17644 h.agree (rest t A B)⟩⟩, ⟨⟨row17645 h.agree (rest t A B), row17786 h.agree (rest t A B)⟩, ⟨row17787 h.agree (rest t A B), row17788 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17790 h.agree (rest t A B), row17791 h.agree (rest t A B)⟩, ⟨row17792 h.agree (rest t A B), row17793 h.agree (rest t A B)⟩⟩, ⟨⟨row17804 h.agree (rest t A B), row17818 h.agree (rest t A B)⟩, ⟨row17819 h.agree (rest t A B), row17924 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17926 h.agree (rest t A B), row17927 h.agree (rest t A B)⟩, ⟨row17928 h.agree (rest t A B), row17929 h.agree (rest t A B)⟩⟩, ⟨⟨row17940 h.agree (rest t A B), row17941 h.agree (rest t A B)⟩, ⟨row17942 h.agree (rest t A B), row17943 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17944 h.agree (rest t A B), row18116 h.agree (rest t A B)⟩, ⟨row18117 h.agree (rest t A B), row18120 h.agree (rest t A B)⟩⟩, ⟨⟨row18121 h.agree (rest t A B), row18126 h.agree (rest t A B)⟩, ⟨row18127 h.agree (rest t A B), row18214 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row18215 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18216 h.agree (rest t A B)⟩, ⟨row18217 h.agree (rest t A B), row18224 h.agree (rest t A B)⟩⟩, ⟨⟨row18225 h.agree (rest t A B), row18336 h.agree (rest t A B)⟩, ⟨row18337 h.agree (rest t A B), row18440 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18441 h.agree (rest t A B), row18540 h.agree (rest t A B)⟩, ⟨row18541 h.agree (rest t A B), row18542 h.agree (rest t A B)⟩⟩, ⟨⟨row18543 h.agree (rest t A B), row18665 h.agree (rest t A B)⟩, ⟨row18670 h.agree (rest t A B), row18694 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18695 h.agree (rest t A B), row18836 h.agree (rest t A B)⟩, ⟨row18837 h.agree (rest t A B), row18982 h.agree (rest t A B)⟩⟩, ⟨⟨row18990 h.agree (rest t A B), row18991 h.agree (rest t A B)⟩, ⟨row19130 h.agree (rest t A B), row19134 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19135 h.agree (rest t A B), row19258 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19259 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19262 h.agree (rest t A B)⟩⟩, ⟨⟨row19263 h.agree (rest t A B), row19341 h.agree (rest t A B)⟩, ⟨row19344 h.agree (rest t A B), row19450 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19454 h.agree (rest t A B), row19455 h.agree (rest t A B)⟩, ⟨row19558 h.agree (rest t A B), row19560 h.agree (rest t A B)⟩⟩, ⟨⟨row19561 h.agree (rest t A B), row19576 h.agree (rest t A B)⟩, ⟨row19702 h.agree (rest t A B), row19703 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19732 h.agree (rest t A B), row19810 h.agree (rest t A B)⟩, ⟨row19865 h.agree (rest t A B), row19958 h.agree (rest t A B)⟩⟩, ⟨⟨row19968 h.agree (rest t A B), row19969 h.agree (rest t A B)⟩, ⟨row20020 h.agree (rest t A B), row20108 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20110 h.agree (rest t A B), row20132 h.agree (rest t A B)⟩, ⟨row20135 h.agree (rest t A B), row20266 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row20267 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20270 h.agree (rest t A B)⟩, ⟨row20271 h.agree (rest t A B), row20272 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20273 h.agree (rest t A B), row20286 h.agree (rest t A B)⟩, ⟨row20287 h.agree (rest t A B), row20368 h.agree (rest t A B)⟩⟩, ⟨⟨row20369 h.agree (rest t A B), row20374 h.agree (rest t A B)⟩, ⟨row20375 h.agree (rest t A B), row20378 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row20379 h.agree (rest t A B), row20470 h.agree (rest t A B)⟩, ⟨row20471 h.agree (rest t A B), row20472 h.agree (rest t A B)⟩⟩, ⟨⟨row20473 h.agree (rest t A B), row20516 h.agree (rest t A B)⟩, ⟨row20608 h.agree (rest t A B), row20609 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20610 h.agree (rest t A B), row20611 h.agree (rest t A B)⟩, ⟨row20612 h.agree (rest t A B), row20613 h.agree (rest t A B)⟩⟩, ⟨⟨row20616 h.agree (rest t A B), row20620 h.agree (rest t A B)⟩, ⟨row20621 h.agree (rest t A B), row20623 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20632 h.agree (rest t A B), row20633 h.agree (rest t A B)⟩, ⟨row20746 h.agree (rest t A B), row20747 h.agree (rest t A B)⟩⟩, ⟨⟨row20749 h.agree (rest t A B), row20750 h.agree (rest t A B)⟩, ⟨row20751 h.agree (rest t A B), row20758 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20759 h.agree (rest t A B), row20760 h.agree (rest t A B)⟩, ⟨row20761 h.agree (rest t A B), row20912 h.agree (rest t A B)⟩⟩, ⟨⟨row20913 h.agree (rest t A B), row20914 h.agree (rest t A B)⟩, ⟨row20915 h.agree (rest t A B), row20920 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20921 h.agree (rest t A B), row21016 h.agree (rest t A B)⟩, ⟨row21017 h.agree (rest t A B), row21018 h.agree (rest t A B)⟩⟩, ⟨⟨row21019 h.agree (rest t A B), row21021 h.agree (rest t A B)⟩, ⟨row21030 h.agree (rest t A B), row21044 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21045 h.agree (rest t A B), row21046 h.agree (rest t A B)⟩, ⟨row21047 h.agree (rest t A B), row21206 h.agree (rest t A B)⟩⟩, ⟨⟨row21207 h.agree (rest t A B), row21208 h.agree (rest t A B)⟩, ⟨row21209 h.agree (rest t A B), row21210 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21211 h.agree (rest t A B), row21212 h.agree (rest t A B)⟩, ⟨row21213 h.agree (rest t A B), row21218 h.agree (rest t A B)⟩⟩, ⟨⟨row21219 h.agree (rest t A B), row21241 h.agree (rest t A B)⟩, ⟨row21242 h.agree (rest t A B), row21243 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21334 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21335 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row21336 h.agree (rest t A B), row21337 h.agree (rest t A B)⟩⟩, ⟨⟨row21342 h.agree (rest t A B), row21343 h.agree (rest t A B)⟩, ⟨row21435 h.agree (rest t A B), row21436 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row21437 h.agree (rest t A B), row21540 h.agree (rest t A B)⟩, ⟨row21541 h.agree (rest t A B), row21543 h.agree (rest t A B)⟩⟩, ⟨⟨row21553 h.agree (rest t A B), row21668 h.agree (rest t A B)⟩, ⟨row21669 h.agree (rest t A B), row21683 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21802 h.agree (rest t A B), row21803 h.agree (rest t A B)⟩, ⟨row21918 h.agree (rest t A B), row21919 h.agree (rest t A B)⟩⟩, ⟨⟨row21920 h.agree (rest t A B), row21921 h.agree (rest t A B)⟩, ⟨row21923 h.agree (rest t A B), row21929 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22044 h.agree (rest t A B), row22045 h.agree (rest t A B)⟩, ⟨row22053 h.agree (rest t A B), row22061 h.agree (rest t A B)⟩⟩, ⟨⟨row22081 h.agree (rest t A B), row22210 h.agree (rest t A B)⟩, ⟨row22211 h.agree (rest t A B), row22212 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22213 h.agree (rest t A B), row22227 h.agree (rest t A B)⟩, ⟨row22382 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22383 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row22390 h.agree (rest t A B), row22391 h.agree (rest t A B)⟩, ⟨row22482 h.agree (rest t A B), row22483 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22608 h.agree (rest t A B), row22609 h.agree (rest t A B)⟩, ⟨row22716 h.agree (rest t A B), row22717 h.agree (rest t A B)⟩⟩, ⟨⟨row22856 h.agree (rest t A B), row22857 h.agree (rest t A B)⟩, ⟨row22966 h.agree (rest t A B), row22969 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22994 h.agree (rest t A B), row23122 h.agree (rest t A B)⟩, ⟨row23163 h.agree (rest t A B), row23260 h.agree (rest t A B)⟩⟩, ⟨⟨row23261 h.agree (rest t A B), row23430 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23431 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23436 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23437 h.agree (rest t A B), row23515 h.agree (rest t A B)⟩, ⟨row23516 h.agree (rest t A B), row23517 h.agree (rest t A B)⟩⟩, ⟨⟨row23620 h.agree (rest t A B), row23621 h.agree (rest t A B)⟩, ⟨row23625 h.agree (rest t A B), row23754 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23755 h.agree (rest t A B), row23758 h.agree (rest t A B)⟩, ⟨row23759 h.agree (rest t A B), row23884 h.agree (rest t A B)⟩⟩, ⟨⟨row23885 h.agree (rest t A B), row23996 h.agree (rest t A B)⟩, ⟨row23997 h.agree (rest t A B), row24007 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row24142 h.agree (rest t A B), row24149 h.agree (rest t A B)⟩, ⟨row24179 h.agree (rest t A B), row24334 h.agree (rest t A B)⟩⟩, ⟨⟨row24335 h.agree (rest t A B), row24456 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24457 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24460 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24461 h.agree (rest t A B), row24462 h.agree (rest t A B)⟩, ⟨row24537 h.agree (rest t A B), row24542 h.agree (rest t A B)⟩⟩, ⟨⟨row24554 h.agree (rest t A B), row24678 h.agree (rest t A B)⟩, ⟨row24679 h.agree (rest t A B), row24780 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24781 h.agree (rest t A B), row24911 h.agree (rest t A B)⟩, ⟨row24912 h.agree (rest t A B), row25021 h.agree (rest t A B)⟩⟩, ⟨⟨row25040 h.agree (rest t A B), row25050 h.agree (rest t A B)⟩, ⟨row25202 h.agree (rest t A B), row25203 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25204 h.agree (rest t A B), row25360 h.agree (rest t A B)⟩, ⟨row25362 h.agree (rest t A B), row25375 h.agree (rest t A B)⟩⟩, ⟨⟨row25482 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25483 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row26530 h.agree (rest t A B), row26531 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26532 h.agree (rest t A B), row26533 h.agree (rest t A B)⟩, ⟨row26545 h.agree (rest t A B), row26628 h.agree (rest t A B)⟩⟩, ⟨⟨row26629 h.agree (rest t A B), row26635 h.agree (rest t A B)⟩, ⟨row26638 h.agree (rest t A B), row26639 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26730 h.agree (rest t A B), row26731 h.agree (rest t A B)⟩, ⟨row26732 h.agree (rest t A B), row26733 h.agree (rest t A B)⟩⟩, ⟨⟨row26868 h.agree (rest t A B), row26869 h.agree (rest t A B)⟩, ⟨row26870 h.agree (rest t A B), row26871 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26873 h.agree (rest t A B), row26874 h.agree (rest t A B)⟩, ⟨row26876 h.agree (rest t A B), row26877 h.agree (rest t A B)⟩⟩, ⟨⟨row26879 h.agree (rest t A B), row26882 h.agree (rest t A B)⟩, ⟨row26883 h.agree (rest t A B), row26892 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26893 h.agree (rest t A B), row27006 h.agree (rest t A B)⟩, ⟨row27007 h.agree (rest t A B), row27008 h.agree (rest t A B)⟩⟩, ⟨⟨row27009 h.agree (rest t A B), row27010 h.agree (rest t A B)⟩, ⟨row27011 h.agree (rest t A B), row27018 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row27019 h.agree (rest t A B), row27020 h.agree (rest t A B)⟩, ⟨row27021 h.agree (rest t A B), row27172 h.agree (rest t A B)⟩⟩, ⟨⟨row27173 h.agree (rest t A B), row27174 h.agree (rest t A B)⟩, ⟨row27175 h.agree (rest t A B), row27180 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27181 h.agree (rest t A B), row27276 h.agree (rest t A B)⟩, ⟨row27277 h.agree (rest t A B), row27278 h.agree (rest t A B)⟩⟩, ⟨⟨row27279 h.agree (rest t A B), row27280 h.agree (rest t A B)⟩, ⟨row27281 h.agree (rest t A B), row27290 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27291 h.agree (rest t A B), row27304 h.agree (rest t A B)⟩, ⟨row27305 h.agree (rest t A B), row27306 h.agree (rest t A B)⟩⟩, ⟨⟨row27307 h.agree (rest t A B), row27466 h.agree (rest t A B)⟩, ⟨row27467 h.agree (rest t A B), row27468 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27470 h.agree (rest t A B), row27471 h.agree (rest t A B)⟩, ⟨row27472 h.agree (rest t A B), row27474 h.agree (rest t A B)⟩⟩, ⟨⟨row27477 h.agree (rest t A B), row27501 h.agree (rest t A B)⟩, ⟨row27502 h.agree (rest t A B), row27503 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row27594 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27595 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row27596 h.agree (rest t A B), row27597 h.agree (rest t A B)⟩⟩, ⟨⟨row27600 h.agree (rest t A B), row27601 h.agree (rest t A B)⟩, ⟨row27678 h.agree (rest t A B), row27679 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27680 h.agree (rest t A B), row27681 h.agree (rest t A B)⟩, ⟨row27784 h.agree (rest t A B), row27785 h.agree (rest t A B)⟩⟩, ⟨⟨row27786 h.agree (rest t A B), row27918 h.agree (rest t A B)⟩, ⟨row27919 h.agree (rest t A B), row28048 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row28049 h.agree (rest t A B), row28158 h.agree (rest t A B)⟩, ⟨row28161 h.agree (rest t A B), row28171 h.agree (rest t A B)⟩⟩, ⟨⟨row28306 h.agree (rest t A B), row28307 h.agree (rest t A B)⟩, ⟨row28343 h.agree (rest t A B), row28500 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28501 h.agree (rest t A B), row28512 h.agree (rest t A B)⟩, ⟨row28513 h.agree (rest t A B), row28620 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row28621 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row28625 h.agree (rest t A B)⟩, ⟨row28626 h.agree (rest t A B), row28633 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row28701 h.agree (rest t A B), row28702 h.agree (rest t A B)⟩, ⟨row28703 h.agree (rest t A B), row28713 h.agree (rest t A B)⟩⟩, ⟨⟨row28715 h.agree (rest t A B), row28839 h.agree (rest t A B)⟩, ⟨row28842 h.agree (rest t A B), row28843 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28944 h.agree (rest t A B), row28947 h.agree (rest t A B)⟩, ⟨row28948 h.agree (rest t A B), row29075 h.agree (rest t A B)⟩⟩, ⟨⟨row29076 h.agree (rest t A B), row29184 h.agree (rest t A B)⟩, ⟨row29185 h.agree (rest t A B), row29187 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29215 h.agree (rest t A B), row29366 h.agree (rest t A B)⟩, ⟨row29367 h.agree (rest t A B), row29379 h.agree (rest t A B)⟩⟩, ⟨⟨row29525 h.agree (rest t A B), row29526 h.agree (rest t A B)⟩, ⟨row29555 h.agree (rest t A B), row29646 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row29647 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row29648 h.agree (rest t A B)⟩, ⟨row29649 h.agree (rest t A B), row29655 h.agree (rest t A B)⟩⟩, ⟨⟨row29747 h.agree (rest t A B), row29748 h.agree (rest t A B)⟩, ⟨row29749 h.agree (rest t A B), row29853 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row29854 h.agree (rest t A B), row29980 h.agree (rest t A B)⟩, ⟨row29981 h.agree (rest t A B), row30114 h.agree (rest t A B)⟩⟩, ⟨⟨row30115 h.agree (rest t A B), row30230 h.agree (rest t A B)⟩, ⟨row30233 h.agree (rest t A B), row30241 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30356 h.agree (rest t A B), row30357 h.agree (rest t A B)⟩, ⟨row30524 h.agree (rest t A B), row30525 h.agree (rest t A B)⟩⟩, ⟨⟨row30694 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30695 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row30702 h.agree (rest t A B), row30796 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30812 h.agree (rest t A B), row30920 h.agree (rest t A B)⟩, ⟨row31028 h.agree (rest t A B), row31042 h.agree (rest t A B)⟩⟩, ⟨⟨row31164 h.agree (rest t A B), row31278 h.agree (rest t A B)⟩, ⟨row31298 h.agree (rest t A B), row31434 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31436 h.agree (rest t A B), row31570 h.agree (rest t A B)⟩, ⟨row31572 h.agree (rest t A B), row31742 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row32789 h.agree (rest t A B), row32790 h.agree (rest t A B)⟩, ⟨row32791 h.agree (rest t A B), row32796 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row32866 h.agree (rest t A B), row32867 h.agree (rest t A B)⟩, ⟨row32872 h.agree (rest t A B), row32873 h.agree (rest t A B)⟩⟩, ⟨⟨row32976 h.agree (rest t A B), row32982 h.agree (rest t A B)⟩, ⟨row32983 h.agree (rest t A B), row33086 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row33087 h.agree (rest t A B), row33088 h.agree (rest t A B)⟩, ⟨row33091 h.agree (rest t A B), row33097 h.agree (rest t A B)⟩⟩, ⟨⟨row33230 h.agree (rest t A B), row33232 h.agree (rest t A B)⟩, ⟨row33233 h.agree (rest t A B), row33239 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row33330 h.agree (rest t A B), row33338 h.agree (rest t A B)⟩, ⟨row33339 h.agree (rest t A B), row33341 h.agree (rest t A B)⟩⟩, ⟨⟨row33486 h.agree (rest t A B), row33487 h.agree (rest t A B)⟩, ⟨row33494 h.agree (rest t A B), row33495 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row33636 h.agree (rest t A B), row33637 h.agree (rest t A B)⟩, ⟨row33655 h.agree (rest t A B), row33656 h.agree (rest t A B)⟩⟩, ⟨⟨row33794 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row33795 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row33797 h.agree (rest t A B), row33799 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row33802 h.agree (rest t A B), row33809 h.agree (rest t A B)⟩, ⟨row33916 h.agree (rest t A B), row33917 h.agree (rest t A B)⟩⟩, ⟨⟨row34020 h.agree (rest t A B), row34021 h.agree (rest t A B)⟩, ⟨row34122 h.agree (rest t A B), row34123 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row34245 h.agree (rest t A B), row34259 h.agree (rest t A B)⟩, ⟨row34270 h.agree (rest t A B), row34271 h.agree (rest t A B)⟩⟩, ⟨⟨row34409 h.agree (rest t A B), row34416 h.agree (rest t A B)⟩, ⟨row34417 h.agree (rest t A B), row34562 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row34571 h.agree (rest t A B), row34711 h.agree (rest t A B)⟩, ⟨row34712 h.agree (rest t A B), row34713 h.agree (rest t A B)⟩⟩, ⟨⟨row34725 h.agree (rest t A B), row34838 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row34839 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c36928 h⟩⟩⟩, ⟨⟨⟨c36930 h, c36932 h⟩, ⟨c36934 h, c36952 h⟩⟩, ⟨⟨c36953 h, c36954⟩, ⟨c36963, c36965⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c36967, c36968 h⟩, ⟨c36969, c36972⟩⟩, ⟨⟨c36976, c36983 h⟩, ⟨c36984 h, c36985⟩⟩⟩, ⟨⟨⟨c36986, c36990⟩, ⟨c36994, c36996⟩⟩, ⟨⟨c36998, c36999 h⟩, ⟨c37003, c37007⟩⟩⟩⟩, ⟨⟨⟨⟨c37014 h, c37015 h⟩, ⟨c37017, c37018⟩⟩, ⟨⟨c37021, c37030 h⟩, ⟨c37033, c37037⟩⟩⟩, ⟨⟨⟨c37045 h, c37046 h⟩, ⟨c37047, c37048⟩⟩, ⟨⟨c37052, c37056⟩, ⟨c37058, c37060⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c37061 h, c37064⟩, ⟨c37068, c37076 h⟩⟩, ⟨⟨c37077 h, c37079⟩, ⟨c37083, c37107 h⟩⟩⟩, ⟨⟨⟨c37108 h, c37118⟩, ⟨c37120, c37122⟩⟩, ⟨⟨c37123 h, c37127⟩, ⟨c37131, c37146 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37147 h, c37148⟩, ⟨c37149, c37152⟩⟩, ⟨⟨c37153, c37157⟩, ⟨c37159, c37161⟩⟩⟩, ⟨⟨⟨c37177 h, c37178 h⟩, ⟨c37180, c37181⟩⟩, ⟨⟨c37184, c37216 h⟩, ⟨c37217 h, c37218 h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c37219 h, c37221 h⟩, ⟨c37224, c37252⟩⟩, ⟨⟨c37255, c37257⟩, ⟨c37259, c37260⟩⟩⟩, ⟨⟨⟨c37263, c37265⟩, ⟨c37268 h, c37269 h⟩⟩, ⟨⟨c37271, c37272⟩, ⟨c37275 h, c37277⟩⟩⟩⟩, ⟨⟨⟨⟨c37281 h, c37285⟩, ⟨c37292, c37298⟩⟩, ⟨⟨c37299, c37300⟩, ⟨c37302, c37304⟩⟩⟩, ⟨⟨⟨c37306, c37307⟩, ⟨c37308, c37310⟩⟩, ⟨⟨c37312, c37315 h⟩, ⟨c37316 h, c37318⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c37346, c37347⟩, ⟨c37349, c37351⟩⟩, ⟨⟨c37353, c37354⟩, ⟨c37355, c37357⟩⟩⟩, ⟨⟨⟨c37359, c37361⟩, ⟨c37362 h, c37363 h⟩⟩, ⟨⟨c37364 h, c37365⟩, ⟨c37394, c37396⟩⟩⟩⟩, ⟨⟨⟨⟨c37398, c37402⟩, ⟨c37404, c37406⟩⟩, ⟨⟨c37409 h, c37415⟩, ⟨c37423, c37428⟩⟩⟩, ⟨⟨⟨c37458 h, c37462⟩, ⟨c37464, c37470⟩⟩, ⟨⟨c37472, c37475⟩, ⟨c37476, c37479 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c37481, c37484⟩, ⟨c37489, c37496⟩⟩, ⟨⟨c37502, c37503 h⟩, ⟨c37504 h, c37505 h⟩⟩⟩, ⟨⟨⟨c37506, c37507⟩, ⟨c37509, c37511⟩⟩, ⟨⟨c37512, c37514 h⟩, ⟨c37515 h, c37516 h⟩⟩⟩⟩, ⟨⟨⟨⟨c37517, c37518⟩, ⟨c37520, c37522⟩⟩, ⟨⟨c37523, c37525 h⟩, ⟨c37526 h, c37527 h⟩⟩⟩, ⟨⟨⟨c37531, c37533⟩, ⟨c37539, c37541⟩⟩, ⟨⟨c37544, c37574 h⟩, ⟨c37622, c37623⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c37625, c37627⟩, ⟨c37628, c37630 h⟩⟩, ⟨⟨c37631 h, c37632 h⟩, ⟨c37633, c37634⟩⟩⟩, ⟨⟨⟨c37636, c37638⟩, ⟨c37639, c37641 h⟩⟩, ⟨c37642 h, c37643 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104020
