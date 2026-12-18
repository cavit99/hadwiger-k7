import Section6Pilot.Attach39664
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch07
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39664
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39664 Attach39664 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 743 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 746 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 749 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 752 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 755 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 756 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3
  | 757 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6
  | 761 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 762 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3
  | 763 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6
  | 767 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,2,4,6⟩
  | 773 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,2,4,6⟩
  | 776 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,1,2⟩
  | 777 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,1,2⟩ 4
  | 778 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,1,2⟩ 6
  | 779 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,4,2⟩
  | 782 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,2,1,6⟩
  | 783 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,2,1,6⟩ 2
  | 784 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,2,1,6⟩ 4
  | 788 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,2,1,6⟩
  | 789 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,2,1,6⟩ 2
  | 790 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,2,1,6⟩ 4
  | 809 => ordFull t A {3,5,6} {0,1,2} 4 2
  | 810 => ordFull t B {3,5,6} {0,1,2} 4 2
  | 820 => endFull t B A {0,1,2} {4,5,6} 3 4
  | 827 => ordFull t B {0,1,2} {4,5,6} 3 5
  | 828 => ordFull t B {0,1,2} {4,5,6} 3 6
  | 829 => ordFull t A {4,5,6} {0,1,2} 3 0
  | 830 => ordFull t B {4,5,6} {0,1,2} 3 0
  | 831 => endFull t A B {0,3,5} {1,2,6} 4 1
  | 838 => ordFull t A {0,3,5} {1,2,6} 4 2
  | 839 => ordFull t A {0,3,5} {1,2,6} 4 6
  | 849 => ordFull t A {1,2,6} {0,3,5} 4 5
  | 850 => ordFull t B {1,2,6} {0,3,5} 4 5
  | 851 => ordFull t A {0,3,5} {2,4,6} 1 2
  | 852 => endFull t A B {0,3,5} {2,4,6} 1 4
  | 859 => ordFull t A {0,3,5} {2,4,6} 1 6
  | 869 => ordFull t A {2,4,6} {0,3,5} 1 0
  | 870 => ordFull t B {2,4,6} {0,3,5} 1 0
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39664.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach39664.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach39664.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach39664.val Selector.valuation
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
    v t A B 743 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,2,4,6⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,2,4,6⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,1,2⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,1,2⟩ 4 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,1,2⟩ 6 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,4,2⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,2,1,6⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,2,1,6⟩ 2 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

private theorem aux784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 784 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,2,1,6⟩ 4 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 784 (by decide)]
  rfl

private theorem aux788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 788 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,2,1,6⟩ := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 788 (by decide)]
  rfl

private theorem aux789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 789 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,2,1,6⟩ 2 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 789 (by decide)]
  rfl

private theorem aux790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 790 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,2,1,6⟩ 4 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 790 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ ordFull t A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 810 ↔ ordFull t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 810 (by decide)]
  rfl

private theorem aux820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 820 ↔ endFull t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 820 (by decide)]
  rfl

private theorem aux827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 827 ↔ ordFull t B {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 827 (by decide)]
  rfl

private theorem aux828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 828 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 828 (by decide)]
  rfl

private theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ ordFull t A {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ ordFull t B {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 831 ↔ endFull t A B {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 831 (by decide)]
  rfl

private theorem aux838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 838 ↔ ordFull t A {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 838 (by decide)]
  rfl

private theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ ordFull t A {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

private theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ ordFull t A {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

private theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ ordFull t B {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

private theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ ordFull t A {0,3,5} {2,4,6} 1 2 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

private theorem aux852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 852 ↔ endFull t A B {0,3,5} {2,4,6} 1 4 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 852 (by decide)]
  rfl

private theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ ordFull t A {0,3,5} {2,4,6} 1 6 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

private theorem aux869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 869 ↔ ordFull t A {2,4,6} {0,3,5} 1 0 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 869 (by decide)]
  rfl

private theorem aux870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 870 ↔ ordFull t B {2,4,6} {0,3,5} 1 0 := by
  unfold v Attach39664.val Selector.valuation
  rw [Membership.selector 870 (by decide)]
  rfl

private theorem c29959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c29960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 743 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux743.mpr h3)

private theorem c29962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat false 60 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c29966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c29975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 746 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux746.mpr h3)

private theorem c29976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c29978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c29982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c29990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 125 → ¬ v t A B 131 → ¬ v t A B 126 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c29991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 125 → ¬ v t A B 131 → ¬ v t A B 124 → ¬ v t A B 749 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux749.mpr h3)

private theorem c29993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 60 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c29997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 125 → ¬ v t A B 126 → ¬ v t A B 128 → ¬ v t A B 752 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux752.mpr h3)

private theorem c30007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 131 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 755 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux755.mpr h3)

private theorem c30033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 756 → ¬ v t A B 124 → ¬ v t A B 125 → ¬ v t A B 126 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [124, 125, 126] (by decide +kernel) (aux756.mp p).2

private theorem c30035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 757 → ¬ v t A B 124 → ¬ v t A B 128 → ¬ v t A B 132 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [124, 128, 132] (by decide +kernel) (aux757.mp p).2

private theorem c30036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 756 → ¬ v t A B 757 → ¬ v t A B 124 → False := by
  intro p n0 n1 nb
  rcases (aux755.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux756.mpr hp)
  · exact n1 (aux757.mpr hq)

private theorem c30052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 127 → ¬ v t A B 129 → ¬ v t A B 130 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 127 → ¬ v t A B 129 → ¬ v t A B 124 → ¬ v t A B 761 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux761.mpr h3)

private theorem c30063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux762.mp p).1)

private theorem c30065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux763.mp p).1)

private theorem c30067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 762 → ¬ v t A B 763 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux761.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux762.mpr hp)
  · exact n1 (aux763.mpr hq)

private theorem c30083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 11 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat false 95 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((litPat false 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 134 → ¬ v t A B 219 → False := by
  intro p deny
  exact deny ((litPat true 95 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((litPat true 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 12 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((litPat false 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 135 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((litPat true 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 45 → ¬ v t A B 80 → ¬ v t A B 46 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide)
    ((litPat false 44 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 79 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 45 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 45 → ¬ v t A B 80 → ¬ v t A B 44 → ¬ v t A B 767 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,2,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 44 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 79 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 43 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux767.mpr h3)

private theorem c30093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.paint ⟨1,2,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat false 60 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨1,2,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨1,2,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 168 → ¬ v t A B 203 → ¬ v t A B 169 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 44 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 79 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 45 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 168 → ¬ v t A B 203 → ¬ v t A B 167 → ¬ v t A B 773 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 44 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 79 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 43 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux773.mpr h3)

private theorem c30125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 60 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨1,2,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨1,2,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 168 → ¬ v t A B 169 → ¬ v t A B 195 → ¬ v t A B 776 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,1,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 44 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 45 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 71 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux776.mpr h3)

private theorem c30148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 202 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.armFace ⟨4,6,1,2⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux777.mp p).1)

private theorem c30150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 196 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.armFace ⟨4,6,1,2⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux778.mp p).1)

private theorem c30152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 777 → ¬ v t A B 778 → ¬ v t A B 72 → False := by
  intro p n0 n1 nb
  rcases (aux776.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 71 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux777.mpr hp)
  · exact n1 (aux778.mpr hq)

private theorem c30153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 47 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,5,0,3⟩) h (by decide) (by decide) ((litPat false 46 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 170 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,5,0,3⟩) h.flip (by decide) (by decide) ((litPat true 46 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 48 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((litPat false 47 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 171 → ¬ v t A B 187 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((litPat true 47 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 71 → ¬ v t A B 73 → ¬ v t A B 78 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,2,4⟩) h (by decide) (by decide)
    ((litPat false 70 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 72 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 77 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 71 → ¬ v t A B 73 → ¬ v t A B 44 → ¬ v t A B 779 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,4,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 70 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 72 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,4,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 43 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,4,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux779.mpr h3)

private theorem c30165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat false 103 [0, 1, 2, 3, 4, 0, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat false 90 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨1,6,4,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c30177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 71 → ¬ v t A B 78 → ¬ v t A B 72 → ¬ v t A B 782 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,2,1,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 70 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 77 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 71 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux782.mpr h3)

private theorem c30187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat false 79 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.armFace ⟨4,2,1,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux783.mp p).1)

private theorem c30188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 783 → ¬ v t A B 167 → ¬ v t A B 195 → ¬ v t A B 202 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 41 68) (fun q => TradeIndex.armTest ⟨4,2,1,6⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [167, 195, 202] (by decide +kernel) (aux783.mp p).2

private theorem c30189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.armFace ⟨4,2,1,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux784.mp p).1)

private theorem c30190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 784 → ¬ v t A B 168 → ¬ v t A B 195 → ¬ v t A B 203 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 41 80) (fun q => TradeIndex.armTest ⟨4,2,1,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [168, 195, 203] (by decide +kernel) (aux784.mp p).2

private theorem c30191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 783 → ¬ v t A B 784 → ¬ v t A B 195 → False := by
  intro p n0 n1 nb
  rcases (aux782.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 71 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux784.mpr hp)
  · exact n0 (aux783.mpr hq)

private theorem c30192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 194 → ¬ v t A B 196 → ¬ v t A B 201 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide)
    ((litPat true 70 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 72 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 77 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 194 → ¬ v t A B 201 → ¬ v t A B 195 → ¬ v t A B 788 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,2,1,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 70 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 77 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 71 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux788.mpr h3)

private theorem c30218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 789 → ¬ v t A B 203 → False := by
  intro p deny
  exact deny ((litPat true 79 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.armFace ⟨4,2,1,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux789.mp p).1)

private theorem c30220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 790 → ¬ v t A B 202 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.armFace ⟨4,2,1,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux790.mp p).1)

private theorem c30222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 789 → ¬ v t A B 790 → ¬ v t A B 72 → False := by
  intro p n0 n1 nb
  rcases (aux788.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 71 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux790.mpr hp)
  · exact n0 (aux789.mpr hq)

private theorem c30228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 167 → ¬ v t A B 201 → ¬ v t A B 169 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 43 77 45 {0,3,5} {1,2,6} 4 1 2 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c30325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux809.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux809.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux809.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 1 → ¬ v t A B 809 → ¬ v t A B 59 → False := by
  intro p na809 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 58 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na809 (aux809.mpr hand)

private theorem c30334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 1 → ¬ v t A B 809 → ¬ v t A B 32 → False := by
  intro p na809 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 31 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na809 (aux809.mpr hand)

private theorem c30335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 1 → ¬ v t A B 809 → ¬ v t A B 19 → False := by
  intro p na809 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na809 (aux809.mpr hand)

private theorem c30336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := (aux810.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := ((aux810.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux810.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux810.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 124 → ¬ v t A B 810 → ¬ v t A B 155 → False := by
  intro p na810 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 31 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na810 (aux810.mpr hand)

private theorem c30346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 124 → ¬ v t A B 810 → ¬ v t A B 142 → False := by
  intro p na810 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na810 (aux810.mpr hand)

private theorem c30394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := (aux820.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux827.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux828.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 128 → ¬ v t A B 820 → ¬ v t A B 827 → ¬ v t A B 828 → ¬ v t A B 132 → False := by
  intro p na820 na827 na828 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39664 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 39664 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na820 (aux820.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39664 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na827 (aux827.mpr hand)
    · exact na828 (aux828.mpr hand)

private theorem c30441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 64 → False := by
  intro p deny
  have mem := (aux829.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 63 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux829.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux829.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 5 → ¬ v t A B 829 → ¬ v t A B 64 → False := by
  intro p na829 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 63 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na829 (aux829.mpr hand)

private theorem c30450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 5 → ¬ v t A B 829 → ¬ v t A B 37 → False := by
  intro p na829 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 36 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na829 (aux829.mpr hand)

private theorem c30451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 5 → ¬ v t A B 829 → ¬ v t A B 24 → False := by
  intro p na829 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na829 (aux829.mpr hand)

private theorem c30452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 187 → False := by
  intro p deny
  have mem := (aux830.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 63 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := ((aux830.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux830.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 128 → ¬ v t A B 830 → ¬ v t A B 187 → False := by
  intro p na830 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 63 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na830 (aux830.mpr hand)

private theorem c30461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 128 → ¬ v t A B 830 → ¬ v t A B 160 → False := by
  intro p na830 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 36 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na830 (aux830.mpr hand)

private theorem c30462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 128 → ¬ v t A B 830 → ¬ v t A B 147 → False := by
  intro p na830 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39664 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39664 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na830 (aux830.mpr hand)

private theorem c30463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 831 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := (aux831.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := ((aux838.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 53 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := ((aux839.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 53 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 44 → ¬ v t A B 831 → ¬ v t A B 838 → ¬ v t A B 839 → ¬ v t A B 79 → False := by
  intro p na831 na838 na839 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 43 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth false 78 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39664 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39664 4 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na831 (aux831.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39664 4 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na838 (aux838.mpr hand)
    · exact na839 (aux839.mpr hand)

private theorem c30557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := (aux849.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 49 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := ((aux849.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux849.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := ((aux849.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 45 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 44 → ¬ v t A B 849 → ¬ v t A B 58 → False := by
  intro p na849 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 43 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth false 57 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {1,2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na849 (aux849.mpr hand)

private theorem c30566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 44 → ¬ v t A B 849 → ¬ v t A B 54 → False := by
  intro p na849 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 43 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth false 53 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na849 (aux849.mpr hand)

private theorem c30567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 44 → ¬ v t A B 849 → ¬ v t A B 50 → False := by
  intro p na849 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 43 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth false 49 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na849 (aux849.mpr hand)

private theorem c30568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := (aux850.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 49 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 202 → False := by
  intro p deny
  have mem := ((aux850.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := ((aux850.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 167 → ¬ v t A B 850 → ¬ v t A B 181 → False := by
  intro p na850 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 43 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth true 57 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {1,2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na850 (aux850.mpr hand)

private theorem c30577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 167 → ¬ v t A B 850 → ¬ v t A B 177 → False := by
  intro p na850 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 43 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth true 53 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na850 (aux850.mpr hand)

private theorem c30578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 167 → ¬ v t A B 850 → ¬ v t A B 173 → False := by
  intro p na850 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 43 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth true 49 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 4 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na850 (aux850.mpr hand)

private theorem c30582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 851 → ¬ v t A B 92 → False := by
  intro p deny
  have mem := ((aux851.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 91 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {0,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 852 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := (aux852.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 92 → False := by
  intro p deny
  have mem := ((aux859.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 91 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {0,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 72 → ¬ v t A B 851 → ¬ v t A B 852 → ¬ v t A B 859 → ¬ v t A B 79 → False := by
  intro p na851 na852 na859 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 71 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth false 78 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39664 1 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39664 1 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na852 (aux852.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39664 1 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na851 (aux851.mpr hand)
    · exact na859 (aux859.mpr hand)

private theorem c30673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 96 → False := by
  intro p deny
  have mem := (aux869.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 95 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 869 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux869.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {2,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 72 → ¬ v t A B 869 → ¬ v t A B 96 → False := by
  intro p na869 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 71 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth false 95 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na869 (aux869.mpr hand)

private theorem c30682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 72 → ¬ v t A B 869 → ¬ v t A B 92 → False := by
  intro p na869 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 71 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth false 91 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na869 (aux869.mpr hand)

private theorem c30683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 72 → ¬ v t A B 869 → ¬ v t A B 75 → False := by
  intro p na869 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 71 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth false 74 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na869 (aux869.mpr hand)

private theorem c30684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 219 → False := by
  intro p deny
  have mem := (aux870.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 95 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 203 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 79 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 202 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 870 → ¬ v t A B 196 → False := by
  intro p deny
  have mem := ((aux870.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 72 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {2,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 195 → ¬ v t A B 870 → ¬ v t A B 219 → False := by
  intro p na870 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 71 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth true 95 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na870 (aux870.mpr hand)

private theorem c30693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 195 → ¬ v t A B 870 → ¬ v t A B 215 → False := by
  intro p na870 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 71 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth true 91 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na870 (aux870.mpr hand)

private theorem c30694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39664) : v t A B 195 → ¬ v t A B 870 → ¬ v t A B 198 → False := by
  intro p na870 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 71 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth true 74 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39664 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39664 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na870 (aux870.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39664 i j = true) : False := by
  have agree : Realizes G t 39664 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39664 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39664.unsat (v t A B) (show R39664.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 18 (by decide)⟩, ⟨no 19 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 27 (by decide), no 31 (by decide)⟩, ⟨no 32 (by decide), no 36 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 40 (by decide), no 41 (by decide)⟩, ⟨no 43 (by decide), no 44 (by decide)⟩⟩, ⟨⟨no 45 (by decide), no 49 (by decide)⟩, ⟨no 53 (by decide), no 57 (by decide)⟩⟩⟩, ⟨⟨⟨no 58 (by decide), no 59 (by decide)⟩, ⟨no 60 (by decide), no 63 (by decide)⟩⟩, ⟨⟨no 70 (by decide), no 71 (by decide)⟩, ⟨no 72 (by decide), no 74 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 77 (by decide), no 78 (by decide)⟩, ⟨no 79 (by decide), no 90 (by decide)⟩⟩, ⟨⟨no 91 (by decide), no 95 (by decide)⟩, ⟨no 103 (by decide), row579 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row580 h.agree (rest t A B), row583 h.agree (rest t A B)⟩, ⟨row681 h.agree (rest t A B), row682 h.agree (rest t A B)⟩⟩, ⟨⟨row791 h.agree (rest t A B), row795 h.agree (rest t A B)⟩, ⟨row799 h.agree (rest t A B), row800 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row801 h.agree (rest t A B), row804 h.agree (rest t A B)⟩, ⟨row811 h.agree (rest t A B), row930 h.agree (rest t A B)⟩⟩, ⟨⟨row932 h.agree (rest t A B), row935 h.agree (rest t A B)⟩, ⟨row937 h.agree (rest t A B), row947 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row955 h.agree (rest t A B), row956 h.agree (rest t A B)⟩, ⟨row957 h.agree (rest t A B), row967 h.agree (rest t A B)⟩⟩, ⟨⟨row968 h.agree (rest t A B), row1083 h.agree (rest t A B)⟩, ⟨row1084 h.agree (rest t A B), row1085 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1086 h.agree (rest t A B), row1091 h.agree (rest t A B)⟩, ⟨row1092 h.agree (rest t A B), row1093 h.agree (rest t A B)⟩⟩, ⟨⟨row1099 h.agree (rest t A B), row1245 h.agree (rest t A B)⟩, ⟨row1246 h.agree (rest t A B), row1247 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1248 h.agree (rest t A B), row1255 h.agree (rest t A B)⟩, ⟨row1256 h.agree (rest t A B), row1367 h.agree (rest t A B)⟩⟩, ⟨⟨row1368 h.agree (rest t A B), row1369 h.agree (rest t A B)⟩, ⟨row1371 h.agree (rest t A B), row1493 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1494 h.agree (rest t A B), row1497 h.agree (rest t A B)⟩, ⟨row1498 h.agree (rest t A B), row1501 h.agree (rest t A B)⟩⟩, ⟨⟨row1502 h.agree (rest t A B), row1511 h.agree (rest t A B)⟩, ⟨row1583 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1584 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1585 h.agree (rest t A B), row1586 h.agree (rest t A B)⟩, ⟨row1587 h.agree (rest t A B), row1588 h.agree (rest t A B)⟩⟩, ⟨⟨row1590 h.agree (rest t A B), row1618 h.agree (rest t A B)⟩, ⟨row1689 h.agree (rest t A B), row1690 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1695 h.agree (rest t A B), row1696 h.agree (rest t A B)⟩, ⟨row1698 h.agree (rest t A B), row1712 h.agree (rest t A B)⟩⟩, ⟨⟨row1799 h.agree (rest t A B), row1800 h.agree (rest t A B)⟩, ⟨row1801 h.agree (rest t A B), row1802 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1895 h.agree (rest t A B), row1896 h.agree (rest t A B)⟩, ⟨row1897 h.agree (rest t A B), row1898 h.agree (rest t A B)⟩⟩, ⟨⟨row1899 h.agree (rest t A B), row1900 h.agree (rest t A B)⟩, ⟨row1903 h.agree (rest t A B), row1904 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1905 h.agree (rest t A B), row1906 h.agree (rest t A B)⟩, ⟨row1911 h.agree (rest t A B), row1913 h.agree (rest t A B)⟩⟩, ⟨⟨row1914 h.agree (rest t A B), row2001 h.agree (rest t A B)⟩, ⟨row2002 h.agree (rest t A B), row2009 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2010 h.agree (rest t A B), row2016 h.agree (rest t A B)⟩, ⟨row2034 h.agree (rest t A B), row2163 h.agree (rest t A B)⟩⟩, ⟨⟨row2164 h.agree (rest t A B), row2166 h.agree (rest t A B)⟩, ⟨row2168 h.agree (rest t A B), row2173 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2174 h.agree (rest t A B), row2176 h.agree (rest t A B)⟩, ⟨row2275 h.agree (rest t A B), row2278 h.agree (rest t A B)⟩⟩, ⟨⟨row2280 h.agree (rest t A B), row2284 h.agree (rest t A B)⟩, ⟨row2285 h.agree (rest t A B), row2295 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2296 h.agree (rest t A B), row2305 h.agree (rest t A B)⟩, ⟨row2306 h.agree (rest t A B), row2429 h.agree (rest t A B)⟩⟩, ⟨⟨row2430 h.agree (rest t A B), row2431 h.agree (rest t A B)⟩, ⟨row2435 h.agree (rest t A B), row2440 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2447 h.agree (rest t A B), row2451 h.agree (rest t A B)⟩, ⟨row2452 h.agree (rest t A B), row2453 h.agree (rest t A B)⟩⟩, ⟨⟨row2454 h.agree (rest t A B), row2463 h.agree (rest t A B)⟩, ⟨row2464 h.agree (rest t A B), row2563 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row2564 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2565 h.agree (rest t A B)⟩, ⟨row2566 h.agree (rest t A B), row2569 h.agree (rest t A B)⟩⟩, ⟨⟨row2571 h.agree (rest t A B), row2572 h.agree (rest t A B)⟩, ⟨row2655 h.agree (rest t A B), row2656 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2657 h.agree (rest t A B), row2658 h.agree (rest t A B)⟩, ⟨row2659 h.agree (rest t A B), row2660 h.agree (rest t A B)⟩⟩, ⟨⟨row2663 h.agree (rest t A B), row2664 h.agree (rest t A B)⟩, ⟨row2665 h.agree (rest t A B), row2671 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2672 h.agree (rest t A B), row2673 h.agree (rest t A B)⟩, ⟨row2682 h.agree (rest t A B), row2763 h.agree (rest t A B)⟩⟩, ⟨⟨row2764 h.agree (rest t A B), row2765 h.agree (rest t A B)⟩, ⟨row2781 h.agree (rest t A B), row2797 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2807 h.agree (rest t A B), row2885 h.agree (rest t A B)⟩, ⟨row2886 h.agree (rest t A B), row2889 h.agree (rest t A B)⟩⟩, ⟨⟨row2890 h.agree (rest t A B), row2891 h.agree (rest t A B)⟩, ⟨row2892 h.agree (rest t A B), row2901 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2991 h.agree (rest t A B), row2992 h.agree (rest t A B)⟩, ⟨row2993 h.agree (rest t A B), row2997 h.agree (rest t A B)⟩⟩, ⟨⟨row3001 h.agree (rest t A B), row3002 h.agree (rest t A B)⟩, ⟨row3009 h.agree (rest t A B), row3025 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3026 h.agree (rest t A B), row3111 h.agree (rest t A B)⟩, ⟨row3112 h.agree (rest t A B), row3113 h.agree (rest t A B)⟩⟩, ⟨⟨row3114 h.agree (rest t A B), row3116 h.agree (rest t A B)⟩, ⟨row3117 h.agree (rest t A B), row3119 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3123 h.agree (rest t A B), row3133 h.agree (rest t A B)⟩, ⟨row3137 h.agree (rest t A B), row3139 h.agree (rest t A B)⟩⟩, ⟨⟨row3140 h.agree (rest t A B), row3150 h.agree (rest t A B)⟩, ⟨row3293 h.agree (rest t A B), row3294 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3295 h.agree (rest t A B), row3296 h.agree (rest t A B)⟩, ⟨row3297 h.agree (rest t A B), row3301 h.agree (rest t A B)⟩⟩, ⟨⟨row3311 h.agree (rest t A B), row3325 h.agree (rest t A B)⟩, ⟨row3329 h.agree (rest t A B), row3365 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3375 h.agree (rest t A B), row3435 h.agree (rest t A B)⟩, ⟨row3436 h.agree (rest t A B), row3437 h.agree (rest t A B)⟩⟩, ⟨⟨row3438 h.agree (rest t A B), row3439 h.agree (rest t A B)⟩, ⟨row3443 h.agree (rest t A B), row3444 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3455 h.agree (rest t A B), row3557 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3558 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3562 h.agree (rest t A B)⟩⟩, ⟨⟨row3568 h.agree (rest t A B), row3656 h.agree (rest t A B)⟩, ⟨row3756 h.agree (rest t A B), row3858 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4002 h.agree (rest t A B), row4168 h.agree (rest t A B)⟩, ⟨row4284 h.agree (rest t A B), row4420 h.agree (rest t A B)⟩⟩, ⟨⟨row4512 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4513 h.agree (rest t A B)⟩, ⟨row4514 h.agree (rest t A B), row4518 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4522 h.agree (rest t A B), row4616 h.agree (rest t A B)⟩, ⟨row4621 h.agree (rest t A B), row4622 h.agree (rest t A B)⟩⟩, ⟨⟨row4626 h.agree (rest t A B), row4633 h.agree (rest t A B)⟩, ⟨row4663 h.agree (rest t A B), row4779 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4780 h.agree (rest t A B), row4783 h.agree (rest t A B)⟩, ⟨row4784 h.agree (rest t A B), row4891 h.agree (rest t A B)⟩⟩, ⟨⟨row4892 h.agree (rest t A B), row4897 h.agree (rest t A B)⟩, ⟨row4898 h.agree (rest t A B), row5008 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5010 h.agree (rest t A B), row5012 h.agree (rest t A B)⟩, ⟨row5017 h.agree (rest t A B), row5018 h.agree (rest t A B)⟩⟩, ⟨⟨row5030 h.agree (rest t A B), row5031 h.agree (rest t A B)⟩, ⟨row5032 h.agree (rest t A B), row5147 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5148 h.agree (rest t A B), row5153 h.agree (rest t A B)⟩, ⟨row5154 h.agree (rest t A B), row5273 h.agree (rest t A B)⟩⟩, ⟨⟨row5274 h.agree (rest t A B), row5275 h.agree (rest t A B)⟩, ⟨row5276 h.agree (rest t A B), row5278 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5314 h.agree (rest t A B), row5341 h.agree (rest t A B)⟩, ⟨row5342 h.agree (rest t A B), row5427 h.agree (rest t A B)⟩⟩, ⟨⟨row5428 h.agree (rest t A B), row5437 h.agree (rest t A B)⟩, ⟨row5438 h.agree (rest t A B), row5517 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row5518 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6474 h.agree (rest t A B)⟩, ⟨row6556 h.agree (rest t A B), row6678 h.agree (rest t A B)⟩⟩, ⟨⟨row6778 h.agree (rest t A B), row6902 h.agree (rest t A B)⟩, ⟨row7014 h.agree (rest t A B), row7162 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7350 h.agree (rest t A B), row7446 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7447 h.agree (rest t A B), row7448 h.agree (rest t A B)⟩⟩, ⟨⟨row7451 h.agree (rest t A B), row7452 h.agree (rest t A B)⟩, ⟨row7538 h.agree (rest t A B), row7545 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7546 h.agree (rest t A B), row7547 h.agree (rest t A B)⟩, ⟨row7555 h.agree (rest t A B), row7556 h.agree (rest t A B)⟩⟩, ⟨⟨row7566 h.agree (rest t A B), row7659 h.agree (rest t A B)⟩, ⟨row7668 h.agree (rest t A B), row7674 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7780 h.agree (rest t A B), row7785 h.agree (rest t A B)⟩, ⟨row7786 h.agree (rest t A B), row7797 h.agree (rest t A B)⟩⟩, ⟨⟨row7798 h.agree (rest t A B), row7810 h.agree (rest t A B)⟩, ⟨row7919 h.agree (rest t A B), row7920 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7921 h.agree (rest t A B), row7923 h.agree (rest t A B)⟩, ⟨row7925 h.agree (rest t A B), row7952 h.agree (rest t A B)⟩⟩, ⟨⟨row8033 h.agree (rest t A B), row8034 h.agree (rest t A B)⟩, ⟨row8035 h.agree (rest t A B), row8036 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8133 h.agree (rest t A B), row8134 h.agree (rest t A B)⟩, ⟨row8136 h.agree (rest t A B), row8137 h.agree (rest t A B)⟩⟩, ⟨⟨row8141 h.agree (rest t A B), row8142 h.agree (rest t A B)⟩, ⟨row8143 h.agree (rest t A B), row8147 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8148 h.agree (rest t A B), row8149 h.agree (rest t A B)⟩, ⟨row8170 h.agree (rest t A B), row8317 h.agree (rest t A B)⟩⟩, ⟨⟨row8321 h.agree (rest t A B), row8322 h.agree (rest t A B)⟩, ⟨row8327 h.agree (rest t A B), row8328 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8439 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8440 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8447 h.agree (rest t A B), row8448 h.agree (rest t A B)⟩⟩, ⟨⟨row8530 h.agree (rest t A B), row8545 h.agree (rest t A B)⟩, ⟨row8546 h.agree (rest t A B), row8649 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8650 h.agree (rest t A B), row8726 h.agree (rest t A B)⟩, ⟨row8751 h.agree (rest t A B), row8752 h.agree (rest t A B)⟩⟩, ⟨⟨row8881 h.agree (rest t A B), row8882 h.agree (rest t A B)⟩, ⟨row8884 h.agree (rest t A B), row8993 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8994 h.agree (rest t A B), row9083 h.agree (rest t A B)⟩, ⟨row9084 h.agree (rest t A B), row9092 h.agree (rest t A B)⟩⟩, ⟨⟨row9253 h.agree (rest t A B), row9254 h.agree (rest t A B)⟩, ⟨row9387 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9388 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row9397 h.agree (rest t A B), row9398 h.agree (rest t A B)⟩, ⟨row9485 h.agree (rest t A B), row9486 h.agree (rest t A B)⟩⟩, ⟨⟨row9487 h.agree (rest t A B), row9495 h.agree (rest t A B)⟩, ⟨row9611 h.agree (rest t A B), row9612 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9703 h.agree (rest t A B), row9712 h.agree (rest t A B)⟩, ⟨row9720 h.agree (rest t A B), row9833 h.agree (rest t A B)⟩⟩, ⟨⟨row9834 h.agree (rest t A B), row9838 h.agree (rest t A B)⟩, ⟨row9845 h.agree (rest t A B), row9870 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9980 h.agree (rest t A B), row9983 h.agree (rest t A B)⟩, ⟨row9986 h.agree (rest t A B), row10015 h.agree (rest t A B)⟩⟩, ⟨⟨row10086 h.agree (rest t A B), row10088 h.agree (rest t A B)⟩, ⟨row10089 h.agree (rest t A B), row10095 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row10100 h.agree (rest t A B), row10125 h.agree (rest t A B)⟩, ⟨row10126 h.agree (rest t A B), row10260 h.agree (rest t A B)⟩⟩, ⟨⟨row10261 h.agree (rest t A B), row10262 h.agree (rest t A B)⟩, ⟨row10266 h.agree (rest t A B), row10273 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10409 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10410 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10411 h.agree (rest t A B), row10413 h.agree (rest t A B)⟩⟩, ⟨⟨row10414 h.agree (rest t A B), row10415 h.agree (rest t A B)⟩, ⟨row10419 h.agree (rest t A B), row10429 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10440 h.agree (rest t A B), row10515 h.agree (rest t A B)⟩, ⟨row10516 h.agree (rest t A B), row10526 h.agree (rest t A B)⟩⟩, ⟨⟨row10625 h.agree (rest t A B), row10628 h.agree (rest t A B)⟩, ⟨row10631 h.agree (rest t A B), row10633 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10637 h.agree (rest t A B), row10645 h.agree (rest t A B)⟩, ⟨row10649 h.agree (rest t A B), row10651 h.agree (rest t A B)⟩⟩, ⟨⟨row10658 h.agree (rest t A B), row10789 h.agree (rest t A B)⟩, ⟨row10790 h.agree (rest t A B), row10792 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10899 h.agree (rest t A B), row10905 h.agree (rest t A B)⟩, ⟨row10906 h.agree (rest t A B), row10995 h.agree (rest t A B)⟩⟩, ⟨⟨row10996 h.agree (rest t A B), row10997 h.agree (rest t A B)⟩, ⟨row10998 h.agree (rest t A B), row11001 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11008 h.agree (rest t A B), row11013 h.agree (rest t A B)⟩, ⟨row11014 h.agree (rest t A B), row11030 h.agree (rest t A B)⟩⟩, ⟨⟨row11101 h.agree (rest t A B), row11102 h.agree (rest t A B)⟩, ⟨row11105 h.agree (rest t A B), row11111 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11139 h.agree (rest t A B), row11140 h.agree (rest t A B)⟩, ⟨row11255 h.agree (rest t A B), row11256 h.agree (rest t A B)⟩⟩, ⟨⟨row11257 h.agree (rest t A B), row11258 h.agree (rest t A B)⟩, ⟨row11259 h.agree (rest t A B), row11260 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11263 h.agree (rest t A B), row11264 h.agree (rest t A B)⟩, ⟨row11265 h.agree (rest t A B), row11271 h.agree (rest t A B)⟩⟩, ⟨⟨row11277 h.agree (rest t A B), row11291 h.agree (rest t A B)⟩, ⟨row11292 h.agree (rest t A B), row11389 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row11390 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11395 h.agree (rest t A B)⟩, ⟨row11396 h.agree (rest t A B), row11403 h.agree (rest t A B)⟩⟩, ⟨⟨row11404 h.agree (rest t A B), row11408 h.agree (rest t A B)⟩, ⟨row11489 h.agree (rest t A B), row11490 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11503 h.agree (rest t A B), row11504 h.agree (rest t A B)⟩, ⟨row11640 h.agree (rest t A B), row11641 h.agree (rest t A B)⟩⟩, ⟨⟨row11642 h.agree (rest t A B), row11647 h.agree (rest t A B)⟩, ⟨row11648 h.agree (rest t A B), row11741 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11742 h.agree (rest t A B), row11749 h.agree (rest t A B)⟩, ⟨row11750 h.agree (rest t A B), row11847 h.agree (rest t A B)⟩⟩, ⟨⟨row11848 h.agree (rest t A B), row11850 h.agree (rest t A B)⟩, ⟨row11854 h.agree (rest t A B), row11964 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11968 h.agree (rest t A B), row11975 h.agree (rest t A B)⟩, ⟨row12002 h.agree (rest t A B), row12008 h.agree (rest t A B)⟩⟩, ⟨⟨row12135 h.agree (rest t A B), row12146 h.agree (rest t A B)⟩, ⟨row12151 h.agree (rest t A B), row12152 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12265 h.agree (rest t A B), row12266 h.agree (rest t A B)⟩, ⟨row12280 h.agree (rest t A B), row12305 h.agree (rest t A B)⟩⟩, ⟨⟨row12306 h.agree (rest t A B), row12318 h.agree (rest t A B)⟩, ⟨row12411 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12412 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row12418 h.agree (rest t A B), row12518 h.agree (rest t A B)⟩, ⟨row12598 h.agree (rest t A B), row12716 h.agree (rest t A B)⟩⟩, ⟨⟨row12812 h.agree (rest t A B), row12958 h.agree (rest t A B)⟩, ⟨row13090 h.agree (rest t A B), row13202 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13322 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13328 h.agree (rest t A B)⟩, ⟨row13329 h.agree (rest t A B), row13330 h.agree (rest t A B)⟩⟩, ⟨⟨row13431 h.agree (rest t A B), row13432 h.agree (rest t A B)⟩, ⟨row13436 h.agree (rest t A B), row13545 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13546 h.agree (rest t A B), row13550 h.agree (rest t A B)⟩, ⟨row13552 h.agree (rest t A B), row13577 h.agree (rest t A B)⟩⟩, ⟨⟨row13665 h.agree (rest t A B), row13666 h.agree (rest t A B)⟩, ⟨row13668 h.agree (rest t A B), row13770 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row13780 h.agree (rest t A B), row13786 h.agree (rest t A B)⟩, ⟨row13795 h.agree (rest t A B), row13796 h.agree (rest t A B)⟩⟩, ⟨⟨row13897 h.agree (rest t A B), row13898 h.agree (rest t A B)⟩, ⟨row14052 h.agree (rest t A B), row14054 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14087 h.agree (rest t A B), row14088 h.agree (rest t A B)⟩, ⟨row14206 h.agree (rest t A B), row14208 h.agree (rest t A B)⟩⟩, ⟨⟨row14211 h.agree (rest t A B), row14212 h.agree (rest t A B)⟩, ⟨row14331 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14332 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row15237 h.agree (rest t A B), row15325 h.agree (rest t A B)⟩, ⟨row15481 h.agree (rest t A B), row15601 h.agree (rest t A B)⟩⟩, ⟨⟨row15729 h.agree (rest t A B), row15821 h.agree (rest t A B)⟩, ⟨row15947 h.agree (rest t A B), row16093 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16201 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16203 h.agree (rest t A B)⟩, ⟨row16204 h.agree (rest t A B), row16205 h.agree (rest t A B)⟩⟩, ⟨⟨row16206 h.agree (rest t A B), row16207 h.agree (rest t A B)⟩, ⟨row16208 h.agree (rest t A B), row16215 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16283 h.agree (rest t A B), row16284 h.agree (rest t A B)⟩, ⟨row16285 h.agree (rest t A B), row16287 h.agree (rest t A B)⟩⟩, ⟨⟨row16291 h.agree (rest t A B), row16292 h.agree (rest t A B)⟩, ⟨row16299 h.agree (rest t A B), row16300 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16379 h.agree (rest t A B), row16380 h.agree (rest t A B)⟩, ⟨row16385 h.agree (rest t A B), row16386 h.agree (rest t A B)⟩⟩, ⟨⟨row16391 h.agree (rest t A B), row16392 h.agree (rest t A B)⟩, ⟨row16415 h.agree (rest t A B), row16507 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16508 h.agree (rest t A B), row16511 h.agree (rest t A B)⟩, ⟨row16512 h.agree (rest t A B), row16513 h.agree (rest t A B)⟩⟩, ⟨⟨row16514 h.agree (rest t A B), row16529 h.agree (rest t A B)⟩, ⟨row16627 h.agree (rest t A B), row16628 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16629 h.agree (rest t A B), row16630 h.agree (rest t A B)⟩, ⟨row16632 h.agree (rest t A B), row16633 h.agree (rest t A B)⟩⟩, ⟨⟨row16657 h.agree (rest t A B), row16658 h.agree (rest t A B)⟩, ⟨row16737 h.agree (rest t A B), row16738 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16739 h.agree (rest t A B), row16740 h.agree (rest t A B)⟩, ⟨row16741 h.agree (rest t A B), row16747 h.agree (rest t A B)⟩⟩, ⟨⟨row16748 h.agree (rest t A B), row16755 h.agree (rest t A B)⟩, ⟨row16756 h.agree (rest t A B), row16859 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16860 h.agree (rest t A B), row16861 h.agree (rest t A B)⟩, ⟨row16862 h.agree (rest t A B), row16875 h.agree (rest t A B)⟩⟩, ⟨⟨row16878 h.agree (rest t A B), row16905 h.agree (rest t A B)⟩, ⟨row16906 h.agree (rest t A B), row16916 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17013 h.agree (rest t A B), row17014 h.agree (rest t A B)⟩, ⟨row17016 h.agree (rest t A B), row17017 h.agree (rest t A B)⟩⟩, ⟨⟨row17019 h.agree (rest t A B), row17024 h.agree (rest t A B)⟩, ⟨row17037 h.agree (rest t A B), row17039 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17052 h.agree (rest t A B), row17141 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17142 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17146 h.agree (rest t A B)⟩⟩, ⟨⟨row17147 h.agree (rest t A B), row17224 h.agree (rest t A B)⟩, ⟨row17225 h.agree (rest t A B), row17315 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17316 h.agree (rest t A B), row17411 h.agree (rest t A B)⟩, ⟨row17414 h.agree (rest t A B), row17541 h.agree (rest t A B)⟩⟩, ⟨⟨row17542 h.agree (rest t A B), row17654 h.agree (rest t A B)⟩, ⟨row17667 h.agree (rest t A B), row17753 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17754 h.agree (rest t A B), row17888 h.agree (rest t A B)⟩, ⟨row17891 h.agree (rest t A B), row18021 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row18022 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18023 h.agree (rest t A B)⟩, ⟨row18024 h.agree (rest t A B), row18029 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18045 h.agree (rest t A B), row18055 h.agree (rest t A B)⟩, ⟨row18133 h.agree (rest t A B), row18136 h.agree (rest t A B)⟩⟩, ⟨⟨row18145 h.agree (rest t A B), row18229 h.agree (rest t A B)⟩, ⟨row18230 h.agree (rest t A B), row18233 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18243 h.agree (rest t A B), row18349 h.agree (rest t A B)⟩, ⟨row18355 h.agree (rest t A B), row18356 h.agree (rest t A B)⟩⟩, ⟨⟨row18501 h.agree (rest t A B), row18502 h.agree (rest t A B)⟩, ⟨row18625 h.agree (rest t A B), row18627 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row18628 h.agree (rest t A B), row18725 h.agree (rest t A B)⟩, ⟨row18726 h.agree (rest t A B), row18757 h.agree (rest t A B)⟩⟩, ⟨⟨row18855 h.agree (rest t A B), row18860 h.agree (rest t A B)⟩, ⟨row18865 h.agree (rest t A B), row18875 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18975 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18976 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18977 h.agree (rest t A B), row18980 h.agree (rest t A B)⟩⟩, ⟨⟨row18981 h.agree (rest t A B), row18982 h.agree (rest t A B)⟩, ⟨row19061 h.agree (rest t A B), row19062 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19064 h.agree (rest t A B), row19153 h.agree (rest t A B)⟩, ⟨row19162 h.agree (rest t A B), row19164 h.agree (rest t A B)⟩⟩, ⟨⟨row19281 h.agree (rest t A B), row19286 h.agree (rest t A B)⟩, ⟨row19288 h.agree (rest t A B), row19305 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19306 h.agree (rest t A B), row19402 h.agree (rest t A B)⟩, ⟨row19417 h.agree (rest t A B), row19511 h.agree (rest t A B)⟩⟩, ⟨⟨row19512 h.agree (rest t A B), row19515 h.agree (rest t A B)⟩, ⟨row19516 h.agree (rest t A B), row19640 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19645 h.agree (rest t A B), row19787 h.agree (rest t A B)⟩, ⟨row19788 h.agree (rest t A B), row19801 h.agree (rest t A B)⟩⟩, ⟨⟨row19802 h.agree (rest t A B), row19826 h.agree (rest t A B)⟩, ⟨row19915 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19916 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row19919 h.agree (rest t A B), row20035 h.agree (rest t A B)⟩, ⟨row20157 h.agree (rest t A B), row20271 h.agree (rest t A B)⟩⟩, ⟨⟨row20383 h.agree (rest t A B), row20503 h.agree (rest t A B)⟩, ⟨row20669 h.agree (rest t A B), row20771 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20887 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20891 h.agree (rest t A B)⟩, ⟨row20975 h.agree (rest t A B), row21063 h.agree (rest t A B)⟩⟩, ⟨⟨row21175 h.agree (rest t A B), row21281 h.agree (rest t A B)⟩, ⟨row21395 h.agree (rest t A B), row21535 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21537 h.agree (rest t A B), row21539 h.agree (rest t A B)⟩, ⟨row21543 h.agree (rest t A B), row21545 h.agree (rest t A B)⟩⟩, ⟨⟨row21547 h.agree (rest t A B), row21573 h.agree (rest t A B)⟩, ⟨row21693 h.agree (rest t A B), row21783 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row22579 h.agree (rest t A B), row22663 h.agree (rest t A B)⟩, ⟨row22763 h.agree (rest t A B), row22785 h.agree (rest t A B)⟩⟩, ⟨⟨row22897 h.agree (rest t A B), row23033 h.agree (rest t A B)⟩, ⟨row23123 h.agree (rest t A B), row23233 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23381 h.agree (rest t A B), row23467 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24379 h.agree (rest t A B), row24381 h.agree (rest t A B)⟩⟩, ⟨⟨row24382 h.agree (rest t A B), row24389 h.agree (rest t A B)⟩, ⟨row24390 h.agree (rest t A B), row24473 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24474 h.agree (rest t A B), row24475 h.agree (rest t A B)⟩, ⟨row24476 h.agree (rest t A B), row24583 h.agree (rest t A B)⟩⟩, ⟨⟨row24584 h.agree (rest t A B), row24591 h.agree (rest t A B)⟩, ⟨row24723 h.agree (rest t A B), row24724 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24741 h.agree (rest t A B), row24877 h.agree (rest t A B)⟩, ⟨row24882 h.agree (rest t A B), row24888 h.agree (rest t A B)⟩⟩, ⟨⟨row24899 h.agree (rest t A B), row24975 h.agree (rest t A B)⟩, ⟨row24976 h.agree (rest t A B), row24978 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24979 h.agree (rest t A B), row25098 h.agree (rest t A B)⟩, ⟨row25099 h.agree (rest t A B), row25105 h.agree (rest t A B)⟩⟩, ⟨⟨row25118 h.agree (rest t A B), row25213 h.agree (rest t A B)⟩, ⟨row25214 h.agree (rest t A B), row25216 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25235 h.agree (rest t A B), row25351 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row25352 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25358 h.agree (rest t A B)⟩⟩, ⟨⟨row25450 h.agree (rest t A B), row25522 h.agree (rest t A B)⟩, ⟨row25626 h.agree (rest t A B), row25770 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25870 h.agree (rest t A B), row26016 h.agree (rest t A B)⟩, ⟨row26110 h.agree (rest t A B), row26246 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row27133 h.agree (rest t A B), row27134 h.agree (rest t A B)⟩, ⟨row27140 h.agree (rest t A B), row27230 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27231 h.agree (rest t A B), row27232 h.agree (rest t A B)⟩, ⟨row27333 h.agree (rest t A B), row27334 h.agree (rest t A B)⟩⟩, ⟨⟨row27453 h.agree (rest t A B), row27454 h.agree (rest t A B)⟩, ⟨row27613 h.agree (rest t A B), row27614 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row27729 h.agree (rest t A B), row27732 h.agree (rest t A B)⟩, ⟨row27734 h.agree (rest t A B), row27837 h.agree (rest t A B)⟩⟩, ⟨⟨row27838 h.agree (rest t A B), row27872 h.agree (rest t A B)⟩, ⟨row27958 h.agree (rest t A B), row27993 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27998 h.agree (rest t A B), row28097 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row28098 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row29019 h.agree (rest t A B)⟩⟩, ⟨⟨row29151 h.agree (rest t A B), row29237 h.agree (rest t A B)⟩, ⟨row29331 h.agree (rest t A B), row29491 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29613 h.agree (rest t A B), row29743 h.agree (rest t A B)⟩, ⟨row29873 h.agree (rest t A B), row29957 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨c29959 h, c29960 h⟩, ⟨c29962, c29966⟩⟩⟩, ⟨⟨⟨c29975 h, c29976⟩, ⟨c29978, c29982⟩⟩, ⟨⟨c29990 h, c29991 h⟩, ⟨c29993, c29997⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30006 h, c30007⟩, ⟨c30010, c30012⟩⟩, ⟨⟨c30014, c30021 h⟩, ⟨c30022 h, c30033 h⟩⟩⟩, ⟨⟨⟨c30035 h, c30036⟩, ⟨c30052 h, c30053 h⟩⟩, ⟨⟨c30063, c30065⟩, ⟨c30067, c30083 h⟩⟩⟩⟩, ⟨⟨⟨⟨c30085 h, c30087 h⟩, ⟨c30089 h, c30091 h⟩⟩, ⟨⟨c30092 h, c30093⟩, ⟨c30094, c30098⟩⟩⟩, ⟨⟨⟨c30122 h, c30123 h⟩, ⟨c30125, c30129⟩⟩, ⟨⟨c30138 h, c30148⟩, ⟨c30150, c30152⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c30153 h, c30155 h⟩, ⟨c30157 h, c30159 h⟩⟩, ⟨⟨c30161 h, c30162 h⟩, ⟨c30165, c30169⟩⟩⟩, ⟨⟨⟨c30177 h, c30187⟩, ⟨c30188 h, c30189⟩⟩, ⟨⟨c30190 h, c30191⟩, ⟨c30192 h, c30208 h⟩⟩⟩⟩, ⟨⟨⟨⟨c30218, c30220⟩, ⟨c30222, c30228 h⟩⟩, ⟨⟨c30325, c30326⟩, ⟨c30330, c30333 h⟩⟩⟩, ⟨⟨⟨c30334 h, c30335 h⟩, ⟨c30336, c30337⟩⟩, ⟨⟨c30339, c30341⟩, ⟨c30345 h, c30346 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30394, c30425⟩, ⟨c30433, c30438 h⟩⟩, ⟨⟨c30441, c30442⟩, ⟨c30444, c30449 h⟩⟩⟩, ⟨⟨⟨c30450 h, c30451 h⟩, ⟨c30452, c30453⟩⟩, ⟨⟨c30455, c30460 h⟩, ⟨c30461 h, c30462 h⟩⟩⟩⟩, ⟨⟨⟨⟨c30463, c30494⟩, ⟨c30502, c30507 h⟩⟩, ⟨⟨c30557, c30558⟩, ⟨c30560, c30562⟩⟩⟩, ⟨⟨⟨c30565 h, c30566 h⟩, ⟨c30567 h, c30568⟩⟩, ⟨⟨c30569, c30571⟩, ⟨c30576 h, c30577 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30578 h, c30582⟩, ⟨c30587, c30618⟩⟩, ⟨⟨c30624 h, c30673⟩, ⟨c30676, c30678⟩⟩⟩, ⟨⟨⟨c30681 h, c30682 h⟩, ⟨c30683 h, c30684⟩⟩, ⟨⟨c30685, c30687⟩, ⟨c30689, c30692 h⟩⟩⟩⟩, ⟨c30693 h, c30694 h⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39664
