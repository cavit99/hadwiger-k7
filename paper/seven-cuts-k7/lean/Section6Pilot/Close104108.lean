import Section6Pilot.Attach104108
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch10
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104108
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104108 Attach104108 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 773 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩
  | 774 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 1
  | 775 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 3
  | 776 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩
  | 779 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩
  | 780 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1
  | 781 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3
  | 782 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩
  | 791 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩
  | 797 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩
  | 798 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1
  | 799 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5
  | 800 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩
  | 801 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 3
  | 802 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 6
  | 803 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩
  | 804 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1
  | 805 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5
  | 806 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩
  | 807 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,1,5⟩ 3
  | 808 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,1,5⟩ 6
  | 809 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩
  | 815 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,4,6,2⟩
  | 818 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩
  | 821 => endFull t A B {0,2,4} {1,3,5} 6 1
  | 828 => ordFull t A {0,2,4} {1,3,5} 6 3
  | 829 => ordFull t A {0,2,4} {1,3,5} 6 5
  | 830 => endFull t B A {0,2,4} {1,3,5} 6 1
  | 837 => ordFull t B {0,2,4} {1,3,5} 6 3
  | 838 => ordFull t B {0,2,4} {1,3,5} 6 5
  | 839 => endFull t A B {1,3,5} {0,2,4} 6 0
  | 846 => ordFull t A {1,3,5} {0,2,4} 6 2
  | 847 => ordFull t A {1,3,5} {0,2,4} 6 4
  | 848 => endFull t B A {1,3,5} {0,2,4} 6 0
  | 855 => ordFull t B {1,3,5} {0,2,4} 6 2
  | 856 => ordFull t B {1,3,5} {0,2,4} 6 4
  | 866 => ordFull t B {0,2,4} {3,5,6} 1 3
  | 867 => ordFull t B {0,2,4} {3,5,6} 1 5
  | 868 => endFull t B A {0,2,4} {3,5,6} 1 6
  | 875 => ordFull t A {3,5,6} {0,2,4} 1 0
  | 876 => ordFull t B {3,5,6} {0,2,4} 1 0
  | 877 => ordFull t A {1,3,5} {2,4,6} 0 2
  | 878 => ordFull t A {1,3,5} {2,4,6} 0 4
  | 879 => endFull t A B {1,3,5} {2,4,6} 0 6
  | 880 => endC1 t B {1,3,5} {2,4,6} 0 6
  | 881 => endC2 t A B {1,3,5} {2,4,6} 0 6 1
  | 882 => endC2 t A B {1,3,5} {2,4,6} 0 6 3
  | 883 => endC2 t A B {1,3,5} {2,4,6} 0 6 5
  | 884 => False
  | 885 => endC3b t A B {1,3,5} {2,4,6} 0 6
  | 895 => ordFull t A {2,4,6} {1,3,5} 0 1
  | 896 => ordFull t B {2,4,6} {1,3,5} 0 1
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104108.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104108.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104108.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104108.val Selector.valuation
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

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 1 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 3 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 791 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 791 (by decide)]
  rfl

private theorem aux797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 797 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 797 (by decide)]
  rfl

private theorem aux798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 798 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 798 (by decide)]
  rfl

private theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

private theorem aux800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 800 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 800 (by decide)]
  rfl

private theorem aux801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 801 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 3 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 801 (by decide)]
  rfl

private theorem aux802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 802 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 6 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 802 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 804 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 804 (by decide)]
  rfl

private theorem aux805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 805 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 805 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,1,5⟩ 3 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

private theorem aux808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 808 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,1,5⟩ 6 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 808 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,4,6,2⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩ := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

private theorem aux821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 821 ↔ endFull t A B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 821 (by decide)]
  rfl

private theorem aux828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 828 ↔ ordFull t A {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 828 (by decide)]
  rfl

private theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ ordFull t A {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ endFull t B A {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 837 ↔ ordFull t B {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 837 (by decide)]
  rfl

private theorem aux838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 838 ↔ ordFull t B {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 838 (by decide)]
  rfl

private theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ endFull t A B {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

private theorem aux846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 846 ↔ ordFull t A {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 846 (by decide)]
  rfl

private theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ ordFull t A {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

private theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ endFull t B A {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

private theorem aux855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 855 ↔ ordFull t B {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 855 (by decide)]
  rfl

private theorem aux856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 856 ↔ ordFull t B {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 856 (by decide)]
  rfl

private theorem aux866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 866 ↔ ordFull t B {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 866 (by decide)]
  rfl

private theorem aux867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 867 ↔ ordFull t B {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 867 (by decide)]
  rfl

private theorem aux868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 868 ↔ endFull t B A {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 868 (by decide)]
  rfl

private theorem aux875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 875 ↔ ordFull t A {3,5,6} {0,2,4} 1 0 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 875 (by decide)]
  rfl

private theorem aux876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 876 ↔ ordFull t B {3,5,6} {0,2,4} 1 0 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 876 (by decide)]
  rfl

private theorem aux877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 877 ↔ ordFull t A {1,3,5} {2,4,6} 0 2 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 877 (by decide)]
  rfl

private theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ ordFull t A {1,3,5} {2,4,6} 0 4 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

private theorem aux879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 879 ↔ endFull t A B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 879 (by decide)]
  rfl

private theorem aux880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 880 ↔ endC1 t B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 880 (by decide)]
  rfl

private theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ endC2 t A B {1,3,5} {2,4,6} 0 6 1 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

private theorem aux882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 882 ↔ endC2 t A B {1,3,5} {2,4,6} 0 6 3 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 882 (by decide)]
  rfl

private theorem aux883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 883 ↔ endC2 t A B {1,3,5} {2,4,6} 0 6 5 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 883 (by decide)]
  rfl

private theorem aux884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 884 ↔ False := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 884 (by decide)]
  rfl

private theorem aux885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 885 ↔ endC3b t A B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 885 (by decide)]
  rfl

private theorem aux895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 895 ↔ ordFull t A {2,4,6} {1,3,5} 0 1 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 895 (by decide)]
  rfl

private theorem aux896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 896 ↔ ordFull t B {2,4,6} {1,3,5} 0 1 := by
  unfold v Attach104108.val Selector.valuation
  rw [Membership.selector 896 (by decide)]
  rfl

private theorem c30654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 1 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((litPat false 0 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 107 → ¬ v t A B 190 → False := by
  intro p deny
  exact deny ((litPat true 83 [0, 1, 2, 3, 2, 3, 2] (TradeIndex.face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((litPat true 0 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 2 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat false 84 [0, 1, 2, 3, 2, 3, 3] (TradeIndex.face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((litPat false 1 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 108 → ¬ v t A B 191 → False := by
  intro p deny
  exact deny ((litPat true 84 [0, 1, 2, 3, 2, 3, 3] (TradeIndex.face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((litPat true 1 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 22 → ¬ v t A B 36 → ¬ v t A B 23 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide)
    ((litPat false 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 22 → ¬ v t A B 36 → ¬ v t A B 21 → ¬ v t A B 773 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux773.mpr h3)

private theorem c30665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat false 54 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux774.mp p).1)

private theorem c30675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux775.mp p).1)

private theorem c30677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 774 → ¬ v t A B 775 → ¬ v t A B 127 → False := by
  intro p n0 n1 nb
  rcases (aux773.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux774.mpr hp)
  · exact n1 (aux775.mpr hq)

private theorem c30678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 22 → ¬ v t A B 23 → ¬ v t A B 33 → ¬ v t A B 776 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 32 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux776.mpr h3)

private theorem c30681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c30693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 128 → ¬ v t A B 142 → ¬ v t A B 129 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 128 → ¬ v t A B 142 → ¬ v t A B 127 → ¬ v t A B 779 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux779.mpr h3)

private theorem c30695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 166 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 165 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux780.mp p).1)

private theorem c30706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux781.mp p).1)

private theorem c30708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 780 → ¬ v t A B 781 → ¬ v t A B 21 → False := by
  intro p n0 n1 nb
  rcases (aux779.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux780.mpr hp)
  · exact n1 (aux781.mpr hq)

private theorem c30709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 128 → ¬ v t A B 129 → ¬ v t A B 139 → ¬ v t A B 782 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 21 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 32 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux782.mpr h3)

private theorem c30712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 185 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c30716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 160 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c30724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 24 → ¬ v t A B 62 → ¬ v t A B 25 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide)
    ((litPat false 23 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 61 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 24 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 130 → ¬ v t A B 168 → ¬ v t A B 131 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 23 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 61 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 24 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 130 → ¬ v t A B 168 → ¬ v t A B 127 → ¬ v t A B 791 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 23 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 61 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux791.mpr h3)

private theorem c30757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 131 → False := by
  intro p deny
  exact deny ((litPat true 24 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨0,2,6,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux791.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 31 → ¬ v t A B 35 → ¬ v t A B 32 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 30 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 31 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 31 → ¬ v t A B 35 → ¬ v t A B 21 → ¬ v t A B 797 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux797.mpr h3)

private theorem c30796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat false 82 [0, 1, 2, 3, 2, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat false 81 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux797.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux798.mp p).1)

private theorem c30807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux799.mp p).1)

private theorem c30809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 798 → ¬ v t A B 799 → ¬ v t A B 127 → False := by
  intro p n0 n1 nb
  rcases (aux797.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux798.mpr hp)
  · exact n1 (aux799.mpr hq)

private theorem c30810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 31 → ¬ v t A B 32 → ¬ v t A B 33 → ¬ v t A B 800 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 31 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 32 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux800.mpr h3)

private theorem c30811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.paint ⟨6,3,1,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat false 77 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat false 71 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux800.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux801.mp p).1)

private theorem c30822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux802.mp p).1)

private theorem c30824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 801 → ¬ v t A B 802 → ¬ v t A B 139 → False := by
  intro p n0 n1 nb
  rcases (aux800.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 32 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux802.mpr hp)
  · exact n0 (aux801.mpr hq)

private theorem c30825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 137 → ¬ v t A B 141 → ¬ v t A B 138 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 30 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 31 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 137 → ¬ v t A B 141 → ¬ v t A B 127 → ¬ v t A B 803 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 34 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux803.mpr h3)

private theorem c30828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 189 → False := by
  intro p deny
  exact deny ((litPat true 82 [0, 1, 2, 3, 2, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 188 → False := by
  intro p deny
  exact deny ((litPat true 81 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux803.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux804.mp p).1)

private theorem c30838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux805.mp p).1)

private theorem c30840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 804 → ¬ v t A B 805 → ¬ v t A B 21 → False := by
  intro p n0 n1 nb
  rcases (aux803.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux804.mpr hp)
  · exact n1 (aux805.mpr hq)

private theorem c30841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 137 → ¬ v t A B 138 → ¬ v t A B 139 → ¬ v t A B 806 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 31 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 32 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux806.mpr h3)

private theorem c30844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 77 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 178 → False := by
  intro p deny
  exact deny ((litPat true 71 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux806.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux807.mp p).1)

private theorem c30853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux808.mp p).1)

private theorem c30855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 807 → ¬ v t A B 808 → ¬ v t A B 33 → False := by
  intro p n0 n1 nb
  rcases (aux806.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 32 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux808.mpr hp)
  · exact n0 (aux807.mpr hq)

private theorem c30856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 51 → ¬ v t A B 61 → ¬ v t A B 52 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide)
    ((litPat false 50 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 60 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 51 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 51 → ¬ v t A B 61 → ¬ v t A B 21 → ¬ v t A B 809 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,4,6,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 50 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 60 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux809.mpr h3)

private theorem c30858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.paint ⟨0,4,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux809.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 157 → ¬ v t A B 167 → ¬ v t A B 158 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 50 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 60 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 51 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 157 → ¬ v t A B 167 → ¬ v t A B 127 → ¬ v t A B 815 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,4,6,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 50 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 60 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux815.mpr h3)

private theorem c30892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 161 → False := by
  intro p deny
  exact deny ((litPat true 54 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux815.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c30903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 157 → ¬ v t A B 158 → ¬ v t A B 162 → ¬ v t A B 818 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 50 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 51 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face ⟨6,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 55 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux818.mpr h3)

private theorem c30904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 167 → False := by
  intro p deny
  exact deny ((litPat true 60 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux818.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 21 → ¬ v t A B 32 → ¬ v t A B 23 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 20 31 22 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c30919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 127 → ¬ v t A B 138 → ¬ v t A B 129 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 20 31 22 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c30920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 21 → ¬ v t A B 52 → ¬ v t A B 25 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 20 51 24 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c30921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 127 → ¬ v t A B 158 → ¬ v t A B 131 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 20 51 24 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c30925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 162 → ¬ v t A B 168 → ¬ v t A B 167 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 55 61 60 {1,3,5} {2,4,6} 0 6 2 4
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 2, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 2] rfl (by decide +kernel))

private theorem c30926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 821 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux821.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := (aux828.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := ((aux828.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux828.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 25 → False := by
  intro p deny
  have mem := ((aux828.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 24 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := ((aux829.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux829.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 25 → False := by
  intro p deny
  have mem := ((aux829.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 24 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → v t A B 22 → ¬ v t A B 63 → False := by
  intro p hd deny
  have htr : triple t A {0,2,4} (({1,3,5} : Finset V).erase 5) {6,5} := by
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide,
        show ({6,5} : Finset V) = {5,6} by decide]
    exact (litTriple false 21 (by decide) [0, 1, 0, 1, 0, 2, 2] rfl {0,2,4} {1,3} {5,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 62 (by decide) [0, 1, 2, 1, 3, 1, 4] rfl {1,3,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux829.mp p).2.2 htr))

private theorem c30970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 21 → ¬ v t A B 821 → ¬ v t A B 828 → ¬ v t A B 829 → ¬ v t A B 34 → False := by
  intro p na821 na828 na829 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104108 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na821 (aux821.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na828 (aux828.mpr hand)
    · exact na829 (aux829.mpr hand)

private theorem c30973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := (aux830.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := (aux837.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux837.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux837.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux837.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 24 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := (aux838.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux838.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux838.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux838.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 24 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → v t A B 128 → ¬ v t A B 169 → False := by
  intro p hd deny
  have htr : triple t B {0,2,4} (({1,3,5} : Finset V).erase 5) {6,5} := by
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide,
        show ({6,5} : Finset V) = {5,6} by decide]
    exact (litTriple true 21 (by decide) [0, 1, 0, 1, 0, 2, 2] rfl {0,2,4} {1,3} {5,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle true 62 (by decide) [0, 1, 2, 1, 3, 1, 4] rfl {1,3,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux838.mp p).2.2 htr))

private theorem c31017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 127 → ¬ v t A B 830 → ¬ v t A B 837 → ¬ v t A B 838 → ¬ v t A B 140 → False := by
  intro p na830 na837 na838 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104108 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na830 (aux830.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na837 (aux837.mpr hand)
    · exact na838 (aux838.mpr hand)

private theorem c31018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 127 → ¬ v t A B 830 → ¬ v t A B 837 → ¬ v t A B 838 → ¬ v t A B 138 → False := by
  intro p na830 na837 na838 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth true 31 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104108 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na830 (aux830.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na837 (aux837.mpr hand)
    · exact na838 (aux838.mpr hand)

private theorem c31020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := (aux839.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := (aux846.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 21 → ¬ v t A B 839 → ¬ v t A B 846 → ¬ v t A B 847 → ¬ v t A B 57 → False := by
  intro p na839 na846 na847 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104108 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na839 (aux839.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na846 (aux846.mpr hand)
    · exact na847 (aux847.mpr hand)

private theorem c31065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 21 → ¬ v t A B 839 → ¬ v t A B 846 → ¬ v t A B 847 → ¬ v t A B 52 → False := by
  intro p na839 na846 na847 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104108 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na839 (aux839.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na846 (aux846.mpr hand)
    · exact na847 (aux847.mpr hand)

private theorem c31067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := (aux848.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 855 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := ((aux855.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 855 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := ((aux855.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 855 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux855.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := ((aux856.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := ((aux856.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux856.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 127 → ¬ v t A B 848 → ¬ v t A B 855 → ¬ v t A B 856 → ¬ v t A B 163 → False := by
  intro p na848 na855 na856 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 20 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104108 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na848 (aux848.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na855 (aux855.mpr hand)
    · exact na856 (aux856.mpr hand)

private theorem c31164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 181 → False := by
  intro p deny
  have mem := ((aux866.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 74 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := ((aux866.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 867 → ¬ v t A B 181 → False := by
  intro p deny
  have mem := ((aux867.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 74 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 867 → ¬ v t A B 147 → False := by
  intro p deny
  have mem := ((aux867.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 868 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := (aux868.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 139 → ¬ v t A B 866 → ¬ v t A B 867 → ¬ v t A B 868 → ¬ v t A B 140 → False := by
  intro p na866 na867 na868 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104108 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104108 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na868 (aux868.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104108 1 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na866 (aux866.mpr hand)
    · exact na867 (aux867.mpr hand)

private theorem c31208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := (aux875.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 84 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := ((aux875.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 35 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 35 → False := by
  intro p deny
  have mem := ((aux875.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux875.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux875.mp p).2.1 6 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 85 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 33 → ¬ v t A B 875 → ¬ v t A B 85 → False := by
  intro p na875 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 32 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 84 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104108 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na875 (aux875.mpr hand)

private theorem c31217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 33 → ¬ v t A B 875 → ¬ v t A B 75 → False := by
  intro p na875 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 32 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 74 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104108 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na875 (aux875.mpr hand)

private theorem c31218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 33 → ¬ v t A B 875 → ¬ v t A B 41 → False := by
  intro p na875 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 32 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104108 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na875 (aux875.mpr hand)

private theorem c31219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 191 → False := by
  intro p deny
  have mem := (aux876.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 84 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := ((aux876.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 35 (by decide) [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := ((aux876.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 34 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := ((aux876.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 192 → False := by
  intro p deny
  have mem := ((aux876.mp p).2.1 6 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 85 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 139 → ¬ v t A B 876 → ¬ v t A B 191 → False := by
  intro p na876 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 84 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104108 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na876 (aux876.mpr hand)

private theorem c31228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 139 → ¬ v t A B 876 → ¬ v t A B 181 → False := by
  intro p na876 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 74 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104108 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na876 (aux876.mpr hand)

private theorem c31229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 139 → ¬ v t A B 876 → ¬ v t A B 147 → False := by
  intro p na876 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 32 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 40 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104108 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104108 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na876 (aux876.mpr hand)

private theorem c31233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := ((aux877.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 80 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux877.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 57 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := ((aux878.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 80 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux878.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 57 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := (aux879.mp p).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := aux880.mp p
  unfold endC1 at mem
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = {0,2,4} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 881 → ¬ v t A B 127 → ¬ v t A B 139 → ¬ v t A B 140 → False := by
  intro p
  have hw := (aux881.mp p).2.2
  rw [show insert (0 : V) (({2,4,6} : Finset V).erase 6) = Joint.decode 21 by decide,
      show ({1,3,5} : Finset V).erase 1 = Joint.decode 40 by decide,
      show ({6} : Finset V) = Joint.decode 64 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 21 40 64)
    (fun q => Joint.decode 21 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 21).Nonempty ∧ (s ∩ Joint.decode 64).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [127, 139, 140] (by decide +kernel) hw

private theorem c31252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := (aux882.mp p).2.1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 80 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := (aux883.mp p).2.1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 57 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 58 → False := by
  intro p; exact (aux884.mp p).elim

private theorem c31269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 885 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux885.mp p).1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 57 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 880 → ¬ v t A B 881 → ¬ v t A B 882 → ¬ v t A B 883 → ¬ v t A B 884 → ¬ v t A B 885 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux879.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux880.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,5} : Finset V), d = 1 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux881.mpr h2)
    · exact n2b (aux882.mpr h2)
    · exact n2c (aux883.mpr h2)
  · exact n3b (aux885.mpr h3)

private theorem c31274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 56 → ¬ v t A B 877 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 62 → False := by
  intro p na877 na878 na879 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 55 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth false 61 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104108 0 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104108 0 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na879 (aux879.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104108 0 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na877 (aux877.mpr hand)
    · exact na878 (aux878.mpr hand)

private theorem c31275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 56 → ¬ v t A B 877 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 61 → False := by
  intro p na877 na878 na879 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 55 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth false 60 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {1,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104108 0 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104108 0 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na879 (aux879.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104108 0 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na877 (aux877.mpr hand)
    · exact na878 (aux878.mpr hand)

private theorem c31276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 56 → ¬ v t A B 877 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 57 → False := by
  intro p na877 na878 na879 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 55 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104108 0 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104108 0 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na879 (aux879.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104108 0 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na877 (aux877.mpr hand)
    · exact na878 (aux878.mpr hand)

private theorem c31324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := (aux895.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 83 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := ((aux895.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 61 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux895.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 60 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := ((aux895.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux895.mp p).2.1 6 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 85 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 56 → ¬ v t A B 895 → ¬ v t A B 84 → False := by
  intro p na895 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 55 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth false 83 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104108 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na895 (aux895.mpr hand)

private theorem c31333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 56 → ¬ v t A B 895 → ¬ v t A B 81 → False := by
  intro p na895 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 55 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth false 80 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104108 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na895 (aux895.mpr hand)

private theorem c31334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 56 → ¬ v t A B 895 → ¬ v t A B 58 → False := by
  intro p na895 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 55 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth false 57 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104108 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na895 (aux895.mpr hand)

private theorem c31335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := (aux896.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 83 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := ((aux896.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 61 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux896.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 60 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux896.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 192 → False := by
  intro p deny
  have mem := ((aux896.mp p).2.1 6 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 85 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 162 → ¬ v t A B 896 → ¬ v t A B 190 → False := by
  intro p na896 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 55 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth true 83 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104108 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na896 (aux896.mpr hand)

private theorem c31344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 162 → ¬ v t A B 896 → ¬ v t A B 187 → False := by
  intro p na896 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 55 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth true 80 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104108 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na896 (aux896.mpr hand)

private theorem c31345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104108) : v t A B 162 → ¬ v t A B 896 → ¬ v t A B 164 → False := by
  intro p na896 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 55 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth true 57 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104108 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104108 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na896 (aux896.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104108 i j = true) : False := by
  have agree : Realizes G t 104108 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104108 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104108.unsat (v t A B) (show R104108.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 13 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 22 (by decide)⟩⟩, ⟨⟨no 23 (by decide), no 24 (by decide)⟩, ⟨no 28 (by decide), no 30 (by decide)⟩⟩⟩, ⟨⟨⟨no 31 (by decide), no 32 (by decide)⟩, ⟨no 33 (by decide), no 34 (by decide)⟩⟩, ⟨⟨no 35 (by decide), no 40 (by decide)⟩, ⟨no 48 (by decide), no 50 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 51 (by decide), no 53 (by decide)⟩, ⟨no 54 (by decide), no 55 (by decide)⟩⟩, ⟨⟨no 56 (by decide), no 57 (by decide)⟩, ⟨no 58 (by decide), no 59 (by decide)⟩⟩⟩, ⟨⟨⟨no 60 (by decide), no 61 (by decide)⟩, ⟨no 62 (by decide), no 71 (by decide)⟩⟩, ⟨⟨no 74 (by decide), no 77 (by decide)⟩, ⟨no 78 (by decide), no 80 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 81 (by decide), no 82 (by decide)⟩, ⟨no 83 (by decide), no 84 (by decide)⟩⟩, ⟨⟨no 85 (by decide), row504 h.agree (rest t A B)⟩, ⟨row505 h.agree (rest t A B), row516 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row517 h.agree (rest t A B), row522 h.agree (rest t A B)⟩, ⟨row523 h.agree (rest t A B), row598 h.agree (rest t A B)⟩⟩, ⟨⟨row599 h.agree (rest t A B), row600 h.agree (rest t A B)⟩, ⟨row601 h.agree (rest t A B), row602 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row603 h.agree (rest t A B), row687 h.agree (rest t A B)⟩, ⟨row689 h.agree (rest t A B), row691 h.agree (rest t A B)⟩⟩, ⟨⟨row693 h.agree (rest t A B), row698 h.agree (rest t A B)⟩, ⟨row708 h.agree (rest t A B), row709 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row726 h.agree (rest t A B), row820 h.agree (rest t A B)⟩, ⟨row821 h.agree (rest t A B), row822 h.agree (rest t A B)⟩⟩, ⟨⟨row823 h.agree (rest t A B), row907 h.agree (rest t A B)⟩, ⟨row908 h.agree (rest t A B), row909 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row911 h.agree (rest t A B), row912 h.agree (rest t A B)⟩, ⟨row913 h.agree (rest t A B), row922 h.agree (rest t A B)⟩⟩, ⟨⟨row923 h.agree (rest t A B), row932 h.agree (rest t A B)⟩, ⟨row933 h.agree (rest t A B), row947 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1040 h.agree (rest t A B), row1041 h.agree (rest t A B)⟩, ⟨row1042 h.agree (rest t A B), row1043 h.agree (rest t A B)⟩⟩, ⟨⟨row1047 h.agree (rest t A B), row1049 h.agree (rest t A B)⟩, ⟨row1051 h.agree (rest t A B), row1054 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1055 h.agree (rest t A B), row1063 h.agree (rest t A B)⟩, ⟨row1066 h.agree (rest t A B), row1067 h.agree (rest t A B)⟩⟩, ⟨⟨row1095 h.agree (rest t A B), row1096 h.agree (rest t A B)⟩, ⟨row1202 h.agree (rest t A B), row1203 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1212 h.agree (rest t A B), row1213 h.agree (rest t A B)⟩, ⟨row1214 h.agree (rest t A B), row1215 h.agree (rest t A B)⟩⟩, ⟨⟨row1232 h.agree (rest t A B), row1233 h.agree (rest t A B)⟩, ⟨row1336 h.agree (rest t A B), row1337 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1338 h.agree (rest t A B), row1339 h.agree (rest t A B)⟩, ⟨row1341 h.agree (rest t A B), row1360 h.agree (rest t A B)⟩⟩, ⟨⟨row1361 h.agree (rest t A B), row1424 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1425 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1426 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1427 h.agree (rest t A B), row1428 h.agree (rest t A B)⟩, ⟨row1429 h.agree (rest t A B), row1430 h.agree (rest t A B)⟩⟩, ⟨⟨row1431 h.agree (rest t A B), row1438 h.agree (rest t A B)⟩, ⟨row1445 h.agree (rest t A B), row1454 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1455 h.agree (rest t A B), row1522 h.agree (rest t A B)⟩, ⟨row1524 h.agree (rest t A B), row1525 h.agree (rest t A B)⟩⟩, ⟨⟨row1528 h.agree (rest t A B), row1529 h.agree (rest t A B)⟩, ⟨row1533 h.agree (rest t A B), row1536 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1537 h.agree (rest t A B), row1538 h.agree (rest t A B)⟩, ⟨row1539 h.agree (rest t A B), row1541 h.agree (rest t A B)⟩⟩, ⟨⟨row1548 h.agree (rest t A B), row1573 h.agree (rest t A B)⟩, ⟨row1672 h.agree (rest t A B), row1673 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1678 h.agree (rest t A B), row1692 h.agree (rest t A B)⟩, ⟨row1774 h.agree (rest t A B), row1775 h.agree (rest t A B)⟩⟩, ⟨⟨row1776 h.agree (rest t A B), row1798 h.agree (rest t A B)⟩, ⟨row1866 h.agree (rest t A B), row1867 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1872 h.agree (rest t A B), row1873 h.agree (rest t A B)⟩, ⟨row1888 h.agree (rest t A B), row1904 h.agree (rest t A B)⟩⟩, ⟨⟨row1994 h.agree (rest t A B), row1995 h.agree (rest t A B)⟩, ⟨row2004 h.agree (rest t A B), row2005 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2014 h.agree (rest t A B), row2095 h.agree (rest t A B)⟩, ⟨row2097 h.agree (rest t A B), row2099 h.agree (rest t A B)⟩⟩, ⟨⟨row2100 h.agree (rest t A B), row2101 h.agree (rest t A B)⟩, ⟨row2110 h.agree (rest t A B), row2111 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2120 h.agree (rest t A B), row2121 h.agree (rest t A B)⟩, ⟨row2140 h.agree (rest t A B), row2141 h.agree (rest t A B)⟩⟩, ⟨⟨row2220 h.agree (rest t A B), row2221 h.agree (rest t A B)⟩, ⟨row2222 h.agree (rest t A B), row2223 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2280 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2281 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2282 h.agree (rest t A B), row2283 h.agree (rest t A B)⟩⟩, ⟨⟨row2284 h.agree (rest t A B), row2285 h.agree (rest t A B)⟩, ⟨row2368 h.agree (rest t A B), row2369 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2372 h.agree (rest t A B), row2373 h.agree (rest t A B)⟩, ⟨row2456 h.agree (rest t A B), row2457 h.agree (rest t A B)⟩⟩, ⟨⟨row2459 h.agree (rest t A B), row2468 h.agree (rest t A B)⟩, ⟨row2469 h.agree (rest t A B), row2474 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2475 h.agree (rest t A B), row2484 h.agree (rest t A B)⟩, ⟨row2572 h.agree (rest t A B), row2573 h.agree (rest t A B)⟩⟩, ⟨⟨row2574 h.agree (rest t A B), row2575 h.agree (rest t A B)⟩, ⟨row2579 h.agree (rest t A B), row2581 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2598 h.agree (rest t A B), row2599 h.agree (rest t A B)⟩, ⟨row2606 h.agree (rest t A B), row2729 h.agree (rest t A B)⟩⟩, ⟨⟨row2731 h.agree (rest t A B), row2733 h.agree (rest t A B)⟩, ⟨row2742 h.agree (rest t A B), row2744 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2752 h.agree (rest t A B), row2753 h.agree (rest t A B)⟩, ⟨row2775 h.agree (rest t A B), row2870 h.agree (rest t A B)⟩⟩, ⟨⟨row2871 h.agree (rest t A B), row2872 h.agree (rest t A B)⟩, ⟨row2873 h.agree (rest t A B), row2952 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2953 h.agree (rest t A B), row2962 h.agree (rest t A B)⟩, ⟨row2963 h.agree (rest t A B), row2966 h.agree (rest t A B)⟩⟩, ⟨⟨row2967 h.agree (rest t A B), row3080 h.agree (rest t A B)⟩, ⟨row3081 h.agree (rest t A B), row3090 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3091 h.agree (rest t A B), row3174 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3175 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3177 h.agree (rest t A B)⟩⟩, ⟨⟨row3267 h.agree (rest t A B), row3401 h.agree (rest t A B)⟩, ⟨row3543 h.agree (rest t A B), row3665 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3767 h.agree (rest t A B), row3889 h.agree (rest t A B)⟩, ⟨row3999 h.agree (rest t A B), row4079 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4081 h.agree (rest t A B), row4167 h.agree (rest t A B)⟩, ⟨row4265 h.agree (rest t A B), row4365 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4493 h.agree (rest t A B), row4575 h.agree (rest t A B)⟩, ⟨row4757 h.agree (rest t A B), row4861 h.agree (rest t A B)⟩⟩, ⟨⟨row4951 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4952 h.agree (rest t A B)⟩, ⟨row4953 h.agree (rest t A B), row4954 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5038 h.agree (rest t A B), row5039 h.agree (rest t A B)⟩, ⟨row5042 h.agree (rest t A B), row5043 h.agree (rest t A B)⟩⟩, ⟨⟨row5044 h.agree (rest t A B), row5045 h.agree (rest t A B)⟩, ⟨row5132 h.agree (rest t A B), row5133 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5134 h.agree (rest t A B), row5135 h.agree (rest t A B)⟩, ⟨row5137 h.agree (rest t A B), row5146 h.agree (rest t A B)⟩⟩, ⟨⟨row5147 h.agree (rest t A B), row5160 h.agree (rest t A B)⟩, ⟨row5252 h.agree (rest t A B), row5253 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5254 h.agree (rest t A B), row5255 h.agree (rest t A B)⟩, ⟨row5335 h.agree (rest t A B), row5336 h.agree (rest t A B)⟩⟩, ⟨⟨row5337 h.agree (rest t A B), row5341 h.agree (rest t A B)⟩, ⟨row5362 h.agree (rest t A B), row5380 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5381 h.agree (rest t A B), row5472 h.agree (rest t A B)⟩, ⟨row5473 h.agree (rest t A B), row5474 h.agree (rest t A B)⟩⟩, ⟨⟨row5475 h.agree (rest t A B), row5481 h.agree (rest t A B)⟩, ⟨row5482 h.agree (rest t A B), row5487 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5523 h.agree (rest t A B), row5524 h.agree (rest t A B)⟩, ⟨row5628 h.agree (rest t A B), row5629 h.agree (rest t A B)⟩⟩, ⟨⟨row5638 h.agree (rest t A B), row5642 h.agree (rest t A B)⟩, ⟨row5643 h.agree (rest t A B), row5662 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5663 h.agree (rest t A B), row5756 h.agree (rest t A B)⟩, ⟨row5757 h.agree (rest t A B), row5770 h.agree (rest t A B)⟩⟩, ⟨⟨row5771 h.agree (rest t A B), row5844 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5845 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5846 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5847 h.agree (rest t A B), row5848 h.agree (rest t A B)⟩, ⟨row5849 h.agree (rest t A B), row5850 h.agree (rest t A B)⟩⟩, ⟨⟨row5851 h.agree (rest t A B), row5855 h.agree (rest t A B)⟩, ⟨row5861 h.agree (rest t A B), row5875 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5942 h.agree (rest t A B), row5943 h.agree (rest t A B)⟩, ⟨row5944 h.agree (rest t A B), row5945 h.agree (rest t A B)⟩⟩, ⟨⟨row6004 h.agree (rest t A B), row6005 h.agree (rest t A B)⟩, ⟨row6010 h.agree (rest t A B), row6040 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6104 h.agree (rest t A B), row6105 h.agree (rest t A B)⟩, ⟨row6108 h.agree (rest t A B), row6109 h.agree (rest t A B)⟩⟩, ⟨⟨row6110 h.agree (rest t A B), row6111 h.agree (rest t A B)⟩, ⟨row6204 h.agree (rest t A B), row6205 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6212 h.agree (rest t A B), row6213 h.agree (rest t A B)⟩, ⟨row6224 h.agree (rest t A B), row6225 h.agree (rest t A B)⟩⟩, ⟨⟨row6268 h.agree (rest t A B), row6269 h.agree (rest t A B)⟩, ⟨row6334 h.agree (rest t A B), row6335 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6336 h.agree (rest t A B), row6338 h.agree (rest t A B)⟩, ⟨row6426 h.agree (rest t A B), row6427 h.agree (rest t A B)⟩⟩, ⟨⟨row6428 h.agree (rest t A B), row6429 h.agree (rest t A B)⟩, ⟨row6430 h.agree (rest t A B), row6432 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6433 h.agree (rest t A B), row6457 h.agree (rest t A B)⟩, ⟨row6472 h.agree (rest t A B), row6473 h.agree (rest t A B)⟩⟩, ⟨⟨row6552 h.agree (rest t A B), row6553 h.agree (rest t A B)⟩, ⟨row6554 h.agree (rest t A B), row6555 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6560 h.agree (rest t A B), row6561 h.agree (rest t A B)⟩, ⟨row6563 h.agree (rest t A B), row6564 h.agree (rest t A B)⟩⟩, ⟨⟨row6565 h.agree (rest t A B), row6568 h.agree (rest t A B)⟩, ⟨row6569 h.agree (rest t A B), row6603 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6700 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6701 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8478 h.agree (rest t A B), row8479 h.agree (rest t A B)⟩⟩, ⟨⟨row8480 h.agree (rest t A B), row8481 h.agree (rest t A B)⟩, ⟨row8560 h.agree (rest t A B), row8561 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8567 h.agree (rest t A B), row8659 h.agree (rest t A B)⟩, ⟨row8660 h.agree (rest t A B), row8661 h.agree (rest t A B)⟩⟩, ⟨⟨row8663 h.agree (rest t A B), row8668 h.agree (rest t A B)⟩, ⟨row8669 h.agree (rest t A B), row8673 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8686 h.agree (rest t A B), row8764 h.agree (rest t A B)⟩, ⟨row8765 h.agree (rest t A B), row8766 h.agree (rest t A B)⟩⟩, ⟨⟨row8767 h.agree (rest t A B), row8846 h.agree (rest t A B)⟩, ⟨row8847 h.agree (rest t A B), row8849 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8865 h.agree (rest t A B), row8875 h.agree (rest t A B)⟩, ⟨row8953 h.agree (rest t A B), row8954 h.agree (rest t A B)⟩⟩, ⟨⟨row8955 h.agree (rest t A B), row8959 h.agree (rest t A B)⟩, ⟨row8964 h.agree (rest t A B), row8986 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8999 h.agree (rest t A B), row9095 h.agree (rest t A B)⟩, ⟨row9104 h.agree (rest t A B), row9105 h.agree (rest t A B)⟩⟩, ⟨⟨row9108 h.agree (rest t A B), row9242 h.agree (rest t A B)⟩, ⟨row9243 h.agree (rest t A B), row9252 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9253 h.agree (rest t A B), row9340 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9341 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13646 h.agree (rest t A B)⟩⟩, ⟨⟨row13647 h.agree (rest t A B), row13648 h.agree (rest t A B)⟩, ⟨row13649 h.agree (rest t A B), row13738 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row13739 h.agree (rest t A B), row13740 h.agree (rest t A B)⟩, ⟨row13742 h.agree (rest t A B), row13743 h.agree (rest t A B)⟩⟩, ⟨⟨row13744 h.agree (rest t A B), row13746 h.agree (rest t A B)⟩, ⟨row13747 h.agree (rest t A B), row13770 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13771 h.agree (rest t A B), row13852 h.agree (rest t A B)⟩, ⟨row13853 h.agree (rest t A B), row13854 h.agree (rest t A B)⟩⟩, ⟨⟨row13855 h.agree (rest t A B), row13862 h.agree (rest t A B)⟩, ⟨row13958 h.agree (rest t A B), row13960 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13961 h.agree (rest t A B), row13966 h.agree (rest t A B)⟩, ⟨row13967 h.agree (rest t A B), row14038 h.agree (rest t A B)⟩⟩, ⟨⟨row14039 h.agree (rest t A B), row14043 h.agree (rest t A B)⟩, ⟨row14048 h.agree (rest t A B), row14049 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14064 h.agree (rest t A B), row14065 h.agree (rest t A B)⟩, ⟨row14080 h.agree (rest t A B), row14168 h.agree (rest t A B)⟩⟩, ⟨⟨row14169 h.agree (rest t A B), row14170 h.agree (rest t A B)⟩, ⟨row14171 h.agree (rest t A B), row14173 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14176 h.agree (rest t A B), row14177 h.agree (rest t A B)⟩, ⟨row14178 h.agree (rest t A B), row14194 h.agree (rest t A B)⟩⟩, ⟨⟨row14204 h.agree (rest t A B), row14205 h.agree (rest t A B)⟩, ⟨row14286 h.agree (rest t A B), row14288 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14289 h.agree (rest t A B), row14290 h.agree (rest t A B)⟩, ⟨row14291 h.agree (rest t A B), row14300 h.agree (rest t A B)⟩⟩, ⟨⟨row14301 h.agree (rest t A B), row14311 h.agree (rest t A B)⟩, ⟨row14312 h.agree (rest t A B), row14313 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14430 h.agree (rest t A B), row14431 h.agree (rest t A B)⟩, ⟨row14436 h.agree (rest t A B), row14437 h.agree (rest t A B)⟩⟩, ⟨⟨row14516 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14517 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14518 h.agree (rest t A B), row14519 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14520 h.agree (rest t A B), row14521 h.agree (rest t A B)⟩, ⟨row14533 h.agree (rest t A B), row14536 h.agree (rest t A B)⟩⟩, ⟨⟨row14537 h.agree (rest t A B), row14610 h.agree (rest t A B)⟩, ⟨row14611 h.agree (rest t A B), row14613 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14616 h.agree (rest t A B), row14617 h.agree (rest t A B)⟩, ⟨row14696 h.agree (rest t A B), row14697 h.agree (rest t A B)⟩⟩, ⟨⟨row14698 h.agree (rest t A B), row14699 h.agree (rest t A B)⟩, ⟨row14800 h.agree (rest t A B), row14801 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14802 h.agree (rest t A B), row14803 h.agree (rest t A B)⟩, ⟨row14805 h.agree (rest t A B), row14808 h.agree (rest t A B)⟩⟩, ⟨⟨row14809 h.agree (rest t A B), row14811 h.agree (rest t A B)⟩, ⟨row14815 h.agree (rest t A B), row14833 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14916 h.agree (rest t A B), row14917 h.agree (rest t A B)⟩, ⟨row14918 h.agree (rest t A B), row14919 h.agree (rest t A B)⟩⟩, ⟨⟨row14920 h.agree (rest t A B), row14921 h.agree (rest t A B)⟩, ⟨row14922 h.agree (rest t A B), row14923 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14930 h.agree (rest t A B), row14931 h.agree (rest t A B)⟩, ⟨row14941 h.agree (rest t A B), row14957 h.agree (rest t A B)⟩⟩, ⟨⟨row15050 h.agree (rest t A B), row15051 h.agree (rest t A B)⟩, ⟨row15052 h.agree (rest t A B), row15053 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15060 h.agree (rest t A B), row15061 h.agree (rest t A B)⟩, ⟨row15129 h.agree (rest t A B), row15131 h.agree (rest t A B)⟩⟩, ⟨⟨row15135 h.agree (rest t A B), row15144 h.agree (rest t A B)⟩, ⟨row15145 h.agree (rest t A B), row15149 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15158 h.agree (rest t A B), row15159 h.agree (rest t A B)⟩, ⟨row15160 h.agree (rest t A B), row15161 h.agree (rest t A B)⟩⟩, ⟨⟨row15274 h.agree (rest t A B), row15275 h.agree (rest t A B)⟩, ⟨row15276 h.agree (rest t A B), row15277 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15278 h.agree (rest t A B), row15279 h.agree (rest t A B)⟩, ⟨row15285 h.agree (rest t A B), row15288 h.agree (rest t A B)⟩⟩, ⟨⟨row15289 h.agree (rest t A B), row15293 h.agree (rest t A B)⟩, ⟨row15300 h.agree (rest t A B), row15303 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15311 h.agree (rest t A B), row15388 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15389 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15391 h.agree (rest t A B)⟩⟩, ⟨⟨row15393 h.agree (rest t A B), row15479 h.agree (rest t A B)⟩, ⟨row15579 h.agree (rest t A B), row15701 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row15803 h.agree (rest t A B), row15887 h.agree (rest t A B)⟩, ⟨row15895 h.agree (rest t A B), row16007 h.agree (rest t A B)⟩⟩, ⟨⟨row16167 h.agree (rest t A B), row16169 h.agree (rest t A B)⟩, ⟨row16289 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16292 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16402 h.agree (rest t A B), row16498 h.agree (rest t A B)⟩, ⟨row16600 h.agree (rest t A B), row16708 h.agree (rest t A B)⟩⟩, ⟨⟨row16806 h.agree (rest t A B), row16946 h.agree (rest t A B)⟩, ⟨row17068 h.agree (rest t A B), row17188 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row17190 h.agree (rest t A B), row17191 h.agree (rest t A B)⟩, ⟨row17192 h.agree (rest t A B), row17193 h.agree (rest t A B)⟩⟩, ⟨⟨row17264 h.agree (rest t A B), row17265 h.agree (rest t A B)⟩, ⟨row17266 h.agree (rest t A B), row17268 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17270 h.agree (rest t A B), row17272 h.agree (rest t A B)⟩, ⟨row17280 h.agree (rest t A B), row17282 h.agree (rest t A B)⟩⟩, ⟨⟨row17296 h.agree (rest t A B), row17364 h.agree (rest t A B)⟩, ⟨row17365 h.agree (rest t A B), row17366 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17367 h.agree (rest t A B), row17472 h.agree (rest t A B)⟩, ⟨row17473 h.agree (rest t A B), row17474 h.agree (rest t A B)⟩⟩, ⟨⟨row17475 h.agree (rest t A B), row17558 h.agree (rest t A B)⟩, ⟨row17559 h.agree (rest t A B), row17560 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17562 h.agree (rest t A B), row17566 h.agree (rest t A B)⟩, ⟨row17567 h.agree (rest t A B), row17570 h.agree (rest t A B)⟩⟩, ⟨⟨row17576 h.agree (rest t A B), row17586 h.agree (rest t A B)⟩, ⟨row17670 h.agree (rest t A B), row17671 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17672 h.agree (rest t A B), row17674 h.agree (rest t A B)⟩, ⟨row17675 h.agree (rest t A B), row17676 h.agree (rest t A B)⟩⟩, ⟨⟨row17678 h.agree (rest t A B), row17688 h.agree (rest t A B)⟩, ⟨row17692 h.agree (rest t A B), row17702 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17784 h.agree (rest t A B), row17786 h.agree (rest t A B)⟩, ⟨row17787 h.agree (rest t A B), row17788 h.agree (rest t A B)⟩⟩, ⟨⟨row17798 h.agree (rest t A B), row17802 h.agree (rest t A B)⟩, ⟨row17803 h.agree (rest t A B), row17812 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row17918 h.agree (rest t A B), row17919 h.agree (rest t A B)⟩, ⟨row17928 h.agree (rest t A B), row17929 h.agree (rest t A B)⟩⟩, ⟨⟨row18002 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18003 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18005 h.agree (rest t A B), row18012 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18013 h.agree (rest t A B), row18112 h.agree (rest t A B)⟩, ⟨row18113 h.agree (rest t A B), row18176 h.agree (rest t A B)⟩⟩, ⟨⟨row18177 h.agree (rest t A B), row18272 h.agree (rest t A B)⟩, ⟨row18273 h.agree (rest t A B), row18363 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18365 h.agree (rest t A B), row18396 h.agree (rest t A B)⟩, ⟨row18397 h.agree (rest t A B), row18504 h.agree (rest t A B)⟩⟩, ⟨⟨row18505 h.agree (rest t A B), row18636 h.agree (rest t A B)⟩, ⟨row18637 h.agree (rest t A B), row18737 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18738 h.agree (rest t A B), row18739 h.agree (rest t A B)⟩, ⟨row18838 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18839 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19673 h.agree (rest t A B), row19674 h.agree (rest t A B)⟩, ⟨row19675 h.agree (rest t A B), row19743 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19754 h.agree (rest t A B), row19761 h.agree (rest t A B)⟩, ⟨row19844 h.agree (rest t A B), row19845 h.agree (rest t A B)⟩⟩, ⟨⟨row19946 h.agree (rest t A B), row19947 h.agree (rest t A B)⟩, ⟨row19949 h.agree (rest t A B), row20046 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20047 h.agree (rest t A B), row20051 h.agree (rest t A B)⟩, ⟨row20137 h.agree (rest t A B), row20150 h.agree (rest t A B)⟩⟩, ⟨⟨row20161 h.agree (rest t A B), row20287 h.agree (rest t A B)⟩, ⟨row20289 h.agree (rest t A B), row20298 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20409 h.agree (rest t A B), row20413 h.agree (rest t A B)⟩, ⟨row20422 h.agree (rest t A B), row20512 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row20513 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22262 h.agree (rest t A B)⟩, ⟨row22263 h.agree (rest t A B), row22264 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22265 h.agree (rest t A B), row22268 h.agree (rest t A B)⟩, ⟨row22269 h.agree (rest t A B), row22336 h.agree (rest t A B)⟩⟩, ⟨⟨row22337 h.agree (rest t A B), row22340 h.agree (rest t A B)⟩, ⟨row22341 h.agree (rest t A B), row22346 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row22347 h.agree (rest t A B), row22420 h.agree (rest t A B)⟩, ⟨row22421 h.agree (rest t A B), row22422 h.agree (rest t A B)⟩⟩, ⟨⟨row22423 h.agree (rest t A B), row22463 h.agree (rest t A B)⟩, ⟨row22526 h.agree (rest t A B), row22527 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22528 h.agree (rest t A B), row22530 h.agree (rest t A B)⟩, ⟨row22533 h.agree (rest t A B), row22535 h.agree (rest t A B)⟩⟩, ⟨⟨row22537 h.agree (rest t A B), row22554 h.agree (rest t A B)⟩, ⟨row22555 h.agree (rest t A B), row22638 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22640 h.agree (rest t A B), row22641 h.agree (rest t A B)⟩, ⟨row22643 h.agree (rest t A B), row22646 h.agree (rest t A B)⟩⟩, ⟨⟨row22647 h.agree (rest t A B), row22652 h.agree (rest t A B)⟩, ⟨row22653 h.agree (rest t A B), row22665 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22750 h.agree (rest t A B), row22751 h.agree (rest t A B)⟩, ⟨row22752 h.agree (rest t A B), row22753 h.agree (rest t A B)⟩⟩, ⟨⟨row22756 h.agree (rest t A B), row22757 h.agree (rest t A B)⟩, ⟨row22839 h.agree (rest t A B), row22840 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22841 h.agree (rest t A B), row22842 h.agree (rest t A B)⟩, ⟨row22844 h.agree (rest t A B), row22864 h.agree (rest t A B)⟩⟩, ⟨⟨row22865 h.agree (rest t A B), row22872 h.agree (rest t A B)⟩, ⟨row22873 h.agree (rest t A B), row22933 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22974 h.agree (rest t A B), row22975 h.agree (rest t A B)⟩, ⟨row22976 h.agree (rest t A B), row22977 h.agree (rest t A B)⟩⟩, ⟨⟨row22979 h.agree (rest t A B), row22982 h.agree (rest t A B)⟩, ⟨row22985 h.agree (rest t A B), row23002 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23003 h.agree (rest t A B), row23074 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23075 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23080 h.agree (rest t A B)⟩⟩, ⟨⟨row23081 h.agree (rest t A B), row23150 h.agree (rest t A B)⟩, ⟨row23151 h.agree (rest t A B), row23154 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23155 h.agree (rest t A B), row23234 h.agree (rest t A B)⟩, ⟨row23235 h.agree (rest t A B), row23238 h.agree (rest t A B)⟩⟩, ⟨⟨row23239 h.agree (rest t A B), row23245 h.agree (rest t A B)⟩, ⟨row23356 h.agree (rest t A B), row23357 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row23366 h.agree (rest t A B), row23367 h.agree (rest t A B)⟩, ⟨row23454 h.agree (rest t A B), row23455 h.agree (rest t A B)⟩⟩, ⟨⟨row23552 h.agree (rest t A B), row23554 h.agree (rest t A B)⟩, ⟨row23555 h.agree (rest t A B), row23557 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23561 h.agree (rest t A B), row23664 h.agree (rest t A B)⟩, ⟨row23665 h.agree (rest t A B), row23666 h.agree (rest t A B)⟩⟩, ⟨⟨row23667 h.agree (rest t A B), row23673 h.agree (rest t A B)⟩, ⟨row23679 h.agree (rest t A B), row23697 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23806 h.agree (rest t A B), row23807 h.agree (rest t A B)⟩, ⟨row23817 h.agree (rest t A B), row23820 h.agree (rest t A B)⟩⟩, ⟨⟨row23821 h.agree (rest t A B), row23830 h.agree (rest t A B)⟩, ⟨row23831 h.agree (rest t A B), row23920 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row23921 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23924 h.agree (rest t A B)⟩, ⟨row23994 h.agree (rest t A B), row24094 h.agree (rest t A B)⟩⟩, ⟨⟨row24196 h.agree (rest t A B), row24298 h.agree (rest t A B)⟩, ⟨row24416 h.agree (rest t A B), row24536 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24658 h.agree (rest t A B), row24762 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24764 h.agree (rest t A B), row24765 h.agree (rest t A B)⟩⟩, ⟨⟨row24766 h.agree (rest t A B), row24767 h.agree (rest t A B)⟩, ⟨row24839 h.agree (rest t A B), row24842 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24843 h.agree (rest t A B), row24924 h.agree (rest t A B)⟩, ⟨row24925 h.agree (rest t A B), row24926 h.agree (rest t A B)⟩⟩, ⟨⟨row24927 h.agree (rest t A B), row25024 h.agree (rest t A B)⟩, ⟨row25025 h.agree (rest t A B), row25026 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25029 h.agree (rest t A B), row25035 h.agree (rest t A B)⟩, ⟨row25138 h.agree (rest t A B), row25141 h.agree (rest t A B)⟩⟩, ⟨⟨row25147 h.agree (rest t A B), row25222 h.agree (rest t A B)⟩, ⟨row25223 h.agree (rest t A B), row25228 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25229 h.agree (rest t A B), row25337 h.agree (rest t A B)⟩, ⟨row25345 h.agree (rest t A B), row25356 h.agree (rest t A B)⟩⟩, ⟨⟨row25357 h.agree (rest t A B), row25400 h.agree (rest t A B)⟩, ⟨row25456 h.agree (rest t A B), row25457 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row25459 h.agree (rest t A B), row25474 h.agree (rest t A B)⟩, ⟨row25475 h.agree (rest t A B), row25594 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row25595 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25596 h.agree (rest t A B)⟩, ⟨row25597 h.agree (rest t A B), row25599 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25610 h.agree (rest t A B), row25611 h.agree (rest t A B)⟩, ⟨row25704 h.agree (rest t A B), row25705 h.agree (rest t A B)⟩⟩, ⟨⟨row25768 h.agree (rest t A B), row25769 h.agree (rest t A B)⟩, ⟨row25864 h.agree (rest t A B), row25865 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25954 h.agree (rest t A B), row25955 h.agree (rest t A B)⟩, ⟨row25956 h.agree (rest t A B), row25962 h.agree (rest t A B)⟩⟩, ⟨⟨row25971 h.agree (rest t A B), row25985 h.agree (rest t A B)⟩, ⟨row26090 h.agree (rest t A B), row26091 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26096 h.agree (rest t A B), row26097 h.agree (rest t A B)⟩, ⟨row26228 h.agree (rest t A B), row26229 h.agree (rest t A B)⟩⟩, ⟨⟨row26325 h.agree (rest t A B), row26326 h.agree (rest t A B)⟩, ⟨row26327 h.agree (rest t A B), row26329 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26330 h.agree (rest t A B), row26340 h.agree (rest t A B)⟩, ⟨row26341 h.agree (rest t A B), row26342 h.agree (rest t A B)⟩⟩, ⟨⟨row26430 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26431 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row27338 h.agree (rest t A B), row27339 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27406 h.agree (rest t A B), row27407 h.agree (rest t A B)⟩, ⟨row27408 h.agree (rest t A B), row27490 h.agree (rest t A B)⟩⟩, ⟨⟨row27491 h.agree (rest t A B), row27494 h.agree (rest t A B)⟩, ⟨row27586 h.agree (rest t A B), row27587 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27598 h.agree (rest t A B), row27599 h.agree (rest t A B)⟩, ⟨row27694 h.agree (rest t A B), row27695 h.agree (rest t A B)⟩⟩, ⟨⟨row27792 h.agree (rest t A B), row27794 h.agree (rest t A B)⟩, ⟨row27800 h.agree (rest t A B), row27801 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27886 h.agree (rest t A B), row27887 h.agree (rest t A B)⟩, ⟨row27888 h.agree (rest t A B), row27912 h.agree (rest t A B)⟩⟩, ⟨⟨row28012 h.agree (rest t A B), row28022 h.agree (rest t A B)⟩, ⟨row28023 h.agree (rest t A B), row28136 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row28137 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row28142 h.agree (rest t A B)⟩, ⟨row28222 h.agree (rest t A B), row28308 h.agree (rest t A B)⟩⟩, ⟨⟨row28390 h.agree (rest t A B), row28498 h.agree (rest t A B)⟩, ⟨row28610 h.agree (rest t A B), row28722 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28830 h.agree (rest t A B), row28940 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c30654 h, c30656 h⟩⟩, ⟨⟨c30658 h, c30660 h⟩, ⟨c30662 h, c30663 h⟩⟩⟩⟩, ⟨⟨⟨⟨c30665, c30666⟩, ⟨c30669, c30673⟩⟩, ⟨⟨c30675, c30677⟩, ⟨c30678 h, c30681⟩⟩⟩, ⟨⟨⟨c30682, c30685⟩, ⟨c30686, c30693 h⟩⟩, ⟨⟨c30694 h, c30695⟩, ⟨c30696, c30700⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30704, c30706⟩, ⟨c30708, c30709 h⟩⟩, ⟨⟨c30712, c30713⟩, ⟨c30716, c30717⟩⟩⟩, ⟨⟨⟨c30724 h, c30755 h⟩, ⟨c30756 h, c30757⟩⟩, ⟨⟨c30794 h, c30795 h⟩, ⟨c30796, c30797⟩⟩⟩⟩, ⟨⟨⟨⟨c30801, c30805⟩, ⟨c30807, c30809⟩⟩, ⟨⟨c30810 h, c30811⟩, ⟨c30813, c30817⟩⟩⟩, ⟨⟨⟨c30820, c30822⟩, ⟨c30824, c30825 h⟩⟩, ⟨⟨c30826 h, c30828⟩, ⟨c30832, c30836⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c30838, c30840⟩, ⟨c30841 h, c30844⟩⟩, ⟨⟨c30848, c30851⟩, ⟨c30853, c30855⟩⟩⟩, ⟨⟨⟨c30856 h, c30857 h⟩, ⟨c30858, c30887 h⟩⟩, ⟨⟨c30888 h, c30892⟩, ⟨c30903 h, c30904⟩⟩⟩⟩, ⟨⟨⟨⟨c30918 h, c30919 h⟩, ⟨c30920 h, c30921 h⟩⟩, ⟨⟨c30925 h, c30926⟩, ⟨c30954, c30955⟩⟩⟩, ⟨⟨⟨c30957, c30959⟩, ⟨c30963, c30965⟩⟩, ⟨⟨c30967, c30969⟩, ⟨c30970 h, c30973⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31001, c31002⟩, ⟨c31004, c31006⟩⟩, ⟨⟨c31009, c31010⟩, ⟨c31012, c31014⟩⟩⟩, ⟨⟨⟨c31016, c31017 h⟩, ⟨c31018 h, c31020⟩⟩, ⟨⟨c31048, c31049⟩, ⟨c31051, c31053⟩⟩⟩⟩, ⟨⟨⟨⟨c31057, c31059⟩, ⟨c31061, c31064 h⟩⟩, ⟨⟨c31065 h, c31067⟩, ⟨c31096, c31098⟩⟩⟩, ⟨⟨⟨c31100, c31104⟩, ⟨c31106, c31108⟩⟩, ⟨⟨c31111 h, c31164⟩, ⟨c31166, c31172⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31174, c31177⟩, ⟨c31207 h, c31208⟩⟩, ⟨⟨c31209, c31211⟩, ⟨c31213, c31214⟩⟩⟩, ⟨⟨⟨c31216 h, c31217 h⟩, ⟨c31218 h, c31219⟩⟩, ⟨⟨c31220, c31222⟩, ⟨c31224, c31225⟩⟩⟩⟩, ⟨⟨⟨⟨c31227 h, c31228 h⟩, ⟨c31229 h, c31233⟩⟩, ⟨⟨c31235, c31241⟩, ⟨c31243, c31246⟩⟩⟩, ⟨⟨⟨c31247, c31250 h⟩, ⟨c31252, c31255⟩⟩, ⟨⟨c31262, c31269⟩, ⟨c31273, c31274 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31275 h, c31276 h⟩, ⟨c31324, c31325⟩⟩, ⟨⟨c31327, c31329⟩, ⟨c31330, c31332 h⟩⟩⟩, ⟨⟨⟨c31333 h, c31334 h⟩, ⟨c31335, c31336⟩⟩, ⟨⟨c31338, c31340⟩, ⟨c31341, c31343 h⟩⟩⟩⟩, ⟨c31344 h, c31345 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104108
