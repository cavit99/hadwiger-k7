import Section6Pilot.Attach112468
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch09
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112468
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112468 Attach112468 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 741 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,4,6,5⟩
  | 742 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 1
  | 743 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 4
  | 744 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,4⟩
  | 745 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,5,1,4⟩ 5
  | 746 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,5,1,4⟩ 6
  | 747 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,4,6,5⟩
  | 748 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 1
  | 749 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 4
  | 750 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,4⟩
  | 751 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,4⟩ 5
  | 752 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,4⟩ 6
  | 753 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,4⟩
  | 754 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,4⟩ 1
  | 755 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,4⟩ 5
  | 756 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,1,5⟩
  | 759 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,4⟩
  | 762 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,1,5⟩
  | 765 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,3⟩
  | 766 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,3⟩ 0
  | 767 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,3⟩ 2
  | 768 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,0,2⟩
  | 771 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,3⟩
  | 774 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,0,2⟩
  | 777 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,6,2⟩
  | 778 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 0
  | 779 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 3
  | 780 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,3⟩
  | 783 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,6,2⟩
  | 784 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,3,6,2⟩ 0
  | 785 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,3,6,2⟩ 3
  | 786 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,3⟩
  | 789 => endFull t A B {0,2,3} {1,4,5} 6 1
  | 796 => ordFull t A {0,2,3} {1,4,5} 6 4
  | 797 => ordFull t A {0,2,3} {1,4,5} 6 5
  | 798 => endFull t B A {0,2,3} {1,4,5} 6 1
  | 799 => endC1 t A {0,2,3} {1,4,5} 6 1
  | 800 => endC2 t B A {0,2,3} {1,4,5} 6 1 0
  | 801 => endC2 t B A {0,2,3} {1,4,5} 6 1 2
  | 802 => endC2 t B A {0,2,3} {1,4,5} 6 1 3
  | 803 => False
  | 804 => endC3b t B A {0,2,3} {1,4,5} 6 1
  | 805 => ordFull t B {0,2,3} {1,4,5} 6 4
  | 806 => ordFull t B {0,2,3} {1,4,5} 6 5
  | 807 => endFull t A B {1,4,5} {0,2,3} 6 0
  | 814 => ordFull t A {1,4,5} {0,2,3} 6 2
  | 815 => ordFull t A {1,4,5} {0,2,3} 6 3
  | 816 => endFull t B A {1,4,5} {0,2,3} 6 0
  | 823 => ordFull t B {1,4,5} {0,2,3} 6 2
  | 824 => ordFull t B {1,4,5} {0,2,3} 6 3
  | 834 => ordFull t B {0,2,3} {4,5,6} 1 4
  | 835 => ordFull t B {0,2,3} {4,5,6} 1 5
  | 836 => endFull t B A {0,2,3} {4,5,6} 1 6
  | 843 => ordFull t A {4,5,6} {0,2,3} 1 0
  | 844 => ordFull t B {4,5,6} {0,2,3} 1 0
  | 863 => ordFull t A {2,3,6} {1,4,5} 0 1
  | 864 => ordFull t B {2,3,6} {1,4,5} 0 1
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach112468.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach112468.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach112468.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach112468.val Selector.valuation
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

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,4,6,5⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 1 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 4 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,4⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,5,1,4⟩ 5 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,5,1,4⟩ 6 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,4,6,5⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 748 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 1 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 748 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 4 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,4⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,4⟩ 5 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,4⟩ 6 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,4⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,4⟩ 1 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,4⟩ 5 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,1,5⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,4⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,1,5⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,3⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

private theorem aux766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 766 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,3⟩ 0 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 766 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,3⟩ 2 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 768 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,0,2⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 768 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,3⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,0,2⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,6,2⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 0 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 3 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,3⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,6,2⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

private theorem aux784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 784 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,3,6,2⟩ 0 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 784 (by decide)]
  rfl

private theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,3,6,2⟩ 3 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

private theorem aux786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 786 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,3⟩ := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 786 (by decide)]
  rfl

private theorem aux789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 789 ↔ endFull t A B {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 789 (by decide)]
  rfl

private theorem aux796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 796 ↔ ordFull t A {0,2,3} {1,4,5} 6 4 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 796 (by decide)]
  rfl

private theorem aux797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 797 ↔ ordFull t A {0,2,3} {1,4,5} 6 5 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 797 (by decide)]
  rfl

private theorem aux798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 798 ↔ endFull t B A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 798 (by decide)]
  rfl

private theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ endC1 t A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

private theorem aux800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 800 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 0 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 800 (by decide)]
  rfl

private theorem aux801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 801 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 2 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 801 (by decide)]
  rfl

private theorem aux802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 802 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 3 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 802 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ False := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 804 ↔ endC3b t B A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 804 (by decide)]
  rfl

private theorem aux805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 805 ↔ ordFull t B {0,2,3} {1,4,5} 6 4 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 805 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ ordFull t B {0,2,3} {1,4,5} 6 5 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ endFull t A B {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

private theorem aux814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 814 ↔ ordFull t A {1,4,5} {0,2,3} 6 2 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 814 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ ordFull t A {1,4,5} {0,2,3} 6 3 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 816 ↔ endFull t B A {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 816 (by decide)]
  rfl

private theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ ordFull t B {1,4,5} {0,2,3} 6 2 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ ordFull t B {1,4,5} {0,2,3} 6 3 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 834 ↔ ordFull t B {0,2,3} {4,5,6} 1 4 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 834 (by decide)]
  rfl

private theorem aux835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 835 ↔ ordFull t B {0,2,3} {4,5,6} 1 5 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 835 (by decide)]
  rfl

private theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ endFull t B A {0,2,3} {4,5,6} 1 6 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

private theorem aux843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 843 ↔ ordFull t A {4,5,6} {0,2,3} 1 0 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 843 (by decide)]
  rfl

private theorem aux844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 844 ↔ ordFull t B {4,5,6} {0,2,3} 1 0 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 844 (by decide)]
  rfl

private theorem aux863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 863 ↔ ordFull t A {2,3,6} {1,4,5} 0 1 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 863 (by decide)]
  rfl

private theorem aux864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 864 ↔ ordFull t B {2,3,6} {1,4,5} 0 1 := by
  unfold v Attach112468.val Selector.valuation
  rw [Membership.selector 864 (by decide)]
  rfl

private theorem c354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 62 → ¬ v t A B 68 → ¬ v t A B 80 → ¬ v t A B 64 → ¬ v t A B 79 → ¬ v t A B 147 → ¬ v t A B 152 → False := by
  intro hp
  have hm : ps[61] ∈ family G t A := (Membership.left 61 (by decide)).mp hp
  have hsub : ∀ s ∈ ([34, 76] : List Nat), Joint.decode s ∈ ps[61] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[61] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([34, 76] : List Nat), s ∈ raw[61] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 61 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[61].card = raw[61].length := by
    have hok := matched.2 61 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([34, 76] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[61].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := ps.length) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [34, 76] hsub hbud [68, 80, 64, 79, 147, 152]
    (by decide +kernel) (by decide +kernel)

private theorem c25666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 1 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat false 64 [0, 1, 2, 2, 3, 3, 2] (TradeIndex.face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((litPat false 0 [0, 0, 1, 1, 2, 2, 1] (TradeIndex.face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 91 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 64 [0, 1, 2, 2, 3, 3, 2] (TradeIndex.face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((litPat true 0 [0, 0, 1, 1, 2, 2, 1] (TradeIndex.face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 2 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 2, 2, 3, 3, 3] (TradeIndex.face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((litPat false 1 [0, 0, 1, 1, 2, 2, 2] (TradeIndex.face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 92 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 2, 2, 3, 3, 3] (TradeIndex.face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((litPat true 1 [0, 0, 1, 1, 2, 2, 2] (TradeIndex.face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 18 → ¬ v t A B 25 → ¬ v t A B 19 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,5,6⟩) h (by decide) (by decide)
    ((litPat false 17 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 24 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 18 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 18 → ¬ v t A B 25 → ¬ v t A B 17 → ¬ v t A B 741 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,4,6,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 17 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 24 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux741.mpr h3)

private theorem c25686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 742 → ¬ v t A B 107 → ¬ v t A B 110 → ¬ v t A B 111 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 13 34) (fun q => TradeIndex.armTest ⟨1,4,6,5⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [107, 110, 111] (by decide +kernel) (aux742.mp p).2

private theorem c25688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 743 → ¬ v t A B 107 → ¬ v t A B 112 → ¬ v t A B 113 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 13 48) (fun q => TradeIndex.armTest ⟨1,4,6,5⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [107, 112, 113] (by decide +kernel) (aux743.mp p).2

private theorem c25689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 742 → ¬ v t A B 743 → ¬ v t A B 107 → False := by
  intro p n0 n1 nb
  rcases (aux741.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux742.mpr hp)
  · exact n1 (aux743.mpr hq)

private theorem c25690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 18 → ¬ v t A B 19 → ¬ v t A B 22 → ¬ v t A B 744 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 17 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 18 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face ⟨6,5,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 21 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux744.mpr h3)

private theorem c25700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.armFace ⟨6,5,1,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux745.mp p).1)

private theorem c25702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨6,5,1,4⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux746.mp p).1)

private theorem c25704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 745 → ¬ v t A B 746 → ¬ v t A B 112 → False := by
  intro p n0 n1 nb
  rcases (aux744.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 21 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux746.mpr hp)
  · exact n0 (aux745.mpr hq)

private theorem c25705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 108 → ¬ v t A B 115 → ¬ v t A B 109 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 17 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 24 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 18 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 108 → ¬ v t A B 115 → ¬ v t A B 107 → ¬ v t A B 747 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,4,6,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 17 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 24 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux747.mpr h3)

private theorem c25716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux748.mp p).1)

private theorem c25718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux749.mp p).1)

private theorem c25720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 748 → ¬ v t A B 749 → ¬ v t A B 17 → False := by
  intro p n0 n1 nb
  rcases (aux747.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux748.mpr hp)
  · exact n1 (aux749.mpr hq)

private theorem c25721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 108 → ¬ v t A B 109 → ¬ v t A B 112 → ¬ v t A B 750 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 17 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 18 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face ⟨6,5,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 21 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux750.mpr h3)

private theorem c25731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.armFace ⟨6,5,1,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux751.mp p).1)

private theorem c25733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨6,5,1,4⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux752.mp p).1)

private theorem c25735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 751 → ¬ v t A B 752 → ¬ v t A B 22 → False := by
  intro p n0 n1 nb
  rcases (aux750.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 21 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux752.mpr hp)
  · exact n0 (aux751.mpr hq)

private theorem c25736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 20 → ¬ v t A B 24 → ¬ v t A B 21 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 19 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 23 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 20 → ¬ v t A B 24 → ¬ v t A B 17 → ¬ v t A B 753 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 19 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 23 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux753.mpr h3)

private theorem c25739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 2, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux753.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux753.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux753.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨1,5,6,4⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux754.mp p).1)

private theorem c25749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.armFace ⟨1,5,6,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux755.mp p).1)

private theorem c25751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 754 → ¬ v t A B 755 → ¬ v t A B 107 → False := by
  intro p n0 n1 nb
  rcases (aux753.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux754.mpr hp)
  · exact n1 (aux755.mpr hq)

private theorem c25752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 20 → ¬ v t A B 21 → ¬ v t A B 22 → ¬ v t A B 756 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,1,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 19 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 20 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face ⟨6,4,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 21 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux756.mpr h3)

private theorem c25756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux756.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux756.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c25767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 110 → ¬ v t A B 114 → ¬ v t A B 111 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 19 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 23 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 110 → ¬ v t A B 114 → ¬ v t A B 107 → ¬ v t A B 759 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 19 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 23 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux759.mpr h3)

private theorem c25770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 154 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 2, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux759.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 2, 0, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux759.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux759.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux759.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 2, 0, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux759.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux759.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c25783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 110 → ¬ v t A B 111 → ¬ v t A B 112 → ¬ v t A B 762 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,1,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 19 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 20 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face ⟨6,4,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 21 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux762.mpr h3)

private theorem c25784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.paint ⟨6,4,1,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux762.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 27 → ¬ v t A B 73 → ¬ v t A B 28 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,6⟩) h (by decide) (by decide)
    ((litPat false 26 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 72 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 27 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 27 → ¬ v t A B 73 → ¬ v t A B 17 → ¬ v t A B 765 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 26 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 72 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux765.mpr h3)

private theorem c25800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.paint ⟨0,2,6,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux765.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux765.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux765.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux765.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux766.mp p).1)

private theorem c25811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux767.mp p).1)

private theorem c25813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 766 → ¬ v t A B 767 → ¬ v t A B 107 → False := by
  intro p n0 n1 nb
  rcases (aux765.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux766.mpr hp)
  · exact n1 (aux767.mpr hq)

private theorem c25814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 27 → ¬ v t A B 28 → ¬ v t A B 57 → ¬ v t A B 768 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,0,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 26 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 27 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face ⟨6,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 56 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux768.mpr h3)

private theorem c25817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat false 79 [0, 1, 2, 3, 4, 1, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux768.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat false 75 [0, 1, 2, 3, 1, 4, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux768.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c25821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 3, 1, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux768.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c25822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux768.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c25829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 117 → ¬ v t A B 163 → ¬ v t A B 118 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 26 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 72 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 27 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 117 → ¬ v t A B 163 → ¬ v t A B 107 → ¬ v t A B 771 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 26 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 72 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux771.mpr h3)

private theorem c25832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux771.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux771.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux771.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 117 → ¬ v t A B 118 → ¬ v t A B 147 → ¬ v t A B 774 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,0,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 26 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 27 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face ⟨6,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 56 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux774.mpr h3)

private theorem c25848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 170 → False := by
  intro p deny
  exact deny ((litPat true 79 [0, 1, 2, 3, 4, 1, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux774.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 2, 3, 1, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux774.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c25860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 42 → ¬ v t A B 72 → ¬ v t A B 43 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,6⟩) h (by decide) (by decide)
    ((litPat false 41 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 71 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 42 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 42 → ¬ v t A B 72 → ¬ v t A B 17 → ¬ v t A B 777 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,6,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 41 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 71 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux777.mpr h3)

private theorem c25862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.paint ⟨0,3,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux777.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux777.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux777.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,3,6,2⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux778.mp p).1)

private theorem c25873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,3,6,2⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux779.mp p).1)

private theorem c25875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 778 → ¬ v t A B 779 → ¬ v t A B 107 → False := by
  intro p n0 n1 nb
  rcases (aux777.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux778.mpr hp)
  · exact n1 (aux779.mpr hq)

private theorem c25876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 42 → ¬ v t A B 43 → ¬ v t A B 57 → ¬ v t A B 780 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 41 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 42 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face ⟨6,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 56 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux780.mpr h3)

private theorem c25879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux780.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux780.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c25883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 2, 0, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux780.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c25884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux780.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c25891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 132 → ¬ v t A B 162 → ¬ v t A B 133 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 41 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 71 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 42 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 132 → ¬ v t A B 162 → ¬ v t A B 107 → ¬ v t A B 783 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,6,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 41 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 71 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux783.mpr h3)

private theorem c25893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.paint ⟨0,3,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux783.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux783.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux783.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,3,6,2⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux784.mp p).1)

private theorem c25904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,3,6,2⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux785.mp p).1)

private theorem c25906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 784 → ¬ v t A B 785 → ¬ v t A B 17 → False := by
  intro p n0 n1 nb
  rcases (aux783.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 16 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux784.mpr hp)
  · exact n1 (aux785.mpr hq)

private theorem c25907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 132 → ¬ v t A B 133 → ¬ v t A B 147 → ¬ v t A B 786 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 41 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 42 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face ⟨6,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 56 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux786.mpr h3)

private theorem c25910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux786.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 2, 0, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux786.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c25922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 17 → ¬ v t A B 21 → ¬ v t A B 19 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 16 20 18 {0,2,3} {1,4,5} 6 1 4 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c25923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 107 → ¬ v t A B 111 → ¬ v t A B 109 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 16 20 18 {0,2,3} {1,4,5} 6 1 4 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c25924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 17 → ¬ v t A B 43 → ¬ v t A B 28 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 16 42 27 {1,4,5} {0,2,3} 6 0 2 3
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 1, 3] rfl (by decide +kernel))

private theorem c25925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 107 → ¬ v t A B 133 → ¬ v t A B 118 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 16 42 27 {1,4,5} {0,2,3} 6 0 2 3
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 1, 3] rfl (by decide +kernel))

private theorem c25930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 789 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := (aux789.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux796.mp p).1
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := ((aux796.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 42 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 28 → False := by
  intro p deny
  have mem := ((aux796.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 27 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux797.mp p).1
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {0,2,3} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := ((aux797.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 42 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 28 → False := by
  intro p deny
  have mem := ((aux797.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 27 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 17 → ¬ v t A B 789 → ¬ v t A B 796 → ¬ v t A B 797 → ¬ v t A B 23 → False := by
  intro p na789 na796 na797 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 16 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth false 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112468 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na789 (aux789.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na796 (aux796.mpr hand)
    · exact na797 (aux797.mpr hand)

private theorem c25975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 17 → ¬ v t A B 789 → ¬ v t A B 796 → ¬ v t A B 797 → ¬ v t A B 21 → False := by
  intro p na789 na796 na797 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 16 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112468 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na789 (aux789.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na796 (aux796.mpr hand)
    · exact na797 (aux797.mpr hand)

private theorem c25977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := (aux798.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 22 → False := by
  intro p deny
  have mem := aux799.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = {4,5,6} by decide] at mem
  exact deny ((litBoth false 21 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 800 → ¬ v t A B 2 → ¬ v t A B 22 → ¬ v t A B 66 → False := by
  intro p
  have hw := (aux800.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 0 = Joint.decode 12 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 12 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 12 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [2, 22, 66] (by decide +kernel) hw

private theorem c25983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := (aux801.mp p).2.1
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 802 → ¬ v t A B 22 → ¬ v t A B 36 → False := by
  intro p
  have hw := (aux802.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 3 = Joint.decode 5 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 5 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [22, 36] (by decide +kernel) hw

private theorem c25991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 133 → False := by
  intro p; exact (aux803.mp p).elim

private theorem c25998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux804.mp p).1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 799 → ¬ v t A B 800 → ¬ v t A B 801 → ¬ v t A B 802 → ¬ v t A B 803 → ¬ v t A B 804 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux798.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux799.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,3} : Finset V), d = 0 ∨ d = 2 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux800.mpr h2)
    · exact n2b (aux801.mpr h2)
    · exact n2c (aux802.mpr h2)
  · exact n3b (aux804.mpr h3)

private theorem c26006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux805.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 57 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux805.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux805.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 27 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 57 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 27 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 107 → ¬ v t A B 798 → ¬ v t A B 805 → ¬ v t A B 806 → ¬ v t A B 113 → False := by
  intro p na798 na805 na806 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 16 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth true 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112468 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na798 (aux798.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na805 (aux805.mpr hand)
    · exact na806 (aux806.mpr hand)

private theorem c26024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := (aux807.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 57 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := (aux814.mp p).1
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 42 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {1,4,5} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux814.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux814.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux814.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → v t A B 42 → ¬ v t A B 26 → False := by
  intro p hd deny
  have htr : triple t A {1,4,5} (({0,2,3} : Finset V).erase 2) {6,2} := by
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide,
        show ({6,2} : Finset V) = {2,6} by decide]
    exact (litTriple false 41 (by decide) [0, 1, 2, 0, 1, 1, 2] rfl {1,4,5} {0,3} {2,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 25 (by decide) [0, 1, 0, 0, 2, 3, 4] rfl {0,2,3} (by unfold matchesSingle; decide +kernel)).mpr ((aux814.mp p).2.2 htr))

private theorem c26060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 28 → False := by
  intro p deny
  have mem := (aux815.mp p).1
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 27 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux815.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux815.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux815.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 17 → ¬ v t A B 807 → ¬ v t A B 814 → ¬ v t A B 815 → ¬ v t A B 58 → False := by
  intro p na807 na814 na815 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 16 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth false 57 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112468 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na807 (aux807.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na814 (aux814.mpr hand)
    · exact na815 (aux815.mpr hand)

private theorem c26071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 816 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := (aux816.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 57 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux823.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := ((aux823.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux824.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := ((aux824.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 107 → ¬ v t A B 816 → ¬ v t A B 823 → ¬ v t A B 824 → ¬ v t A B 148 → False := by
  intro p na816 na823 na824 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 16 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth true 57 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112468 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na816 (aux816.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na823 (aux823.mpr hand)
    · exact na824 (aux824.mpr hand)

private theorem c26117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 107 → ¬ v t A B 816 → ¬ v t A B 823 → ¬ v t A B 824 → ¬ v t A B 118 → False := by
  intro p na816 na823 na824 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 16 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth true 27 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112468 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na816 (aux816.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na823 (aux823.mpr hand)
    · exact na824 (aux824.mpr hand)

private theorem c26170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 834 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux834.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 35 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux835.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 35 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := (aux836.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 112 → ¬ v t A B 834 → ¬ v t A B 835 → ¬ v t A B 836 → ¬ v t A B 113 → False := by
  intro p na834 na835 na836 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 21 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth true 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112468 1 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 112468 1 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na836 (aux836.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112468 1 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na834 (aux834.mpr hand)
    · exact na835 (aux835.mpr hand)

private theorem c26212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := (aux843.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 65 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 25 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 24 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {4,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 67 → False := by
  intro p deny
  have mem := ((aux843.mp p).2.1 6 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide,
      show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 66 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 22 → ¬ v t A B 843 → ¬ v t A B 66 → False := by
  intro p na843 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 21 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth false 65 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112468 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na843 (aux843.mpr hand)

private theorem c26221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 22 → ¬ v t A B 843 → ¬ v t A B 51 → False := by
  intro p na843 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 21 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth false 50 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112468 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na843 (aux843.mpr hand)

private theorem c26222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 22 → ¬ v t A B 843 → ¬ v t A B 36 → False := by
  intro p na843 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 21 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth false 35 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112468 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na843 (aux843.mpr hand)

private theorem c26223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := (aux844.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 65 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux844.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 24 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 114 → False := by
  intro p deny
  have mem := ((aux844.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {4,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux844.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux844.mp p).2.1 6 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide,
      show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 112 → ¬ v t A B 844 → ¬ v t A B 156 → False := by
  intro p na844 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 21 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth true 65 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112468 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na844 (aux844.mpr hand)

private theorem c26232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 112 → ¬ v t A B 844 → ¬ v t A B 141 → False := by
  intro p na844 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 21 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth true 50 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112468 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na844 (aux844.mpr hand)

private theorem c26233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 112 → ¬ v t A B 844 → ¬ v t A B 126 → False := by
  intro p na844 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 21 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth true 35 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112468 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112468 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na844 (aux844.mpr hand)

private theorem c26328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := (aux863.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux863.mp p).2.1 2 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := ((aux863.mp p).2.1 3 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
  exact deny ((litBoth false 71 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux863.mp p).2.1 6 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
  exact deny ((litBoth false 57 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 67 → False := by
  intro p deny
  have mem := ((aux863.mp p).2.1 6 (by decide)).1
  rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide,
      show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 66 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 57 → ¬ v t A B 863 → ¬ v t A B 65 → False := by
  intro p na863 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 56 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth false 64 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112468 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na863 (aux863.mpr hand)

private theorem c26337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 57 → ¬ v t A B 863 → ¬ v t A B 62 → False := by
  intro p na863 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 56 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth false 61 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112468 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na863 (aux863.mpr hand)

private theorem c26338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 57 → ¬ v t A B 863 → ¬ v t A B 59 → False := by
  intro p na863 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 56 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth false 58 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112468 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na863 (aux863.mpr hand)

private theorem c26339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := (aux864.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux864.mp p).2.1 2 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
  exact deny ((litBoth true 72 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := ((aux864.mp p).2.1 3 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux864.mp p).2.1 6 (by decide)).2
  rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
  exact deny ((litBoth true 57 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux864.mp p).2.1 6 (by decide)).1
  rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide,
      show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 147 → ¬ v t A B 864 → ¬ v t A B 155 → False := by
  intro p na864 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 56 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth true 64 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112468 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na864 (aux864.mpr hand)

private theorem c26348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 147 → ¬ v t A B 864 → ¬ v t A B 152 → False := by
  intro p na864 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 56 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth true 61 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112468 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na864 (aux864.mpr hand)

private theorem c26349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112468) : v t A B 147 → ¬ v t A B 864 → ¬ v t A B 149 → False := by
  intro p na864 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 56 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth true 58 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112468 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112468 0 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na864 (aux864.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112468 i j = true) : False := by
  have agree : Realizes G t 112468 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112468 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R112468.unsat (v t A B) (show R112468.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 3 (by decide), no 16 (by decide)⟩, ⟨no 17 (by decide), no 18 (by decide)⟩⟩, ⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 22 (by decide)⟩⟩⟩, ⟨⟨⟨no 23 (by decide), no 24 (by decide)⟩, ⟨no 25 (by decide), no 26 (by decide)⟩⟩, ⟨⟨no 27 (by decide), no 28 (by decide)⟩, ⟨no 31 (by decide), no 32 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 33 (by decide), no 34 (by decide)⟩, ⟨no 35 (by decide), no 36 (by decide)⟩⟩, ⟨⟨no 38 (by decide), no 41 (by decide)⟩, ⟨no 42 (by decide), no 43 (by decide)⟩⟩⟩, ⟨⟨⟨no 46 (by decide), no 47 (by decide)⟩, ⟨no 48 (by decide), no 49 (by decide)⟩⟩, ⟨⟨no 50 (by decide), no 51 (by decide)⟩, ⟨no 56 (by decide), no 57 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 58 (by decide), no 61 (by decide)⟩, ⟨no 62 (by decide), no 63 (by decide)⟩⟩, ⟨⟨no 64 (by decide), no 65 (by decide)⟩, ⟨no 66 (by decide), no 67 (by decide)⟩⟩⟩, ⟨⟨⟨no 71 (by decide), no 72 (by decide)⟩, ⟨no 74 (by decide), no 75 (by decide)⟩⟩, ⟨⟨no 78 (by decide), no 79 (by decide)⟩, ⟨c354 h, row424 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row426 h.agree (rest t A B), row427 h.agree (rest t A B)⟩, ⟨row429 h.agree (rest t A B), row436 h.agree (rest t A B)⟩⟩, ⟨⟨row451 h.agree (rest t A B), row454 h.agree (rest t A B)⟩, ⟨row455 h.agree (rest t A B), row507 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row508 h.agree (rest t A B), row512 h.agree (rest t A B)⟩, ⟨row513 h.agree (rest t A B), row515 h.agree (rest t A B)⟩⟩, ⟨⟨row516 h.agree (rest t A B), row519 h.agree (rest t A B)⟩, ⟨row522 h.agree (rest t A B), row559 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row560 h.agree (rest t A B), row646 h.agree (rest t A B)⟩, ⟨row647 h.agree (rest t A B), row648 h.agree (rest t A B)⟩⟩, ⟨⟨row649 h.agree (rest t A B), row726 h.agree (rest t A B)⟩, ⟨row727 h.agree (rest t A B), row728 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row729 h.agree (rest t A B), row732 h.agree (rest t A B)⟩, ⟨row814 h.agree (rest t A B), row815 h.agree (rest t A B)⟩⟩, ⟨⟨row816 h.agree (rest t A B), row894 h.agree (rest t A B)⟩, ⟨row895 h.agree (rest t A B), row900 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row901 h.agree (rest t A B), row976 h.agree (rest t A B)⟩, ⟨row977 h.agree (rest t A B), row979 h.agree (rest t A B)⟩⟩, ⟨⟨row980 h.agree (rest t A B), row981 h.agree (rest t A B)⟩, ⟨row997 h.agree (rest t A B), row1001 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1002 h.agree (rest t A B), row1074 h.agree (rest t A B)⟩, ⟨row1075 h.agree (rest t A B), row1076 h.agree (rest t A B)⟩⟩, ⟨⟨row1077 h.agree (rest t A B), row1126 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1127 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1129 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1134 h.agree (rest t A B), row1135 h.agree (rest t A B)⟩, ⟨row1138 h.agree (rest t A B), row1200 h.agree (rest t A B)⟩⟩, ⟨⟨row1201 h.agree (rest t A B), row1203 h.agree (rest t A B)⟩, ⟨row1205 h.agree (rest t A B), row1217 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1282 h.agree (rest t A B), row1283 h.agree (rest t A B)⟩, ⟨row1384 h.agree (rest t A B), row1385 h.agree (rest t A B)⟩⟩, ⟨⟨row1386 h.agree (rest t A B), row1387 h.agree (rest t A B)⟩, ⟨row1465 h.agree (rest t A B), row1466 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1467 h.agree (rest t A B), row1468 h.agree (rest t A B)⟩, ⟨row1494 h.agree (rest t A B), row1495 h.agree (rest t A B)⟩⟩, ⟨⟨row1569 h.agree (rest t A B), row1576 h.agree (rest t A B)⟩, ⟨row1577 h.agree (rest t A B), row1587 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1705 h.agree (rest t A B), row1716 h.agree (rest t A B)⟩, ⟨row1717 h.agree (rest t A B), row1718 h.agree (rest t A B)⟩⟩, ⟨⟨row1719 h.agree (rest t A B), row1733 h.agree (rest t A B)⟩, ⟨row1802 h.agree (rest t A B), row1803 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1808 h.agree (rest t A B), row1809 h.agree (rest t A B)⟩, ⟨row1884 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1885 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1886 h.agree (rest t A B), row1887 h.agree (rest t A B)⟩, ⟨row1892 h.agree (rest t A B), row1893 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1896 h.agree (rest t A B), row1958 h.agree (rest t A B)⟩, ⟨row1959 h.agree (rest t A B), row1960 h.agree (rest t A B)⟩⟩, ⟨⟨row1963 h.agree (rest t A B), row1972 h.agree (rest t A B)⟩, ⟨row1973 h.agree (rest t A B), row2040 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2041 h.agree (rest t A B), row2059 h.agree (rest t A B)⟩, ⟨row2142 h.agree (rest t A B), row2143 h.agree (rest t A B)⟩⟩, ⟨⟨row2144 h.agree (rest t A B), row2145 h.agree (rest t A B)⟩, ⟨row2222 h.agree (rest t A B), row2223 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2224 h.agree (rest t A B), row2225 h.agree (rest t A B)⟩, ⟨row2226 h.agree (rest t A B), row2252 h.agree (rest t A B)⟩⟩, ⟨⟨row2253 h.agree (rest t A B), row2329 h.agree (rest t A B)⟩, ⟨row2334 h.agree (rest t A B), row2335 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2377 h.agree (rest t A B), row2474 h.agree (rest t A B)⟩, ⟨row2475 h.agree (rest t A B), row2476 h.agree (rest t A B)⟩⟩, ⟨⟨row2477 h.agree (rest t A B), row2488 h.agree (rest t A B)⟩, ⟨row2489 h.agree (rest t A B), row2560 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2561 h.agree (rest t A B), row2562 h.agree (rest t A B)⟩, ⟨row2563 h.agree (rest t A B), row2566 h.agree (rest t A B)⟩⟩, ⟨⟨row2567 h.agree (rest t A B), row2642 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2643 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4128 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4129 h.agree (rest t A B), row4134 h.agree (rest t A B)⟩, ⟨row4135 h.agree (rest t A B), row4200 h.agree (rest t A B)⟩⟩, ⟨⟨row4201 h.agree (rest t A B), row4204 h.agree (rest t A B)⟩, ⟨row4205 h.agree (rest t A B), row4282 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4283 h.agree (rest t A B), row4294 h.agree (rest t A B)⟩, ⟨row4302 h.agree (rest t A B), row4384 h.agree (rest t A B)⟩⟩, ⟨⟨row4385 h.agree (rest t A B), row4386 h.agree (rest t A B)⟩, ⟨row4387 h.agree (rest t A B), row4465 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4468 h.agree (rest t A B), row4478 h.agree (rest t A B)⟩, ⟨row4494 h.agree (rest t A B), row4495 h.agree (rest t A B)⟩⟩, ⟨⟨row4576 h.agree (rest t A B), row4577 h.agree (rest t A B)⟩, ⟨row4586 h.agree (rest t A B), row4588 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4620 h.agree (rest t A B), row4716 h.agree (rest t A B)⟩, ⟨row4717 h.agree (rest t A B), row4718 h.agree (rest t A B)⟩⟩, ⟨⟨row4719 h.agree (rest t A B), row4802 h.agree (rest t A B)⟩, ⟨row4803 h.agree (rest t A B), row4808 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4809 h.agree (rest t A B), row4884 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4885 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4886 h.agree (rest t A B)⟩⟩, ⟨⟨row4887 h.agree (rest t A B), row4892 h.agree (rest t A B)⟩, ⟨row4958 h.agree (rest t A B), row4962 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4963 h.agree (rest t A B), row5040 h.agree (rest t A B)⟩, ⟨row5041 h.agree (rest t A B), row5058 h.agree (rest t A B)⟩⟩, ⟨⟨row5142 h.agree (rest t A B), row5143 h.agree (rest t A B)⟩, ⟨row5144 h.agree (rest t A B), row5145 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5164 h.agree (rest t A B), row5222 h.agree (rest t A B)⟩, ⟨row5223 h.agree (rest t A B), row5224 h.agree (rest t A B)⟩⟩, ⟨⟨row5236 h.agree (rest t A B), row5252 h.agree (rest t A B)⟩, ⟨row5334 h.agree (rest t A B), row5335 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5346 h.agree (rest t A B), row5376 h.agree (rest t A B)⟩, ⟨row5474 h.agree (rest t A B), row5475 h.agree (rest t A B)⟩⟩, ⟨⟨row5476 h.agree (rest t A B), row5477 h.agree (rest t A B)⟩, ⟨row5560 h.agree (rest t A B), row5561 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5563 h.agree (rest t A B), row5566 h.agree (rest t A B)⟩, ⟨row5642 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5643 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row7128 h.agree (rest t A B), row7129 h.agree (rest t A B)⟩, ⟨row7130 h.agree (rest t A B), row7132 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7133 h.agree (rest t A B), row7158 h.agree (rest t A B)⟩, ⟨row7210 h.agree (rest t A B), row7211 h.agree (rest t A B)⟩⟩, ⟨⟨row7212 h.agree (rest t A B), row7213 h.agree (rest t A B)⟩, ⟨row7268 h.agree (rest t A B), row7269 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row7282 h.agree (rest t A B), row7348 h.agree (rest t A B)⟩, ⟨row7349 h.agree (rest t A B), row7364 h.agree (rest t A B)⟩⟩, ⟨⟨row7436 h.agree (rest t A B), row7437 h.agree (rest t A B)⟩, ⟨row7450 h.agree (rest t A B), row7516 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7517 h.agree (rest t A B), row7532 h.agree (rest t A B)⟩, ⟨row7598 h.agree (rest t A B), row7599 h.agree (rest t A B)⟩⟩, ⟨⟨row7600 h.agree (rest t A B), row7617 h.agree (rest t A B)⟩, ⟨row7630 h.agree (rest t A B), row7634 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7635 h.agree (rest t A B), row7706 h.agree (rest t A B)⟩, ⟨row7707 h.agree (rest t A B), row7709 h.agree (rest t A B)⟩⟩, ⟨⟨row7710 h.agree (rest t A B), row7712 h.agree (rest t A B)⟩, ⟨row7744 h.agree (rest t A B), row7830 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row7831 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7832 h.agree (rest t A B)⟩, ⟨row7910 h.agree (rest t A B), row7988 h.agree (rest t A B)⟩⟩, ⟨⟨row8074 h.agree (rest t A B), row8170 h.agree (rest t A B)⟩, ⟨row8256 h.agree (rest t A B), row8392 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8498 h.agree (rest t A B), row8560 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9316 h.agree (rest t A B), row9374 h.agree (rest t A B)⟩⟩, ⟨⟨row9470 h.agree (rest t A B), row9556 h.agree (rest t A B)⟩, ⟨row9652 h.agree (rest t A B), row9738 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9826 h.agree (rest t A B), row9982 h.agree (rest t A B)⟩, ⟨row10044 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11554 h.agree (rest t A B)⟩⟩, ⟨⟨row11555 h.agree (rest t A B), row11556 h.agree (rest t A B)⟩, ⟨row11557 h.agree (rest t A B), row11558 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11625 h.agree (rest t A B), row11626 h.agree (rest t A B)⟩, ⟨row11627 h.agree (rest t A B), row11629 h.agree (rest t A B)⟩⟩, ⟨⟨row11630 h.agree (rest t A B), row11632 h.agree (rest t A B)⟩, ⟨row11652 h.agree (rest t A B), row11714 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11715 h.agree (rest t A B), row11716 h.agree (rest t A B)⟩, ⟨row11717 h.agree (rest t A B), row11740 h.agree (rest t A B)⟩⟩, ⟨⟨row11800 h.agree (rest t A B), row11801 h.agree (rest t A B)⟩, ⟨row11802 h.agree (rest t A B), row11803 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row11804 h.agree (rest t A B), row11805 h.agree (rest t A B)⟩, ⟨row11870 h.agree (rest t A B), row11871 h.agree (rest t A B)⟩⟩, ⟨⟨row11872 h.agree (rest t A B), row11874 h.agree (rest t A B)⟩, ⟨row11882 h.agree (rest t A B), row11883 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11896 h.agree (rest t A B), row11897 h.agree (rest t A B)⟩, ⟨row11904 h.agree (rest t A B), row11966 h.agree (rest t A B)⟩⟩, ⟨⟨row11967 h.agree (rest t A B), row11968 h.agree (rest t A B)⟩, ⟨row11969 h.agree (rest t A B), row11970 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11971 h.agree (rest t A B), row11972 h.agree (rest t A B)⟩, ⟨row11973 h.agree (rest t A B), row11978 h.agree (rest t A B)⟩⟩, ⟨⟨row11979 h.agree (rest t A B), row11992 h.agree (rest t A B)⟩, ⟨row12000 h.agree (rest t A B), row12002 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12003 h.agree (rest t A B), row12058 h.agree (rest t A B)⟩, ⟨row12059 h.agree (rest t A B), row12060 h.agree (rest t A B)⟩⟩, ⟨⟨row12061 h.agree (rest t A B), row12062 h.agree (rest t A B)⟩, ⟨row12079 h.agree (rest t A B), row12081 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12086 h.agree (rest t A B), row12162 h.agree (rest t A B)⟩, ⟨row12163 h.agree (rest t A B), row12164 h.agree (rest t A B)⟩⟩, ⟨⟨row12165 h.agree (rest t A B), row12168 h.agree (rest t A B)⟩, ⟨row12169 h.agree (rest t A B), row12236 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row12237 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12238 h.agree (rest t A B)⟩, ⟨row12239 h.agree (rest t A B), row12240 h.agree (rest t A B)⟩⟩, ⟨⟨row12241 h.agree (rest t A B), row12245 h.agree (rest t A B)⟩, ⟨row12247 h.agree (rest t A B), row12308 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12309 h.agree (rest t A B), row12310 h.agree (rest t A B)⟩, ⟨row12311 h.agree (rest t A B), row12312 h.agree (rest t A B)⟩⟩, ⟨⟨row12314 h.agree (rest t A B), row12316 h.agree (rest t A B)⟩, ⟨row12324 h.agree (rest t A B), row12327 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12332 h.agree (rest t A B), row12398 h.agree (rest t A B)⟩, ⟨row12399 h.agree (rest t A B), row12400 h.agree (rest t A B)⟩⟩, ⟨⟨row12401 h.agree (rest t A B), row12484 h.agree (rest t A B)⟩, ⟨row12485 h.agree (rest t A B), row12486 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row12487 h.agree (rest t A B), row12488 h.agree (rest t A B)⟩, ⟨row12489 h.agree (rest t A B), row12554 h.agree (rest t A B)⟩⟩, ⟨⟨row12555 h.agree (rest t A B), row12556 h.agree (rest t A B)⟩, ⟨row12557 h.agree (rest t A B), row12566 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12567 h.agree (rest t A B), row12580 h.agree (rest t A B)⟩, ⟨row12581 h.agree (rest t A B), row12588 h.agree (rest t A B)⟩⟩, ⟨⟨row12596 h.agree (rest t A B), row12650 h.agree (rest t A B)⟩, ⟨row12651 h.agree (rest t A B), row12652 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12653 h.agree (rest t A B), row12654 h.agree (rest t A B)⟩, ⟨row12655 h.agree (rest t A B), row12656 h.agree (rest t A B)⟩⟩, ⟨⟨row12657 h.agree (rest t A B), row12662 h.agree (rest t A B)⟩, ⟨row12668 h.agree (rest t A B), row12684 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12686 h.agree (rest t A B), row12687 h.agree (rest t A B)⟩, ⟨row12742 h.agree (rest t A B), row12743 h.agree (rest t A B)⟩⟩, ⟨⟨row12744 h.agree (rest t A B), row12745 h.agree (rest t A B)⟩, ⟨row12746 h.agree (rest t A B), row12747 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12760 h.agree (rest t A B), row12761 h.agree (rest t A B)⟩, ⟨row12763 h.agree (rest t A B), row12764 h.agree (rest t A B)⟩⟩, ⟨⟨row12846 h.agree (rest t A B), row12847 h.agree (rest t A B)⟩, ⟨row12848 h.agree (rest t A B), row12849 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12852 h.agree (rest t A B), row12853 h.agree (rest t A B)⟩, ⟨row12920 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12921 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12923 h.agree (rest t A B), row12924 h.agree (rest t A B)⟩, ⟨row12930 h.agree (rest t A B), row12941 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13018 h.agree (rest t A B), row13019 h.agree (rest t A B)⟩, ⟨row13076 h.agree (rest t A B), row13077 h.agree (rest t A B)⟩⟩, ⟨⟨row13134 h.agree (rest t A B), row13135 h.agree (rest t A B)⟩, ⟨row13136 h.agree (rest t A B), row13137 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13211 h.agree (rest t A B), row13242 h.agree (rest t A B)⟩, ⟨row13252 h.agree (rest t A B), row13253 h.agree (rest t A B)⟩⟩, ⟨⟨row13328 h.agree (rest t A B), row13329 h.agree (rest t A B)⟩, ⟨row13421 h.agree (rest t A B), row13422 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13423 h.agree (rest t A B), row13508 h.agree (rest t A B)⟩, ⟨row13509 h.agree (rest t A B), row13512 h.agree (rest t A B)⟩⟩, ⟨⟨row13513 h.agree (rest t A B), row13553 h.agree (rest t A B)⟩, ⟨row13592 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13593 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row13594 h.agree (rest t A B), row13595 h.agree (rest t A B)⟩, ⟨row13596 h.agree (rest t A B), row13602 h.agree (rest t A B)⟩⟩, ⟨⟨row13664 h.agree (rest t A B), row13666 h.agree (rest t A B)⟩, ⟨row13667 h.agree (rest t A B), row13744 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13746 h.agree (rest t A B), row13747 h.agree (rest t A B)⟩, ⟨row13824 h.agree (rest t A B), row13825 h.agree (rest t A B)⟩⟩, ⟨⟨row13826 h.agree (rest t A B), row13830 h.agree (rest t A B)⟩, ⟨row13836 h.agree (rest t A B), row13842 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13850 h.agree (rest t A B), row13916 h.agree (rest t A B)⟩, ⟨row13928 h.agree (rest t A B), row13943 h.agree (rest t A B)⟩⟩, ⟨⟨row13992 h.agree (rest t A B), row13994 h.agree (rest t A B)⟩, ⟨row13995 h.agree (rest t A B), row14034 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14084 h.agree (rest t A B), row14086 h.agree (rest t A B)⟩, ⟨row14087 h.agree (rest t A B), row14088 h.agree (rest t A B)⟩⟩, ⟨⟨row14171 h.agree (rest t A B), row14172 h.agree (rest t A B)⟩, ⟨row14176 h.agree (rest t A B), row14198 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14292 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14293 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14294 h.agree (rest t A B), row14295 h.agree (rest t A B)⟩⟩, ⟨⟨row14296 h.agree (rest t A B), row14297 h.agree (rest t A B)⟩, ⟨row14302 h.agree (rest t A B), row14303 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14364 h.agree (rest t A B), row14365 h.agree (rest t A B)⟩, ⟨row14366 h.agree (rest t A B), row14367 h.agree (rest t A B)⟩⟩, ⟨⟨row14370 h.agree (rest t A B), row14371 h.agree (rest t A B)⟩, ⟨row14438 h.agree (rest t A B), row14439 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14440 h.agree (rest t A B), row14441 h.agree (rest t A B)⟩, ⟨row14464 h.agree (rest t A B), row14465 h.agree (rest t A B)⟩⟩, ⟨⟨row14526 h.agree (rest t A B), row14527 h.agree (rest t A B)⟩, ⟨row14529 h.agree (rest t A B), row14536 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row14537 h.agree (rest t A B), row14616 h.agree (rest t A B)⟩, ⟨row14617 h.agree (rest t A B), row14621 h.agree (rest t A B)⟩⟩, ⟨⟨row14628 h.agree (rest t A B), row14712 h.agree (rest t A B)⟩, ⟨row14713 h.agree (rest t A B), row14715 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14720 h.agree (rest t A B), row14721 h.agree (rest t A B)⟩, ⟨row14783 h.agree (rest t A B), row14784 h.agree (rest t A B)⟩⟩, ⟨⟨row14786 h.agree (rest t A B), row14801 h.agree (rest t A B)⟩, ⟨row14814 h.agree (rest t A B), row14815 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14886 h.agree (rest t A B), row14887 h.agree (rest t A B)⟩, ⟨row14889 h.agree (rest t A B), row14898 h.agree (rest t A B)⟩⟩, ⟨⟨row14899 h.agree (rest t A B), row14921 h.agree (rest t A B)⟩, ⟨row14976 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14977 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row14979 h.agree (rest t A B), row15045 h.agree (rest t A B)⟩, ⟨row15127 h.agree (rest t A B), row15219 h.agree (rest t A B)⟩⟩, ⟨⟨row15305 h.agree (rest t A B), row15375 h.agree (rest t A B)⟩, ⟨row15465 h.agree (rest t A B), row15603 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15683 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15685 h.agree (rest t A B)⟩, ⟨row15686 h.agree (rest t A B), row15687 h.agree (rest t A B)⟩⟩, ⟨⟨row15697 h.agree (rest t A B), row15749 h.agree (rest t A B)⟩, ⟨row15761 h.agree (rest t A B), row15774 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15775 h.agree (rest t A B), row15841 h.agree (rest t A B)⟩, ⟨row15842 h.agree (rest t A B), row15843 h.agree (rest t A B)⟩⟩, ⟨⟨row15925 h.agree (rest t A B), row15932 h.agree (rest t A B)⟩, ⟨row16006 h.agree (rest t A B), row16007 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16011 h.agree (rest t A B), row16082 h.agree (rest t A B)⟩, ⟨row16083 h.agree (rest t A B), row16099 h.agree (rest t A B)⟩⟩, ⟨⟨row16203 h.agree (rest t A B), row16205 h.agree (rest t A B)⟩, ⟨row16214 h.agree (rest t A B), row16215 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16308 h.agree (rest t A B), row16309 h.agree (rest t A B)⟩, ⟨row16388 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16389 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16391 h.agree (rest t A B), row16392 h.agree (rest t A B)⟩, ⟨row16393 h.agree (rest t A B), row16456 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16457 h.agree (rest t A B), row16539 h.agree (rest t A B)⟩, ⟨row16540 h.agree (rest t A B), row16541 h.agree (rest t A B)⟩⟩, ⟨⟨row16630 h.agree (rest t A B), row16631 h.agree (rest t A B)⟩, ⟨row16633 h.agree (rest t A B), row16708 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16709 h.agree (rest t A B), row16717 h.agree (rest t A B)⟩, ⟨row16786 h.agree (rest t A B), row16787 h.agree (rest t A B)⟩⟩, ⟨⟨row16877 h.agree (rest t A B), row16879 h.agree (rest t A B)⟩, ⟨row16894 h.agree (rest t A B), row17010 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17013 h.agree (rest t A B), row17014 h.agree (rest t A B)⟩, ⟨row17015 h.agree (rest t A B), row17094 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17095 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17097 h.agree (rest t A B)⟩, ⟨row17098 h.agree (rest t A B), row17099 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17160 h.agree (rest t A B), row17161 h.agree (rest t A B)⟩, ⟨row17179 h.agree (rest t A B), row17253 h.agree (rest t A B)⟩⟩, ⟨⟨row17254 h.agree (rest t A B), row17255 h.agree (rest t A B)⟩, ⟨row17336 h.agree (rest t A B), row17337 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17416 h.agree (rest t A B), row17417 h.agree (rest t A B)⟩, ⟨row17437 h.agree (rest t A B), row17493 h.agree (rest t A B)⟩⟩, ⟨⟨row17494 h.agree (rest t A B), row17495 h.agree (rest t A B)⟩, ⟨row17615 h.agree (rest t A B), row17617 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17619 h.agree (rest t A B), row17626 h.agree (rest t A B)⟩, ⟨row17627 h.agree (rest t A B), row17641 h.agree (rest t A B)⟩⟩, ⟨⟨row17717 h.agree (rest t A B), row17718 h.agree (rest t A B)⟩, ⟨row17720 h.agree (rest t A B), row17721 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17800 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17801 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18548 h.agree (rest t A B), row18549 h.agree (rest t A B)⟩⟩, ⟨⟨row18550 h.agree (rest t A B), row18551 h.agree (rest t A B)⟩, ⟨row18618 h.agree (rest t A B), row18619 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18620 h.agree (rest t A B), row18621 h.agree (rest t A B)⟩, ⟨row18624 h.agree (rest t A B), row18625 h.agree (rest t A B)⟩⟩, ⟨⟨row18692 h.agree (rest t A B), row18693 h.agree (rest t A B)⟩, ⟨row18694 h.agree (rest t A B), row18695 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row18780 h.agree (rest t A B), row18781 h.agree (rest t A B)⟩, ⟨row18792 h.agree (rest t A B), row18870 h.agree (rest t A B)⟩⟩, ⟨⟨row18871 h.agree (rest t A B), row18966 h.agree (rest t A B)⟩, ⟨row18967 h.agree (rest t A B), row18968 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18969 h.agree (rest t A B), row18974 h.agree (rest t A B)⟩, ⟨row18975 h.agree (rest t A B), row19037 h.agree (rest t A B)⟩⟩, ⟨⟨row19038 h.agree (rest t A B), row19054 h.agree (rest t A B)⟩, ⟨row19068 h.agree (rest t A B), row19140 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19143 h.agree (rest t A B), row19144 h.agree (rest t A B)⟩, ⟨row19146 h.agree (rest t A B), row19230 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19231 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19233 h.agree (rest t A B)⟩, ⟨row19299 h.agree (rest t A B), row19409 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19475 h.agree (rest t A B), row19559 h.agree (rest t A B)⟩, ⟨row19649 h.agree (rest t A B), row19719 h.agree (rest t A B)⟩⟩, ⟨⟨row19721 h.agree (rest t A B), row19725 h.agree (rest t A B)⟩, ⟨row19855 h.agree (rest t A B), row19937 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19940 h.agree (rest t A B), row20028 h.agree (rest t A B)⟩, ⟨row20096 h.agree (rest t A B), row20178 h.agree (rest t A B)⟩⟩, ⟨⟨row20260 h.agree (rest t A B), row20336 h.agree (rest t A B)⟩, ⟨row20468 h.agree (rest t A B), row20562 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20642 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20645 h.agree (rest t A B)⟩, ⟨row20646 h.agree (rest t A B), row20708 h.agree (rest t A B)⟩⟩, ⟨⟨row20711 h.agree (rest t A B), row20802 h.agree (rest t A B)⟩, ⟨row20819 h.agree (rest t A B), row20884 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20885 h.agree (rest t A B), row20887 h.agree (rest t A B)⟩, ⟨row20962 h.agree (rest t A B), row20971 h.agree (rest t A B)⟩⟩, ⟨⟨row21040 h.agree (rest t A B), row21059 h.agree (rest t A B)⟩, ⟨row21130 h.agree (rest t A B), row21136 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21137 h.agree (rest t A B), row21149 h.agree (rest t A B)⟩, ⟨row21264 h.agree (rest t A B), row21267 h.agree (rest t A B)⟩⟩, ⟨⟨row21268 h.agree (rest t A B), row21269 h.agree (rest t A B)⟩, ⟨row21348 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21349 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row21352 h.agree (rest t A B), row21414 h.agree (rest t A B)⟩, ⟨row21508 h.agree (rest t A B), row21590 h.agree (rest t A B)⟩⟩, ⟨⟨row21670 h.agree (rest t A B), row21748 h.agree (rest t A B)⟩, ⟨row21880 h.agree (rest t A B), row21972 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22054 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22804 h.agree (rest t A B)⟩, ⟨row22805 h.agree (rest t A B), row22872 h.agree (rest t A B)⟩⟩, ⟨⟨row22873 h.agree (rest t A B), row22874 h.agree (rest t A B)⟩, ⟨row22952 h.agree (rest t A B), row22954 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22955 h.agree (rest t A B), row23034 h.agree (rest t A B)⟩, ⟨row23035 h.agree (rest t A B), row23044 h.agree (rest t A B)⟩⟩, ⟨⟨row23124 h.agree (rest t A B), row23125 h.agree (rest t A B)⟩, ⟨row23136 h.agree (rest t A B), row23200 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23202 h.agree (rest t A B), row23242 h.agree (rest t A B)⟩, ⟨row23243 h.agree (rest t A B), row23292 h.agree (rest t A B)⟩⟩, ⟨⟨row23294 h.agree (rest t A B), row23295 h.agree (rest t A B)⟩, ⟨row23381 h.agree (rest t A B), row23384 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row23402 h.agree (rest t A B), row23500 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23501 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23514 h.agree (rest t A B)⟩⟩, ⟨⟨row23598 h.agree (rest t A B), row23656 h.agree (rest t A B)⟩, ⟨row23716 h.agree (rest t A B), row23792 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23908 h.agree (rest t A B), row24002 h.agree (rest t A B)⟩, ⟨row24090 h.agree (rest t A B), row24092 h.agree (rest t A B)⟩⟩, ⟨⟨row24172 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c25666 h⟩, ⟨c25668 h, c25670 h⟩⟩⟩⟩, ⟨⟨⟨⟨c25672 h, c25674 h⟩, ⟨c25675 h, c25686 h⟩⟩, ⟨⟨c25688 h, c25689⟩, ⟨c25690 h, c25700⟩⟩⟩, ⟨⟨⟨c25702, c25704⟩, ⟨c25705 h, c25706 h⟩⟩, ⟨⟨c25716, c25718⟩, ⟨c25720, c25721 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c25731, c25733⟩, ⟨c25735, c25736 h⟩⟩, ⟨⟨c25737 h, c25739⟩, ⟨c25741, c25743⟩⟩⟩, ⟨⟨⟨c25747, c25749⟩, ⟨c25751, c25752 h⟩⟩, ⟨⟨c25756, c25760⟩, ⟨c25767 h, c25768 h⟩⟩⟩⟩, ⟨⟨⟨⟨c25770, c25771⟩, ⟨c25772, c25774⟩⟩, ⟨⟨c25775, c25776⟩, ⟨c25783 h, c25784⟩⟩⟩, ⟨⟨⟨c25798 h, c25799 h⟩, ⟨c25800, c25801⟩⟩, ⟨⟨c25802, c25805⟩, ⟨c25809, c25811⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25813, c25814 h⟩, ⟨c25817, c25818⟩⟩, ⟨⟨c25821, c25822⟩, ⟨c25829 h, c25830 h⟩⟩⟩, ⟨⟨⟨c25832, c25833⟩, ⟨c25836, c25845 h⟩⟩, ⟨⟨c25848, c25852⟩, ⟨c25860 h, c25861 h⟩⟩⟩⟩, ⟨⟨⟨⟨c25862, c25863⟩, ⟨c25867, c25871⟩⟩, ⟨⟨c25873, c25875⟩, ⟨c25876 h, c25879⟩⟩⟩, ⟨⟨⟨c25880, c25883⟩, ⟨c25884, c25891 h⟩⟩, ⟨⟨c25892 h, c25893⟩, ⟨c25894, c25898⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c25902, c25904⟩, ⟨c25906, c25907 h⟩⟩, ⟨⟨c25910, c25914⟩, ⟨c25922 h, c25923 h⟩⟩⟩, ⟨⟨⟨c25924 h, c25925 h⟩, ⟨c25930, c25958⟩⟩, ⟨⟨c25961, c25963⟩, ⟨c25966, c25969⟩⟩⟩⟩, ⟨⟨⟨⟨c25971, c25974 h⟩, ⟨c25975 h, c25977⟩⟩, ⟨⟨c25978, c25981 h⟩, ⟨c25983, c25987 h⟩⟩⟩, ⟨⟨⟨c25991, c25998⟩, ⟨c26004, c26006⟩⟩, ⟨⟨c26008, c26010⟩, ⟨c26014, c26016⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26018, c26021 h⟩, ⟨c26024, c26052⟩⟩, ⟨⟨c26053, c26055⟩, ⟨c26057, c26059⟩⟩⟩, ⟨⟨⟨c26060, c26061⟩, ⟨c26063, c26065⟩⟩, ⟨⟨c26068 h, c26071⟩, ⟨c26100, c26102⟩⟩⟩⟩, ⟨⟨⟨⟨c26108, c26110⟩, ⟨c26115 h, c26117 h⟩⟩, ⟨⟨c26170, c26178⟩, ⟨c26181, c26211 h⟩⟩⟩, ⟨⟨⟨c26212, c26213⟩, ⟨c26215, c26217⟩⟩, ⟨⟨c26218, c26220 h⟩, ⟨c26221 h, c26222 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26223, c26224⟩, ⟨c26226, c26228⟩⟩, ⟨⟨c26229, c26231 h⟩, ⟨c26232 h, c26233 h⟩⟩⟩, ⟨⟨⟨c26328, c26329⟩, ⟨c26331, c26333⟩⟩, ⟨⟨c26334, c26336 h⟩, ⟨c26337 h, c26338 h⟩⟩⟩⟩, ⟨⟨⟨c26339, c26340⟩, ⟨c26342, c26344⟩⟩, ⟨⟨c26345, c26347 h⟩, ⟨c26348 h, c26349 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112468
