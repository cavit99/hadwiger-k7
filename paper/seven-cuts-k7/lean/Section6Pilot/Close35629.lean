import Section6Pilot.Attach35629
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch20
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble35629
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask35629 Attach35629 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 743 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,6⟩
  | 744 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,6⟩ 1
  | 745 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,6⟩ 3
  | 746 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,1⟩
  | 747 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,1⟩ 4
  | 748 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,1⟩ 6
  | 749 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,6⟩
  | 750 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,6⟩ 1
  | 751 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,6⟩ 3
  | 752 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,1⟩
  | 753 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,1⟩ 4
  | 754 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,1⟩ 6
  | 755 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,5⟩
  | 756 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,5⟩ 0
  | 757 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,5⟩ 2
  | 758 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,0⟩
  | 759 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,0⟩ 4
  | 760 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,0⟩ 5
  | 761 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,5⟩
  | 762 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,5⟩ 0
  | 763 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,5⟩ 2
  | 764 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,0⟩
  | 767 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,6⟩
  | 768 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,6⟩ 1
  | 769 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,6⟩ 4
  | 770 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,1⟩
  | 773 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,6⟩
  | 774 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,6⟩ 1
  | 775 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,6⟩ 4
  | 776 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,1⟩
  | 777 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,1⟩ 3
  | 778 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,1⟩ 6
  | 779 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,2,5⟩
  | 780 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,5⟩ 0
  | 781 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,5⟩ 4
  | 782 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,0⟩
  | 783 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,0⟩ 2
  | 784 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,0⟩ 5
  | 785 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,2,5⟩
  | 788 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,0⟩
  | 789 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,0⟩ 2
  | 790 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,0⟩ 5
  | 791 => ordFull t A {0,2,5} {1,3,6} 4 1
  | 792 => endFull t A B {0,2,5} {1,3,6} 4 3
  | 793 => endC1 t B {0,2,5} {1,3,6} 4 3
  | 794 => endC2 t A B {0,2,5} {1,3,6} 4 3 0
  | 795 => endC2 t A B {0,2,5} {1,3,6} 4 3 2
  | 796 => endC2 t A B {0,2,5} {1,3,6} 4 3 5
  | 797 => False
  | 798 => endC3b t A B {0,2,5} {1,3,6} 4 3
  | 799 => ordFull t A {0,2,5} {1,3,6} 4 6
  | 800 => ordFull t B {0,2,5} {1,3,6} 4 1
  | 801 => endFull t B A {0,2,5} {1,3,6} 4 3
  | 808 => ordFull t B {0,2,5} {1,3,6} 4 6
  | 809 => ordFull t A {1,3,6} {0,2,5} 4 0
  | 810 => endFull t A B {1,3,6} {0,2,5} 4 2
  | 811 => endC1 t B {1,3,6} {0,2,5} 4 2
  | 812 => endC2 t A B {1,3,6} {0,2,5} 4 2 1
  | 813 => endC2 t A B {1,3,6} {0,2,5} 4 2 3
  | 814 => endC2 t A B {1,3,6} {0,2,5} 4 2 6
  | 815 => False
  | 816 => endC3b t A B {1,3,6} {0,2,5} 4 2
  | 817 => ordFull t A {1,3,6} {0,2,5} 4 5
  | 818 => ordFull t B {1,3,6} {0,2,5} 4 0
  | 819 => endFull t B A {1,3,6} {0,2,5} 4 2
  | 820 => endC1 t A {1,3,6} {0,2,5} 4 2
  | 821 => endC2 t B A {1,3,6} {0,2,5} 4 2 1
  | 822 => endC2 t B A {1,3,6} {0,2,5} 4 2 3
  | 823 => endC2 t B A {1,3,6} {0,2,5} 4 2 6
  | 824 => False
  | 825 => endC3b t B A {1,3,6} {0,2,5} 4 2
  | 826 => ordFull t B {1,3,6} {0,2,5} 4 5
  | 827 => ordFull t A {0,2,5} {1,4,6} 3 1
  | 828 => endFull t A B {0,2,5} {1,4,6} 3 4
  | 829 => endC1 t B {0,2,5} {1,4,6} 3 4
  | 830 => endC2 t A B {0,2,5} {1,4,6} 3 4 0
  | 831 => endC2 t A B {0,2,5} {1,4,6} 3 4 2
  | 832 => endC2 t A B {0,2,5} {1,4,6} 3 4 5
  | 833 => False
  | 834 => endC3b t A B {0,2,5} {1,4,6} 3 4
  | 835 => ordFull t A {0,2,5} {1,4,6} 3 6
  | 836 => ordFull t B {0,2,5} {1,4,6} 3 1
  | 837 => endFull t B A {0,2,5} {1,4,6} 3 4
  | 844 => ordFull t B {0,2,5} {1,4,6} 3 6
  | 845 => ordFull t A {1,4,6} {0,2,5} 3 5
  | 846 => ordFull t B {1,4,6} {0,2,5} 3 5
  | 847 => ordFull t A {0,4,5} {1,3,6} 2 6
  | 848 => ordFull t B {0,4,5} {1,3,6} 2 6
  | 849 => ordFull t A {1,3,6} {0,4,5} 2 0
  | 850 => endFull t A B {1,3,6} {0,4,5} 2 4
  | 857 => ordFull t A {1,3,6} {0,4,5} 2 5
  | 858 => ordFull t B {1,3,6} {0,4,5} 2 0
  | 859 => endFull t B A {1,3,6} {0,4,5} 2 4
  | 866 => ordFull t B {1,3,6} {0,4,5} 2 5
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach35629.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach35629.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach35629.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach35629.val Selector.valuation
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
    v t A B 743 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,6⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,6⟩ 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,6⟩ 3 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,1⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,1⟩ 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 748 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,1⟩ 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 748 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,6⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,6⟩ 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,6⟩ 3 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,1⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,1⟩ 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,1⟩ 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,5⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,5⟩ 0 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,5⟩ 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,0⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,0⟩ 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,0⟩ 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,5⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,5⟩ 0 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,5⟩ 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,0⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,6⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 768 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,6⟩ 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 768 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,6⟩ 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,1⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,6⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,6⟩ 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,6⟩ 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,1⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,1⟩ 3 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,1⟩ 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,2,5⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,5⟩ 0 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,5⟩ 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,0⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,0⟩ 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

private theorem aux784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 784 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,0⟩ 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 784 (by decide)]
  rfl

private theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,2,5⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

private theorem aux788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 788 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,0⟩ := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 788 (by decide)]
  rfl

private theorem aux789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 789 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,0⟩ 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 789 (by decide)]
  rfl

private theorem aux790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 790 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,0⟩ 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 790 (by decide)]
  rfl

private theorem aux791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 791 ↔ ordFull t A {0,2,5} {1,3,6} 4 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 791 (by decide)]
  rfl

private theorem aux792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 792 ↔ endFull t A B {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 792 (by decide)]
  rfl

private theorem aux793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 793 ↔ endC1 t B {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 793 (by decide)]
  rfl

private theorem aux794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 794 ↔ endC2 t A B {0,2,5} {1,3,6} 4 3 0 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 794 (by decide)]
  rfl

private theorem aux795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 795 ↔ endC2 t A B {0,2,5} {1,3,6} 4 3 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 795 (by decide)]
  rfl

private theorem aux796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 796 ↔ endC2 t A B {0,2,5} {1,3,6} 4 3 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 796 (by decide)]
  rfl

private theorem aux797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 797 ↔ False := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 797 (by decide)]
  rfl

private theorem aux798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 798 ↔ endC3b t A B {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 798 (by decide)]
  rfl

private theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ ordFull t A {0,2,5} {1,3,6} 4 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

private theorem aux800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 800 ↔ ordFull t B {0,2,5} {1,3,6} 4 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 800 (by decide)]
  rfl

private theorem aux801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 801 ↔ endFull t B A {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 801 (by decide)]
  rfl

private theorem aux808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 808 ↔ ordFull t B {0,2,5} {1,3,6} 4 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 808 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ ordFull t A {1,3,6} {0,2,5} 4 0 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 810 ↔ endFull t A B {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 810 (by decide)]
  rfl

private theorem aux811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 811 ↔ endC1 t B {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 811 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ endC2 t A B {1,3,6} {0,2,5} 4 2 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 813 ↔ endC2 t A B {1,3,6} {0,2,5} 4 2 3 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 813 (by decide)]
  rfl

private theorem aux814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 814 ↔ endC2 t A B {1,3,6} {0,2,5} 4 2 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 814 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ False := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 816 ↔ endC3b t A B {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 816 (by decide)]
  rfl

private theorem aux817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 817 ↔ ordFull t A {1,3,6} {0,2,5} 4 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 817 (by decide)]
  rfl

private theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ ordFull t B {1,3,6} {0,2,5} 4 0 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

private theorem aux819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 819 ↔ endFull t B A {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 819 (by decide)]
  rfl

private theorem aux820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 820 ↔ endC1 t A {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 820 (by decide)]
  rfl

private theorem aux821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 821 ↔ endC2 t B A {1,3,6} {0,2,5} 4 2 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 821 (by decide)]
  rfl

private theorem aux822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 822 ↔ endC2 t B A {1,3,6} {0,2,5} 4 2 3 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 822 (by decide)]
  rfl

private theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ endC2 t B A {1,3,6} {0,2,5} 4 2 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

private theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ False := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

private theorem aux825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 825 ↔ endC3b t B A {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 825 (by decide)]
  rfl

private theorem aux826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 826 ↔ ordFull t B {1,3,6} {0,2,5} 4 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 826 (by decide)]
  rfl

private theorem aux827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 827 ↔ ordFull t A {0,2,5} {1,4,6} 3 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 827 (by decide)]
  rfl

private theorem aux828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 828 ↔ endFull t A B {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 828 (by decide)]
  rfl

private theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ endC1 t B {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ endC2 t A B {0,2,5} {1,4,6} 3 4 0 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 831 ↔ endC2 t A B {0,2,5} {1,4,6} 3 4 2 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 831 (by decide)]
  rfl

private theorem aux832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 832 ↔ endC2 t A B {0,2,5} {1,4,6} 3 4 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 832 (by decide)]
  rfl

private theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ False := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

private theorem aux834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 834 ↔ endC3b t A B {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 834 (by decide)]
  rfl

private theorem aux835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 835 ↔ ordFull t A {0,2,5} {1,4,6} 3 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 835 (by decide)]
  rfl

private theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ ordFull t B {0,2,5} {1,4,6} 3 1 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

private theorem aux837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 837 ↔ endFull t B A {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 837 (by decide)]
  rfl

private theorem aux844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 844 ↔ ordFull t B {0,2,5} {1,4,6} 3 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 844 (by decide)]
  rfl

private theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ ordFull t A {1,4,6} {0,2,5} 3 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

private theorem aux846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 846 ↔ ordFull t B {1,4,6} {0,2,5} 3 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 846 (by decide)]
  rfl

private theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ ordFull t A {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

private theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ ordFull t B {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

private theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ ordFull t A {1,3,6} {0,4,5} 2 0 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

private theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ endFull t A B {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

private theorem aux857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 857 ↔ ordFull t A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 857 (by decide)]
  rfl

private theorem aux858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 858 ↔ ordFull t B {1,3,6} {0,4,5} 2 0 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 858 (by decide)]
  rfl

private theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ endFull t B A {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

private theorem aux866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 866 ↔ ordFull t B {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach35629.val Selector.valuation
  rw [Membership.selector 866 (by decide)]
  rfl

private theorem c405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 67 → ¬ v t A B 116 → ¬ v t A B 79 → ¬ v t A B 101 → ¬ v t A B 68 → ¬ v t A B 161 → ¬ v t A B 190 → False := by
  intro hp
  have hm : ps[66] ∈ family G t A := (Membership.left 66 (by decide)).mp hp
  have hsub : ∀ s ∈ ([49, 72] : List Nat), Joint.decode s ∈ ps[66] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[66] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([49, 72] : List Nat), s ∈ raw[66] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 66 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[66].card = raw[66].length := by
    have hok := matched.2 66 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([49, 72] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[66].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := ps.length) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [49, 72] hsub hbud [116, 79, 101, 68, 161, 190]
    (by decide +kernel) (by decide +kernel)

private theorem c30295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 2 → ¬ v t A B 23 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 22 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 2 → ¬ v t A B 23 → ¬ v t A B 1 → ¬ v t A B 743 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 22 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨3,1,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux743.mpr h3)

private theorem c30297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.paint ⟨3,1,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 2, 1, 3, 0, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat false 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c30306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.armFace ⟨3,1,4,6⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux744.mp p).1)

private theorem c30308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,1,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux745.mp p).1)

private theorem c30310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 744 → ¬ v t A B 745 → ¬ v t A B 124 → False := by
  intro p n0 n1 nb
  rcases (aux743.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux745.mpr hp)
  · exact n0 (aux744.mpr hq)

private theorem c30311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 11 → ¬ v t A B 746 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face ⟨4,6,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux746.mpr h3)

private theorem c30312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.paint ⟨4,6,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat false 101 [0, 1, 2, 3, 4, 0, 4] (TradeIndex.paint ⟨4,6,3,1⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 2, 1, 3, 0, 3] (TradeIndex.paint ⟨4,6,3,1⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,6,3,1⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux747.mp p).1)

private theorem c30323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.armFace ⟨4,6,3,1⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux748.mp p).1)

private theorem c30325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 747 → ¬ v t A B 748 → ¬ v t A B 134 → False := by
  intro p n0 n1 nb
  rcases (aux746.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux747.mpr hp)
  · exact n1 (aux748.mpr hq)

private theorem c30326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 125 → ¬ v t A B 146 → ¬ v t A B 126 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 22 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 125 → ¬ v t A B 146 → ¬ v t A B 124 → ¬ v t A B 749 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 22 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨3,1,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux749.mpr h3)

private theorem c30330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 174 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 2, 1, 3, 0, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c30337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 21 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.armFace ⟨3,1,4,6⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux750.mp p).1)

private theorem c30338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 750 → ¬ v t A B 1 → ¬ v t A B 11 → ¬ v t A B 21 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 37 66) (fun q => TradeIndex.armTest ⟨3,1,4,6⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 11, 21] (by decide +kernel) (aux750.mp p).2

private theorem c30339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,1,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux751.mp p).1)

private theorem c30340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 751 → ¬ v t A B 1 → ¬ v t A B 12 → ¬ v t A B 22 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 37 72) (fun q => TradeIndex.armTest ⟨3,1,4,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 12, 22] (by decide +kernel) (aux751.mp p).2

private theorem c30341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 750 → ¬ v t A B 751 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux749.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux751.mpr hp)
  · exact n0 (aux750.mpr hq)

private theorem c30342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 125 → ¬ v t A B 126 → ¬ v t A B 134 → ¬ v t A B 752 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face ⟨4,6,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux752.mpr h3)

private theorem c30343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.paint ⟨4,6,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 225 → False := by
  intro p deny
  exact deny ((litPat true 101 [0, 1, 2, 3, 4, 0, 4] (TradeIndex.paint ⟨4,6,3,1⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 177 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,1⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 2, 1, 3, 0, 3] (TradeIndex.paint ⟨4,6,3,1⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 753 → ¬ v t A B 11 → ¬ v t A B 12 → ¬ v t A B 13 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 37 18) (fun q => TradeIndex.armTest ⟨4,6,3,1⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [11, 12, 13] (by decide +kernel) (aux753.mp p).2

private theorem c30355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 754 → ¬ v t A B 1 → ¬ v t A B 11 → ¬ v t A B 21 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 37 66) (fun q => TradeIndex.armTest ⟨4,6,3,1⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 11, 21] (by decide +kernel) (aux754.mp p).2

private theorem c30356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 753 → ¬ v t A B 754 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux752.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 10 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux753.mpr hp)
  · exact n1 (aux754.mpr hq)

private theorem c30357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 4 → ¬ v t A B 56 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 55 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 4 → ¬ v t A B 56 → ¬ v t A B 1 → ¬ v t A B 755 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 55 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux755.mpr h3)

private theorem c30359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨2,0,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨2,0,4,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat false 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨2,0,4,5⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c30368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.armFace ⟨2,0,4,5⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux756.mp p).1)

private theorem c30370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨2,0,4,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux757.mp p).1)

private theorem c30372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 756 → ¬ v t A B 757 → ¬ v t A B 124 → False := by
  intro p n0 n1 nb
  rcases (aux755.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux757.mpr hp)
  · exact n0 (aux756.mpr hq)

private theorem c30373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 38 → ¬ v t A B 758 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 37 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux758.mpr h3)

private theorem c30374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.paint ⟨4,5,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux758.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨4,5,2,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux759.mp p).1)

private theorem c30385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨4,5,2,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux760.mp p).1)

private theorem c30387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 759 → ¬ v t A B 760 → ¬ v t A B 161 → False := by
  intro p n0 n1 nb
  rcases (aux758.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 37 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux759.mpr hp)
  · exact n1 (aux760.mpr hq)

private theorem c30388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 127 → ¬ v t A B 179 → ¬ v t A B 130 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 55 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 127 → ¬ v t A B 179 → ¬ v t A B 124 → ¬ v t A B 761 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 55 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux761.mpr h3)

private theorem c30390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨2,0,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨2,0,4,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨2,0,4,5⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux761.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c30399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 175 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.armFace ⟨2,0,4,5⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux762.mp p).1)

private theorem c30400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 762 → ¬ v t A B 1 → ¬ v t A B 38 → ¬ v t A B 48 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 33) (fun q => TradeIndex.armTest ⟨2,0,4,5⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 38, 48] (by decide +kernel) (aux762.mp p).2

private theorem c30401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨2,0,4,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux763.mp p).1)

private theorem c30402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 763 → ¬ v t A B 1 → ¬ v t A B 41 → ¬ v t A B 52 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 36) (fun q => TradeIndex.armTest ⟨2,0,4,5⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 41, 52] (by decide +kernel) (aux763.mp p).2

private theorem c30403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 762 → ¬ v t A B 763 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux761.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux763.mpr hp)
  · exact n0 (aux762.mpr hq)

private theorem c30404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 127 → ¬ v t A B 130 → ¬ v t A B 161 → ¬ v t A B 764 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 37 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux764.mpr h3)

private theorem c30405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 179 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.paint ⟨4,5,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux764.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 12 → ¬ v t A B 22 → ¬ v t A B 13 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,3,6⟩) h (by decide) (by decide)
    ((litPat false 11 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 21 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 12 → ¬ v t A B 22 → ¬ v t A B 11 → ¬ v t A B 767 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 21 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨4,1,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux767.mpr h3)

private theorem c30430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat false 88 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨4,1,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat false 87 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨4,1,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux767.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.armFace ⟨4,1,3,6⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux768.mp p).1)

private theorem c30440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,1,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux769.mp p).1)

private theorem c30442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 768 → ¬ v t A B 769 → ¬ v t A B 134 → False := by
  intro p n0 n1 nb
  rcases (aux767.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux769.mpr hp)
  · exact n0 (aux768.mpr hq)

private theorem c30443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 12 → ¬ v t A B 13 → ¬ v t A B 1 → ¬ v t A B 770 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 12 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face ⟨3,6,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux770.mpr h3)

private theorem c30444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.paint ⟨3,6,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux770.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat false 100 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux770.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux770.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c30450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 3, 1, 0, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux770.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 135 → ¬ v t A B 145 → ¬ v t A B 136 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 11 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 21 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 135 → ¬ v t A B 145 → ¬ v t A B 134 → ¬ v t A B 773 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 21 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨4,1,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux773.mpr h3)

private theorem c30460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.paint ⟨4,1,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 212 → False := by
  intro p deny
  exact deny ((litPat true 88 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨4,1,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 211 → False := by
  intro p deny
  exact deny ((litPat true 87 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨4,1,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux773.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.armFace ⟨4,1,3,6⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux774.mp p).1)

private theorem c30471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,1,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux775.mp p).1)

private theorem c30473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 774 → ¬ v t A B 775 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux773.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 10 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux775.mpr hp)
  · exact n0 (aux774.mpr hq)

private theorem c30474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 135 → ¬ v t A B 136 → ¬ v t A B 124 → ¬ v t A B 776 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 12 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face ⟨3,6,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux776.mpr h3)

private theorem c30475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 21 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.paint ⟨3,6,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 229 → False := by
  intro p deny
  exact deny ((litPat true 105 [0, 1, 2, 3, 4, 2, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c30477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 224 → False := by
  intro p deny
  exact deny ((litPat true 100 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c30478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c30480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 211 → False := by
  intro p deny
  exact deny ((litPat true 87 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c30481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 207 → False := by
  intro p deny
  exact deny ((litPat true 83 [0, 1, 2, 3, 1, 0, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c30482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat true 17 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨3,6,4,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux776.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c30484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,6,4,1⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux777.mp p).1)

private theorem c30486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.armFace ⟨3,6,4,1⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux778.mp p).1)

private theorem c30488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 777 → ¬ v t A B 778 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux776.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux777.mpr hp)
  · exact n1 (aux778.mpr hq)

private theorem c30489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 14 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat false 16 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,2⟩) h (by decide) (by decide) ((litPat false 13 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 137 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,2⟩) h.flip (by decide) (by decide) ((litPat true 13 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 39 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((litPat false 38 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 39 → ¬ v t A B 66 → ¬ v t A B 40 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide)
    ((litPat false 38 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 65 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 39 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 162 → ¬ v t A B 163 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((litPat true 38 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c30505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 41 → ¬ v t A B 52 → ¬ v t A B 44 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,5⟩) h (by decide) (by decide)
    ((litPat false 40 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 51 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 43 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 41 → ¬ v t A B 52 → ¬ v t A B 38 → ¬ v t A B 779 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 40 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 51 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 37 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux779.mpr h3)

private theorem c30507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.paint ⟨4,0,2,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat false 70 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux779.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.armFace ⟨4,0,2,5⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux780.mp p).1)

private theorem c30518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨4,0,2,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux781.mp p).1)

private theorem c30520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 780 → ¬ v t A B 781 → ¬ v t A B 161 → False := by
  intro p n0 n1 nb
  rcases (aux779.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 37 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux781.mpr hp)
  · exact n0 (aux780.mpr hq)

private theorem c30521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 41 → ¬ v t A B 44 → ¬ v t A B 1 → ¬ v t A B 782 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 40 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 43 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux782.mpr h3)

private theorem c30522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat false 103 [0, 1, 2, 3, 4, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 0, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux782.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c30531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨2,5,4,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux783.mp p).1)

private theorem c30533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux784.mp p).1)

private theorem c30535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 783 → ¬ v t A B 784 → ¬ v t A B 124 → False := by
  intro p n0 n1 nb
  rcases (aux782.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux783.mpr hp)
  · exact n1 (aux784.mpr hq)

private theorem c30536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 164 → ¬ v t A B 175 → ¬ v t A B 167 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,5⟩) h.flip (by decide) (by decide)
    ((litPat true 40 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 51 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 43 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c30537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 164 → ¬ v t A B 175 → ¬ v t A B 161 → ¬ v t A B 785 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 40 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 51 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 37 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux785.mpr h3)

private theorem c30538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 167 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.paint ⟨4,0,2,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 202 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c30543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 194 → False := by
  intro p deny
  exact deny ((litPat true 70 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux785.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c30552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 164 → ¬ v t A B 167 → ¬ v t A B 124 → ¬ v t A B 788 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 40 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 43 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux788.mpr h3)

private theorem c30553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 175 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c30555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 227 → False := by
  intro p deny
  exact deny ((litPat true 103 [0, 1, 2, 3, 4, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c30556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 178 → False := by
  intro p deny
  exact deny ((litPat true 54 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c30559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 192 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 3, 0, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c30560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 166 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨2,5,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux788.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c30562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 789 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨2,5,4,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux789.mp p).1)

private theorem c30564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 790 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux790.mp p).1)

private theorem c30566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 789 → ¬ v t A B 790 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux788.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux789.mpr hp)
  · exact n1 (aux790.mpr hq)

private theorem c30575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 1 → ¬ v t A B 22 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 21 2 {0,2,5} {1,3,6} 4 3 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 3] rfl (by decide +kernel))

private theorem c30576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 124 → ¬ v t A B 145 → ¬ v t A B 126 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 21 2 {0,2,5} {1,3,6} 4 3 1 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 3] rfl (by decide +kernel))

private theorem c30577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 1 → ¬ v t A B 52 → ¬ v t A B 7 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 51 6 {1,3,6} {0,2,5} 4 2 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c30578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 124 → ¬ v t A B 175 → ¬ v t A B 130 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 51 6 {1,3,6} {0,2,5} 4 2 0 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c30584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux791.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := ((aux791.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux791.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 792 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux792.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 793 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := aux793.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = {1,4,6} by decide] at mem
  exact deny ((litBoth true 10 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 794 → ¬ v t A B 134 → ¬ v t A B 209 → False := by
  intro p
  have hw := (aux794.mp p).2.2
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 82 by decide,
      show ({0,2,5} : Finset V).erase 0 = Joint.decode 36 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 82 36 8)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [134, 209] (by decide +kernel) hw

private theorem c30598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 795 → ¬ v t A B 134 → ¬ v t A B 205 → False := by
  intro p
  have hw := (aux795.mp p).2.2
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 82 by decide,
      show ({0,2,5} : Finset V).erase 2 = Joint.decode 33 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 82 33 8)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [134, 205] (by decide +kernel) hw

private theorem c30600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux796.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 797 → ¬ v t A B 7 → False := by
  intro p; exact (aux797.mp p).elim

private theorem c30614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 798 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux798.mp p).1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 792 → ¬ v t A B 793 → ¬ v t A B 794 → ¬ v t A B 795 → ¬ v t A B 796 → ¬ v t A B 797 → ¬ v t A B 798 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux792.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux793.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,5} : Finset V), d = 0 ∨ d = 2 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux794.mpr h2)
    · exact n2b (aux795.mpr h2)
    · exact n2c (aux796.mpr h2)
  · exact n3b (aux798.mpr h3)

private theorem c30620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 1 → ¬ v t A B 791 → ¬ v t A B 792 → ¬ v t A B 799 → ¬ v t A B 21 → False := by
  intro p na791 na792 na799 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35629 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na792 (aux792.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na791 (aux791.mpr hand)
    · exact na799 (aux799.mpr hand)

private theorem c30629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 1 → ¬ v t A B 791 → ¬ v t A B 792 → ¬ v t A B 799 → ¬ v t A B 3 → False := by
  intro p na791 na792 na799 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 2, 0, 3] rfl {0,2,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35629 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na792 (aux792.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na791 (aux791.mpr hand)
    · exact na799 (aux799.mpr hand)

private theorem c30631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux800.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := ((aux800.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux800.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := (aux801.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux808.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := ((aux808.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux808.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 124 → ¬ v t A B 800 → ¬ v t A B 801 → ¬ v t A B 808 → ¬ v t A B 144 → False := by
  intro p na800 na801 na808 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35629 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na801 (aux801.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na800 (aux800.mpr hand)
    · exact na808 (aux808.mpr hand)

private theorem c30678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 22 → False := by
  intro p deny
  have mem := ((aux809.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 21 (by decide) [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux809.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux809.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := (aux810.mp p).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 811 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := aux811.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = {0,4,5} by decide] at mem
  exact deny ((litBoth true 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 812 → ¬ v t A B 161 → ¬ v t A B 190 → False := by
  intro p
  have hw := (aux812.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 1 = Joint.decode 72 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 49 72 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [161, 190] (by decide +kernel) hw

private theorem c30692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 813 → ¬ v t A B 161 → ¬ v t A B 188 → False := by
  intro p
  have hw := (aux813.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 49 66 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [161, 188] (by decide +kernel) hw

private theorem c30694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux814.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 3 → False := by
  intro p; exact (aux815.mp p).elim

private theorem c30708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 816 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux816.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 810 → ¬ v t A B 811 → ¬ v t A B 812 → ¬ v t A B 813 → ¬ v t A B 814 → ¬ v t A B 815 → ¬ v t A B 816 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux810.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux811.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux812.mpr h2)
    · exact n2b (aux813.mpr h2)
    · exact n2c (aux814.mpr h2)
  · exact n3b (aux816.mpr h3)

private theorem c30713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux817.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 22 → False := by
  intro p deny
  have mem := ((aux817.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 21 (by decide) [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux817.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux817.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 1 → ¬ v t A B 809 → ¬ v t A B 810 → ¬ v t A B 817 → ¬ v t A B 52 → False := by
  intro p na809 na810 na817 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
    exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 3, 2, 1] rfl {1,3,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na810 (aux810.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na809 (aux809.mpr hand)
    · exact na817 (aux817.mpr hand)

private theorem c30722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 1 → ¬ v t A B 809 → ¬ v t A B 810 → ¬ v t A B 817 → ¬ v t A B 48 → False := by
  intro p na809 na810 na817 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth false 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na810 (aux810.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na809 (aux809.mpr hand)
    · exact na817 (aux817.mpr hand)

private theorem c30723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 1 → ¬ v t A B 809 → ¬ v t A B 810 → ¬ v t A B 817 → ¬ v t A B 7 → False := by
  intro p na809 na810 na817 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na810 (aux810.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na809 (aux809.mpr hand)
    · exact na817 (aux817.mpr hand)

private theorem c30725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 145 → False := by
  intro p deny
  have mem := ((aux818.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 21 (by decide) [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := ((aux818.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux818.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := (aux819.mp p).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := aux820.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = {0,4,5} by decide] at mem
  exact deny ((litBoth false 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 821 → ¬ v t A B 38 → ¬ v t A B 67 → False := by
  intro p
  have hw := (aux821.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 1 = Joint.decode 72 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 72 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 67] (by decide +kernel) hw

private theorem c30738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 822 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := (aux822.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 822 → ¬ v t A B 38 → ¬ v t A B 65 → False := by
  intro p
  have hw := (aux822.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 66 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 65] (by decide +kernel) hw

private theorem c30741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 823 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := (aux823.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 823 → ¬ v t A B 38 → ¬ v t A B 39 → ¬ v t A B 40 → False := by
  intro p
  have hw := (aux823.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 6 = Joint.decode 10 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 10 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 39, 40] (by decide +kernel) hw

private theorem c30746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 144 → False := by
  intro p; exact (aux824.mp p).elim

private theorem c30748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 824 → ¬ v t A B 126 → False := by
  intro p; exact (aux824.mp p).elim

private theorem c30753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 825 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := ((aux825.mp p).1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 825 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux825.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 820 → ¬ v t A B 821 → ¬ v t A B 822 → ¬ v t A B 823 → ¬ v t A B 824 → ¬ v t A B 825 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux819.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux820.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux821.mpr h2)
    · exact n2b (aux822.mpr h2)
    · exact n2c (aux823.mpr h2)
  · exact n3b (aux825.mpr h3)

private theorem c30760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := (aux826.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 145 → False := by
  intro p deny
  have mem := ((aux826.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 21 (by decide) [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := ((aux826.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 826 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux826.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 124 → ¬ v t A B 818 → ¬ v t A B 819 → ¬ v t A B 826 → ¬ v t A B 175 → False := by
  intro p na818 na819 na826 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
    exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 3, 2, 1] rfl {1,3,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na819 (aux819.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na818 (aux818.mpr hand)
    · exact na826 (aux826.mpr hand)

private theorem c30769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 124 → ¬ v t A B 818 → ¬ v t A B 819 → ¬ v t A B 826 → ¬ v t A B 171 → False := by
  intro p na818 na819 na826 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth true 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na819 (aux819.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na818 (aux818.mpr hand)
    · exact na826 (aux826.mpr hand)

private theorem c30770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 124 → ¬ v t A B 818 → ¬ v t A B 819 → ¬ v t A B 826 → ¬ v t A B 130 → False := by
  intro p na818 na819 na826 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na819 (aux819.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na818 (aux818.mpr hand)
    · exact na826 (aux826.mpr hand)

private theorem c30772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux827.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth false 85 (by decide) [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 827 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux827.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 81 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux828.mp p).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := aux829.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({1,4,6} : Finset V).erase 4) = {1,3,6} by decide] at mem
  exact deny ((litBoth true 0 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 830 → ¬ v t A B 124 → ¬ v t A B 164 → ¬ v t A B 175 → False := by
  intro p
  have hw := (aux830.mp p).2.2
  rw [show insert (3 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 74 by decide,
      show ({0,2,5} : Finset V).erase 0 = Joint.decode 36 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 74 36 16)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [124, 164, 175] (by decide +kernel) hw

private theorem c30785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 831 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := (aux831.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 81 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 832 → ¬ v t A B 124 → ¬ v t A B 127 → ¬ v t A B 130 → False := by
  intro p
  have hw := (aux832.mp p).2.2
  rw [show insert (3 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 74 by decide,
      show ({0,2,5} : Finset V).erase 5 = Joint.decode 5 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 74 5 16)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [124, 127, 130] (by decide +kernel) hw

private theorem c30793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 82 → False := by
  intro p; exact (aux833.mp p).elim

private theorem c30800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 834 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux834.mp p).1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 81 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 828 → ¬ v t A B 829 → ¬ v t A B 830 → ¬ v t A B 831 → ¬ v t A B 832 → ¬ v t A B 833 → ¬ v t A B 834 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux828.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux829.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,5} : Finset V), d = 0 ∨ d = 2 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux830.mpr h2)
    · exact n2b (aux831.mpr h2)
    · exact n2c (aux832.mpr h2)
  · exact n3b (aux834.mpr h3)

private theorem c30808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux835.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth false 85 (by decide) [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux835.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 81 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 11 → ¬ v t A B 827 → ¬ v t A B 828 → ¬ v t A B 835 → ¬ v t A B 21 → False := by
  intro p na827 na828 na835 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,4,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35629 3 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35629 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na828 (aux828.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35629 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na827 (aux827.mpr hand)
    · exact na835 (aux835.mpr hand)

private theorem c30819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 209 → False := by
  intro p deny
  have mem := ((aux836.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth true 85 (by decide) [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 205 → False := by
  intro p deny
  have mem := ((aux836.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth true 81 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := (aux837.mp p).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 209 → False := by
  intro p deny
  have mem := ((aux844.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth true 85 (by decide) [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 205 → False := by
  intro p deny
  have mem := ((aux844.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth true 81 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 134 → ¬ v t A B 836 → ¬ v t A B 837 → ¬ v t A B 844 → ¬ v t A B 144 → False := by
  intro p na836 na837 na844 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,5} {1,4,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35629 3 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35629 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na837 (aux837.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35629 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na836 (aux836.mpr hand)
    · exact na844 (aux844.mpr hand)

private theorem c30865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := (aux845.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux845.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth false 22 (by decide) [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux845.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux845.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 1, 0, 2, 3, 4, 1] rfl {1,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux845.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 1, 0, 2, 1, 0, 3] rfl {1,4} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 11 → ¬ v t A B 845 → ¬ v t A B 86 → False := by
  intro p na845 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
    exact deny ((litBoth false 85 (by decide) [0, 1, 2, 3, 1, 2, 1] rfl {1,4,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na845 (aux845.mpr hand)

private theorem c30874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 11 → ¬ v t A B 845 → ¬ v t A B 82 → False := by
  intro p na845 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth false 81 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na845 (aux845.mpr hand)

private theorem c30875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 11 → ¬ v t A B 845 → ¬ v t A B 17 → False := by
  intro p na845 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na845 (aux845.mpr hand)

private theorem c30876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 140 → False := by
  intro p deny
  have mem := (aux846.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth true 22 (by decide) [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 156 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 1, 0, 2, 3, 4, 1] rfl {1,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 1, 0, 2, 1, 0, 3] rfl {1,4} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 134 → ¬ v t A B 846 → ¬ v t A B 209 → False := by
  intro p na846 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
    exact deny ((litBoth true 85 (by decide) [0, 1, 2, 3, 1, 2, 1] rfl {1,4,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na846 (aux846.mpr hand)

private theorem c30885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 134 → ¬ v t A B 846 → ¬ v t A B 205 → False := by
  intro p na846 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth true 81 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na846 (aux846.mpr hand)

private theorem c30886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 134 → ¬ v t A B 846 → ¬ v t A B 140 → False := by
  intro p na846 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35629 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35629 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na846 (aux846.mpr hand)

private theorem c30887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 40 → False := by
  intro p deny
  have mem := (aux847.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 39 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 50 (by decide) [0, 1, 2, 1, 3, 0, 4] rfl {0,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 43 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 38 → ¬ v t A B 847 → ¬ v t A B 67 → False := by
  intro p na847 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth false 66 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35629 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na847 (aux847.mpr hand)

private theorem c30896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 38 → ¬ v t A B 847 → ¬ v t A B 65 → False := by
  intro p na847 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth false 64 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35629 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na847 (aux847.mpr hand)

private theorem c30897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 38 → ¬ v t A B 847 → ¬ v t A B 40 → False := by
  intro p na847 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth false 39 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35629 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na847 (aux847.mpr hand)

private theorem c30898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := (aux848.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 39 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 179 → False := by
  intro p deny
  have mem := ((aux848.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 55 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := ((aux848.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := ((aux848.mp p).2.1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 50 (by decide) [0, 1, 2, 1, 3, 0, 4] rfl {0,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux848.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 43 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 161 → ¬ v t A B 848 → ¬ v t A B 190 → False := by
  intro p na848 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth true 66 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35629 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na848 (aux848.mpr hand)

private theorem c30907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 161 → ¬ v t A B 848 → ¬ v t A B 188 → False := by
  intro p na848 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth true 64 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35629 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na848 (aux848.mpr hand)

private theorem c30908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 161 → ¬ v t A B 848 → ¬ v t A B 163 → False := by
  intro p na848 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth true 39 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35629 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35629 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na848 (aux848.mpr hand)

private theorem c30912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux849.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := (aux850.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux857.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 38 → ¬ v t A B 849 → ¬ v t A B 850 → ¬ v t A B 857 → ¬ v t A B 48 → False := by
  intro p na849 na850 na857 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth false 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35629 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35629 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na850 (aux850.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35629 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na849 (aux849.mpr hand)
    · exact na857 (aux857.mpr hand)

private theorem c30957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 858 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := ((aux858.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := (aux859.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := (aux866.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 43 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := ((aux866.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := ((aux866.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c30997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 866 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux866.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 39 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35629) : v t A B 161 → ¬ v t A B 858 → ¬ v t A B 859 → ¬ v t A B 866 → ¬ v t A B 171 → False := by
  intro p na858 na859 na866 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 37 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth true 47 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35629 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35629 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na859 (aux859.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35629 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na858 (aux858.mpr hand)
    · exact na866 (aux866.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 35629 i j = true) : False := by
  have agree : Realizes G t 35629 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 35629 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R35629.unsat (v t A B) (show R35629.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 6 (by decide), no 9 (by decide)⟩, ⟨no 10 (by decide), no 11 (by decide)⟩⟩⟩, ⟨⟨⟨no 12 (by decide), no 16 (by decide)⟩, ⟨no 17 (by decide), no 20 (by decide)⟩⟩, ⟨⟨no 21 (by decide), no 22 (by decide)⟩, ⟨no 29 (by decide), no 32 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 33 (by decide), no 37 (by decide)⟩, ⟨no 38 (by decide), no 39 (by decide)⟩⟩, ⟨⟨no 40 (by decide), no 42 (by decide)⟩, ⟨no 43 (by decide), no 47 (by decide)⟩⟩⟩, ⟨⟨⟨no 49 (by decide), no 50 (by decide)⟩, ⟨no 51 (by decide), no 53 (by decide)⟩⟩, ⟨⟨no 54 (by decide), no 55 (by decide)⟩, ⟨no 64 (by decide), no 65 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 66 (by decide), no 67 (by decide)⟩, ⟨no 68 (by decide), no 70 (by decide)⟩⟩, ⟨⟨no 74 (by decide), no 78 (by decide)⟩, ⟨no 81 (by decide), no 83 (by decide)⟩⟩⟩, ⟨⟨⟨no 85 (by decide), no 86 (by decide)⟩, ⟨no 87 (by decide), no 88 (by decide)⟩⟩, ⟨⟨no 98 (by decide), no 100 (by decide)⟩, ⟨no 101 (by decide), no 103 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 105 (by decide), no 115 (by decide)⟩, ⟨c405 h, row587 h.agree (rest t A B)⟩⟩, ⟨⟨row588 h.agree (rest t A B), row589 h.agree (rest t A B)⟩, ⟨row590 h.agree (rest t A B), row677 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row678 h.agree (rest t A B), row679 h.agree (rest t A B)⟩, ⟨row680 h.agree (rest t A B), row681 h.agree (rest t A B)⟩⟩, ⟨⟨row682 h.agree (rest t A B), row689 h.agree (rest t A B)⟩, ⟨row692 h.agree (rest t A B), row801 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row802 h.agree (rest t A B), row811 h.agree (rest t A B)⟩, ⟨row812 h.agree (rest t A B), row821 h.agree (rest t A B)⟩⟩, ⟨⟨row824 h.agree (rest t A B), row927 h.agree (rest t A B)⟩, ⟨row928 h.agree (rest t A B), row933 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row934 h.agree (rest t A B), row1035 h.agree (rest t A B)⟩, ⟨row1036 h.agree (rest t A B), row1041 h.agree (rest t A B)⟩⟩, ⟨⟨row1042 h.agree (rest t A B), row1055 h.agree (rest t A B)⟩, ⟨row1057 h.agree (rest t A B), row1058 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1161 h.agree (rest t A B), row1162 h.agree (rest t A B)⟩, ⟨row1164 h.agree (rest t A B), row1167 h.agree (rest t A B)⟩⟩, ⟨⟨row1170 h.agree (rest t A B), row1172 h.agree (rest t A B)⟩, ⟨row1175 h.agree (rest t A B), row1176 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1177 h.agree (rest t A B), row1179 h.agree (rest t A B)⟩, ⟨row1180 h.agree (rest t A B), row1196 h.agree (rest t A B)⟩⟩, ⟨⟨row1205 h.agree (rest t A B), row1210 h.agree (rest t A B)⟩, ⟨row1377 h.agree (rest t A B), row1378 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1379 h.agree (rest t A B), row1384 h.agree (rest t A B)⟩, ⟨row1389 h.agree (rest t A B), row1390 h.agree (rest t A B)⟩⟩, ⟨⟨row1493 h.agree (rest t A B), row1494 h.agree (rest t A B)⟩, ⟨row1496 h.agree (rest t A B), row1499 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1500 h.agree (rest t A B), row1506 h.agree (rest t A B)⟩, ⟨row1508 h.agree (rest t A B), row1521 h.agree (rest t A B)⟩⟩, ⟨⟨row1617 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1618 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1619 h.agree (rest t A B), row1620 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1623 h.agree (rest t A B), row1624 h.agree (rest t A B)⟩, ⟨row1635 h.agree (rest t A B), row1723 h.agree (rest t A B)⟩⟩, ⟨⟨row1724 h.agree (rest t A B), row1725 h.agree (rest t A B)⟩, ⟨row1733 h.agree (rest t A B), row1734 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1739 h.agree (rest t A B), row1754 h.agree (rest t A B)⟩, ⟨row1881 h.agree (rest t A B), row1882 h.agree (rest t A B)⟩⟩, ⟨⟨row1890 h.agree (rest t A B), row1895 h.agree (rest t A B)⟩, ⟨row1913 h.agree (rest t A B), row2021 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2028 h.agree (rest t A B), row2034 h.agree (rest t A B)⟩, ⟨row2035 h.agree (rest t A B), row2036 h.agree (rest t A B)⟩⟩, ⟨⟨row2160 h.agree (rest t A B), row2161 h.agree (rest t A B)⟩, ⟨row2165 h.agree (rest t A B), row2166 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2177 h.agree (rest t A B), row2259 h.agree (rest t A B)⟩, ⟨row2260 h.agree (rest t A B), row2261 h.agree (rest t A B)⟩⟩, ⟨⟨row2262 h.agree (rest t A B), row2267 h.agree (rest t A B)⟩, ⟨row2268 h.agree (rest t A B), row2447 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2448 h.agree (rest t A B), row2449 h.agree (rest t A B)⟩, ⟨row2450 h.agree (rest t A B), row2541 h.agree (rest t A B)⟩⟩, ⟨⟨row2542 h.agree (rest t A B), row2549 h.agree (rest t A B)⟩, ⟨row2550 h.agree (rest t A B), row2576 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2647 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2648 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2649 h.agree (rest t A B), row2665 h.agree (rest t A B)⟩⟩, ⟨⟨row2753 h.agree (rest t A B), row2859 h.agree (rest t A B)⟩, ⟨row2861 h.agree (rest t A B), row3001 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3025 h.agree (rest t A B), row3193 h.agree (rest t A B)⟩, ⟨row3293 h.agree (rest t A B), row3295 h.agree (rest t A B)⟩⟩, ⟨⟨row3425 h.agree (rest t A B), row3527 h.agree (rest t A B)⟩, ⟨row3549 h.agree (rest t A B), row3677 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row3679 h.agree (rest t A B), row3680 h.agree (rest t A B)⟩, ⟨row3682 h.agree (rest t A B), row3702 h.agree (rest t A B)⟩⟩, ⟨⟨row3776 h.agree (rest t A B), row3778 h.agree (rest t A B)⟩, ⟨row3781 h.agree (rest t A B), row3782 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3784 h.agree (rest t A B), row3792 h.agree (rest t A B)⟩, ⟨row3812 h.agree (rest t A B), row3954 h.agree (rest t A B)⟩⟩, ⟨⟨row3955 h.agree (rest t A B), row3956 h.agree (rest t A B)⟩, ⟨row3976 h.agree (rest t A B), row3982 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4049 h.agree (rest t A B), row4050 h.agree (rest t A B)⟩, ⟨row4054 h.agree (rest t A B), row4058 h.agree (rest t A B)⟩⟩, ⟨⟨row4060 h.agree (rest t A B), row4108 h.agree (rest t A B)⟩, ⟨row4167 h.agree (rest t A B), row4168 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4287 h.agree (rest t A B), row4288 h.agree (rest t A B)⟩, ⟨row4447 h.agree (rest t A B), row4448 h.agree (rest t A B)⟩⟩, ⟨⟨row4577 h.agree (rest t A B), row4578 h.agree (rest t A B)⟩, ⟨row4677 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4678 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row4683 h.agree (rest t A B), row4684 h.agree (rest t A B)⟩, ⟨row4769 h.agree (rest t A B), row4774 h.agree (rest t A B)⟩⟩, ⟨⟨row4775 h.agree (rest t A B), row4783 h.agree (rest t A B)⟩, ⟨row4883 h.agree (rest t A B), row4889 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4890 h.agree (rest t A B), row4971 h.agree (rest t A B)⟩, ⟨row4973 h.agree (rest t A B), row4974 h.agree (rest t A B)⟩⟩, ⟨⟨row4988 h.agree (rest t A B), row4989 h.agree (rest t A B)⟩, ⟨row4994 h.agree (rest t A B), row5003 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5014 h.agree (rest t A B), row5151 h.agree (rest t A B)⟩, ⟨row5161 h.agree (rest t A B), row5162 h.agree (rest t A B)⟩⟩, ⟨⟨row5283 h.agree (rest t A B), row5284 h.agree (rest t A B)⟩, ⟨row5392 h.agree (rest t A B), row5393 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5403 h.agree (rest t A B), row5404 h.agree (rest t A B)⟩, ⟨row5530 h.agree (rest t A B), row5545 h.agree (rest t A B)⟩⟩, ⟨⟨row5546 h.agree (rest t A B), row5685 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5686 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5687 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5688 h.agree (rest t A B), row5689 h.agree (rest t A B)⟩, ⟨row5690 h.agree (rest t A B), row5691 h.agree (rest t A B)⟩⟩, ⟨⟨row5692 h.agree (rest t A B), row5694 h.agree (rest t A B)⟩, ⟨row5700 h.agree (rest t A B), row5704 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5789 h.agree (rest t A B), row5790 h.agree (rest t A B)⟩, ⟨row5793 h.agree (rest t A B), row5794 h.agree (rest t A B)⟩⟩, ⟨⟨row5889 h.agree (rest t A B), row5890 h.agree (rest t A B)⟩, ⟨row5891 h.agree (rest t A B), row5892 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5895 h.agree (rest t A B), row5896 h.agree (rest t A B)⟩, ⟨row5897 h.agree (rest t A B), row5898 h.agree (rest t A B)⟩⟩, ⟨⟨row5900 h.agree (rest t A B), row5901 h.agree (rest t A B)⟩, ⟨row5902 h.agree (rest t A B), row5903 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5904 h.agree (rest t A B), row5905 h.agree (rest t A B)⟩, ⟨row5906 h.agree (rest t A B), row5908 h.agree (rest t A B)⟩⟩, ⟨⟨row5923 h.agree (rest t A B), row5927 h.agree (rest t A B)⟩, ⟨row6057 h.agree (rest t A B), row6058 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6060 h.agree (rest t A B), row6061 h.agree (rest t A B)⟩, ⟨row6062 h.agree (rest t A B), row6063 h.agree (rest t A B)⟩⟩, ⟨⟨row6064 h.agree (rest t A B), row6068 h.agree (rest t A B)⟩, ⟨row6077 h.agree (rest t A B), row6078 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6179 h.agree (rest t A B), row6180 h.agree (rest t A B)⟩, ⟨row6291 h.agree (rest t A B), row6292 h.agree (rest t A B)⟩⟩, ⟨⟨row6299 h.agree (rest t A B), row6300 h.agree (rest t A B)⟩, ⟨row6307 h.agree (rest t A B), row6405 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6406 h.agree (rest t A B), row6425 h.agree (rest t A B)⟩, ⟨row6426 h.agree (rest t A B), row6575 h.agree (rest t A B)⟩⟩, ⟨⟨row6576 h.agree (rest t A B), row6577 h.agree (rest t A B)⟩, ⟨row6578 h.agree (rest t A B), row6583 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6584 h.agree (rest t A B), row6683 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6684 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6685 h.agree (rest t A B)⟩⟩, ⟨⟨row6686 h.agree (rest t A B), row6691 h.agree (rest t A B)⟩, ⟨row6692 h.agree (rest t A B), row6694 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6779 h.agree (rest t A B), row6780 h.agree (rest t A B)⟩, ⟨row6796 h.agree (rest t A B), row6800 h.agree (rest t A B)⟩⟩, ⟨⟨row6934 h.agree (rest t A B), row6937 h.agree (rest t A B)⟩, ⟨row6938 h.agree (rest t A B), row6939 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6940 h.agree (rest t A B), row6963 h.agree (rest t A B)⟩, ⟨row6964 h.agree (rest t A B), row7038 h.agree (rest t A B)⟩⟩, ⟨⟨row7043 h.agree (rest t A B), row7044 h.agree (rest t A B)⟩, ⟨row7064 h.agree (rest t A B), row7145 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7146 h.agree (rest t A B), row7148 h.agree (rest t A B)⟩, ⟨row7149 h.agree (rest t A B), row7153 h.agree (rest t A B)⟩⟩, ⟨⟨row7154 h.agree (rest t A B), row7158 h.agree (rest t A B)⟩, ⟨row7186 h.agree (rest t A B), row7273 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7274 h.agree (rest t A B), row7275 h.agree (rest t A B)⟩, ⟨row7276 h.agree (rest t A B), row7279 h.agree (rest t A B)⟩⟩, ⟨⟨row7281 h.agree (rest t A B), row7282 h.agree (rest t A B)⟩, ⟨row7284 h.agree (rest t A B), row7285 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7290 h.agree (rest t A B), row7307 h.agree (rest t A B)⟩, ⟨row7362 h.agree (rest t A B), row7457 h.agree (rest t A B)⟩⟩, ⟨⟨row7458 h.agree (rest t A B), row7464 h.agree (rest t A B)⟩, ⟨row7585 h.agree (rest t A B), row7586 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7587 h.agree (rest t A B), row7588 h.agree (rest t A B)⟩, ⟨row7705 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7706 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row7713 h.agree (rest t A B), row7714 h.agree (rest t A B)⟩, ⟨row7804 h.agree (rest t A B), row7805 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7815 h.agree (rest t A B), row7937 h.agree (rest t A B)⟩, ⟨row7938 h.agree (rest t A B), row8015 h.agree (rest t A B)⟩⟩, ⟨⟨row8018 h.agree (rest t A B), row8029 h.agree (rest t A B)⟩, ⟨row8162 h.agree (rest t A B), row8173 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8298 h.agree (rest t A B), row8307 h.agree (rest t A B)⟩, ⟨row8445 h.agree (rest t A B), row8446 h.agree (rest t A B)⟩⟩, ⟨⟨row8447 h.agree (rest t A B), row8545 h.agree (rest t A B)⟩, ⟨row8546 h.agree (rest t A B), row8547 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8657 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8658 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8660 h.agree (rest t A B), row8661 h.agree (rest t A B)⟩⟩, ⟨⟨row8662 h.agree (rest t A B), row8666 h.agree (rest t A B)⟩, ⟨row8667 h.agree (rest t A B), row8673 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8775 h.agree (rest t A B), row8776 h.agree (rest t A B)⟩, ⟨row8778 h.agree (rest t A B), row8779 h.agree (rest t A B)⟩⟩, ⟨⟨row8780 h.agree (rest t A B), row8887 h.agree (rest t A B)⟩, ⟨row8888 h.agree (rest t A B), row8894 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8899 h.agree (rest t A B), row9031 h.agree (rest t A B)⟩, ⟨row9032 h.agree (rest t A B), row9039 h.agree (rest t A B)⟩⟩, ⟨⟨row9040 h.agree (rest t A B), row9127 h.agree (rest t A B)⟩, ⟨row9128 h.agree (rest t A B), row9141 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row9142 h.agree (rest t A B), row9147 h.agree (rest t A B)⟩, ⟨row9263 h.agree (rest t A B), row9264 h.agree (rest t A B)⟩⟩, ⟨⟨row9273 h.agree (rest t A B), row9274 h.agree (rest t A B)⟩, ⟨row9291 h.agree (rest t A B), row9399 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9400 h.agree (rest t A B), row9401 h.agree (rest t A B)⟩, ⟨row9527 h.agree (rest t A B), row9528 h.agree (rest t A B)⟩⟩, ⟨⟨row9595 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9596 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9597 h.agree (rest t A B), row9598 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9599 h.agree (rest t A B), row9600 h.agree (rest t A B)⟩, ⟨row9609 h.agree (rest t A B), row9681 h.agree (rest t A B)⟩⟩, ⟨⟨row9682 h.agree (rest t A B), row9687 h.agree (rest t A B)⟩, ⟨row9688 h.agree (rest t A B), row9689 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9714 h.agree (rest t A B), row9719 h.agree (rest t A B)⟩, ⟨row9799 h.agree (rest t A B), row9800 h.agree (rest t A B)⟩⟩, ⟨⟨row9805 h.agree (rest t A B), row9806 h.agree (rest t A B)⟩, ⟨row9809 h.agree (rest t A B), row9897 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9898 h.agree (rest t A B), row9903 h.agree (rest t A B)⟩, ⟨row9904 h.agree (rest t A B), row9905 h.agree (rest t A B)⟩⟩, ⟨⟨row10027 h.agree (rest t A B), row10028 h.agree (rest t A B)⟩, ⟨row10031 h.agree (rest t A B), row10032 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10043 h.agree (rest t A B), row10044 h.agree (rest t A B)⟩, ⟨row10141 h.agree (rest t A B), row10142 h.agree (rest t A B)⟩⟩, ⟨⟨row10143 h.agree (rest t A B), row10144 h.agree (rest t A B)⟩, ⟨row10147 h.agree (rest t A B), row10148 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10151 h.agree (rest t A B), row10157 h.agree (rest t A B)⟩, ⟨row10303 h.agree (rest t A B), row10304 h.agree (rest t A B)⟩⟩, ⟨⟨row10305 h.agree (rest t A B), row10306 h.agree (rest t A B)⟩, ⟨row10307 h.agree (rest t A B), row10313 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10318 h.agree (rest t A B), row10354 h.agree (rest t A B)⟩, ⟨row10421 h.agree (rest t A B), row10422 h.agree (rest t A B)⟩⟩, ⟨⟨row10424 h.agree (rest t A B), row10426 h.agree (rest t A B)⟩, ⟨row10433 h.agree (rest t A B), row10435 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10439 h.agree (rest t A B), row10531 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10532 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10533 h.agree (rest t A B)⟩⟩, ⟨⟨row10534 h.agree (rest t A B), row10539 h.agree (rest t A B)⟩, ⟨row10540 h.agree (rest t A B), row10559 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10560 h.agree (rest t A B), row10629 h.agree (rest t A B)⟩, ⟨row10630 h.agree (rest t A B), row10631 h.agree (rest t A B)⟩⟩, ⟨⟨row10632 h.agree (rest t A B), row10634 h.agree (rest t A B)⟩, ⟨row10636 h.agree (rest t A B), row10637 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10638 h.agree (rest t A B), row10641 h.agree (rest t A B)⟩, ⟨row10643 h.agree (rest t A B), row10644 h.agree (rest t A B)⟩⟩, ⟨⟨row10648 h.agree (rest t A B), row10651 h.agree (rest t A B)⟩, ⟨row10769 h.agree (rest t A B), row10770 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10771 h.agree (rest t A B), row10772 h.agree (rest t A B)⟩, ⟨row10773 h.agree (rest t A B), row10774 h.agree (rest t A B)⟩⟩, ⟨⟨row10781 h.agree (rest t A B), row10815 h.agree (rest t A B)⟩, ⟨row10873 h.agree (rest t A B), row10874 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10875 h.agree (rest t A B), row10876 h.agree (rest t A B)⟩, ⟨row10878 h.agree (rest t A B), row10879 h.agree (rest t A B)⟩⟩, ⟨⟨row10882 h.agree (rest t A B), row10887 h.agree (rest t A B)⟩, ⟨row10899 h.agree (rest t A B), row10900 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11001 h.agree (rest t A B), row11002 h.agree (rest t A B)⟩, ⟨row11007 h.agree (rest t A B), row11008 h.agree (rest t A B)⟩⟩, ⟨⟨row11013 h.agree (rest t A B), row11014 h.agree (rest t A B)⟩, ⟨row11103 h.agree (rest t A B), row11104 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11105 h.agree (rest t A B), row11106 h.agree (rest t A B)⟩, ⟨row11113 h.agree (rest t A B), row11114 h.agree (rest t A B)⟩⟩, ⟨⟨row11130 h.agree (rest t A B), row11131 h.agree (rest t A B)⟩, ⟨row11265 h.agree (rest t A B), row11266 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11267 h.agree (rest t A B), row11268 h.agree (rest t A B)⟩, ⟨row11269 h.agree (rest t A B), row11270 h.agree (rest t A B)⟩⟩, ⟨⟨row11377 h.agree (rest t A B), row11378 h.agree (rest t A B)⟩, ⟨row11379 h.agree (rest t A B), row11380 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row11489 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11490 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11501 h.agree (rest t A B), row11502 h.agree (rest t A B)⟩⟩, ⟨⟨row11503 h.agree (rest t A B), row11504 h.agree (rest t A B)⟩, ⟨row11598 h.agree (rest t A B), row11603 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11604 h.agree (rest t A B), row11605 h.agree (rest t A B)⟩, ⟨row11606 h.agree (rest t A B), row11702 h.agree (rest t A B)⟩⟩, ⟨⟨row11711 h.agree (rest t A B), row11712 h.agree (rest t A B)⟩, ⟨row11713 h.agree (rest t A B), row11714 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11841 h.agree (rest t A B), row11842 h.agree (rest t A B)⟩, ⟨row11843 h.agree (rest t A B), row11844 h.agree (rest t A B)⟩⟩, ⟨⟨row11941 h.agree (rest t A B), row11942 h.agree (rest t A B)⟩, ⟨row11943 h.agree (rest t A B), row11944 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12089 h.agree (rest t A B), row12090 h.agree (rest t A B)⟩, ⟨row12092 h.agree (rest t A B), row12106 h.agree (rest t A B)⟩⟩, ⟨⟨row12233 h.agree (rest t A B), row12234 h.agree (rest t A B)⟩, ⟨row12236 h.agree (rest t A B), row12247 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12248 h.agree (rest t A B), row12384 h.agree (rest t A B)⟩, ⟨row12391 h.agree (rest t A B), row12392 h.agree (rest t A B)⟩⟩, ⟨⟨row12481 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12482 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12487 h.agree (rest t A B), row12488 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12591 h.agree (rest t A B), row12592 h.agree (rest t A B)⟩, ⟨row12729 h.agree (rest t A B), row12730 h.agree (rest t A B)⟩⟩, ⟨⟨row12737 h.agree (rest t A B), row12738 h.agree (rest t A B)⟩, ⟨row12825 h.agree (rest t A B), row12826 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12933 h.agree (rest t A B), row12934 h.agree (rest t A B)⟩, ⟨row12941 h.agree (rest t A B), row12942 h.agree (rest t A B)⟩⟩, ⟨⟨row12953 h.agree (rest t A B), row13059 h.agree (rest t A B)⟩, ⟨row13061 h.agree (rest t A B), row13062 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13074 h.agree (rest t A B), row13104 h.agree (rest t A B)⟩, ⟨row13239 h.agree (rest t A B), row13240 h.agree (rest t A B)⟩⟩, ⟨⟨row13249 h.agree (rest t A B), row13250 h.agree (rest t A B)⟩, ⟨row13377 h.agree (rest t A B), row13381 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13384 h.agree (rest t A B), row13385 h.agree (rest t A B)⟩, ⟨row13386 h.agree (rest t A B), row13392 h.agree (rest t A B)⟩⟩, ⟨⟨row13489 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13490 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13491 h.agree (rest t A B), row13492 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13493 h.agree (rest t A B), row13511 h.agree (rest t A B)⟩, ⟨row13512 h.agree (rest t A B), row13587 h.agree (rest t A B)⟩⟩, ⟨⟨row13588 h.agree (rest t A B), row13593 h.agree (rest t A B)⟩, ⟨row13687 h.agree (rest t A B), row13688 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13707 h.agree (rest t A B), row13708 h.agree (rest t A B)⟩, ⟨row13783 h.agree (rest t A B), row13784 h.agree (rest t A B)⟩⟩, ⟨⟨row13795 h.agree (rest t A B), row13798 h.agree (rest t A B)⟩, ⟨row13943 h.agree (rest t A B), row13944 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13966 h.agree (rest t A B), row14009 h.agree (rest t A B)⟩, ⟨row14063 h.agree (rest t A B), row14064 h.agree (rest t A B)⟩⟩, ⟨⟨row14065 h.agree (rest t A B), row14066 h.agree (rest t A B)⟩, ⟨row14067 h.agree (rest t A B), row14068 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14069 h.agree (rest t A B), row14073 h.agree (rest t A B)⟩, ⟨row14080 h.agree (rest t A B), row14111 h.agree (rest t A B)⟩⟩, ⟨⟨row14181 h.agree (rest t A B), row14182 h.agree (rest t A B)⟩, ⟨row14183 h.agree (rest t A B), row14184 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14191 h.agree (rest t A B), row14192 h.agree (rest t A B)⟩, ⟨row14211 h.agree (rest t A B), row14214 h.agree (rest t A B)⟩⟩, ⟨⟨row14263 h.agree (rest t A B), row14311 h.agree (rest t A B)⟩, ⟨row14313 h.agree (rest t A B), row14314 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14317 h.agree (rest t A B), row14325 h.agree (rest t A B)⟩, ⟨row14326 h.agree (rest t A B), row14329 h.agree (rest t A B)⟩⟩, ⟨⟨row14330 h.agree (rest t A B), row14335 h.agree (rest t A B)⟩, ⟨row14337 h.agree (rest t A B), row14341 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14411 h.agree (rest t A B), row14489 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14490 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14491 h.agree (rest t A B)⟩⟩, ⟨⟨row14492 h.agree (rest t A B), row14497 h.agree (rest t A B)⟩, ⟨row14499 h.agree (rest t A B), row14500 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row14585 h.agree (rest t A B), row14586 h.agree (rest t A B)⟩, ⟨row14589 h.agree (rest t A B), row14590 h.agree (rest t A B)⟩⟩, ⟨⟨row14591 h.agree (rest t A B), row14592 h.agree (rest t A B)⟩, ⟨row14609 h.agree (rest t A B), row14685 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14686 h.agree (rest t A B), row14701 h.agree (rest t A B)⟩, ⟨row14703 h.agree (rest t A B), row14704 h.agree (rest t A B)⟩⟩, ⟨⟨row14841 h.agree (rest t A B), row14849 h.agree (rest t A B)⟩, ⟨row14850 h.agree (rest t A B), row14951 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14952 h.agree (rest t A B), row14955 h.agree (rest t A B)⟩, ⟨row14957 h.agree (rest t A B), row15079 h.agree (rest t A B)⟩⟩, ⟨⟨row15080 h.agree (rest t A B), row15085 h.agree (rest t A B)⟩, ⟨row15091 h.agree (rest t A B), row15207 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15209 h.agree (rest t A B), row15213 h.agree (rest t A B)⟩, ⟨row15215 h.agree (rest t A B), row15221 h.agree (rest t A B)⟩⟩, ⟨⟨row15222 h.agree (rest t A B), row15225 h.agree (rest t A B)⟩, ⟨row15233 h.agree (rest t A B), row15252 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15391 h.agree (rest t A B), row15397 h.agree (rest t A B)⟩, ⟨row15398 h.agree (rest t A B), row15401 h.agree (rest t A B)⟩⟩, ⟨⟨row15408 h.agree (rest t A B), row15419 h.agree (rest t A B)⟩, ⟨row15511 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15512 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row15513 h.agree (rest t A B), row15514 h.agree (rest t A B)⟩, ⟨row15517 h.agree (rest t A B), row15518 h.agree (rest t A B)⟩⟩, ⟨⟨row15519 h.agree (rest t A B), row15520 h.agree (rest t A B)⟩, ⟨row15521 h.agree (rest t A B), row15522 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15615 h.agree (rest t A B), row15616 h.agree (rest t A B)⟩, ⟨row15617 h.agree (rest t A B), row15618 h.agree (rest t A B)⟩⟩, ⟨⟨row15621 h.agree (rest t A B), row15622 h.agree (rest t A B)⟩, ⟨row15623 h.agree (rest t A B), row15624 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15628 h.agree (rest t A B), row15629 h.agree (rest t A B)⟩, ⟨row15630 h.agree (rest t A B), row15648 h.agree (rest t A B)⟩⟩, ⟨⟨row15783 h.agree (rest t A B), row15784 h.agree (rest t A B)⟩, ⟨row15789 h.agree (rest t A B), row15790 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15817 h.agree (rest t A B), row15818 h.agree (rest t A B)⟩, ⟨row15883 h.agree (rest t A B), row15884 h.agree (rest t A B)⟩⟩, ⟨⟨row15885 h.agree (rest t A B), row15887 h.agree (rest t A B)⟩, ⟨row15888 h.agree (rest t A B), row15893 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15895 h.agree (rest t A B), row15896 h.agree (rest t A B)⟩, ⟨row15900 h.agree (rest t A B), row16005 h.agree (rest t A B)⟩⟩, ⟨⟨row16006 h.agree (rest t A B), row16007 h.agree (rest t A B)⟩, ⟨row16008 h.agree (rest t A B), row16013 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16117 h.agree (rest t A B), row16118 h.agree (rest t A B)⟩, ⟨row16135 h.agree (rest t A B), row16136 h.agree (rest t A B)⟩⟩, ⟨⟨row16139 h.agree (rest t A B), row16140 h.agree (rest t A B)⟩, ⟨row16159 h.agree (rest t A B), row16287 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16288 h.agree (rest t A B), row16293 h.agree (rest t A B)⟩, ⟨row16294 h.agree (rest t A B), row16303 h.agree (rest t A B)⟩⟩, ⟨⟨row16306 h.agree (rest t A B), row16401 h.agree (rest t A B)⟩, ⟨row16402 h.agree (rest t A B), row16403 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16407 h.agree (rest t A B), row16408 h.agree (rest t A B)⟩, ⟨row16424 h.agree (rest t A B), row16509 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16510 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16511 h.agree (rest t A B)⟩, ⟨row16517 h.agree (rest t A B), row16518 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16613 h.agree (rest t A B), row16614 h.agree (rest t A B)⟩, ⟨row16615 h.agree (rest t A B), row16725 h.agree (rest t A B)⟩⟩, ⟨⟨row16726 h.agree (rest t A B), row16804 h.agree (rest t A B)⟩, ⟨row16813 h.agree (rest t A B), row16937 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16938 h.agree (rest t A B), row16967 h.agree (rest t A B)⟩, ⟨row17073 h.agree (rest t A B), row17083 h.agree (rest t A B)⟩⟩, ⟨⟨row17084 h.agree (rest t A B), row17231 h.agree (rest t A B)⟩, ⟨row17232 h.agree (rest t A B), row17233 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17327 h.agree (rest t A B), row17328 h.agree (rest t A B)⟩, ⟨row17329 h.agree (rest t A B), row17461 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17462 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17473 h.agree (rest t A B)⟩, ⟨row17474 h.agree (rest t A B), row17476 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row17568 h.agree (rest t A B), row17576 h.agree (rest t A B)⟩, ⟨row17577 h.agree (rest t A B), row17578 h.agree (rest t A B)⟩⟩, ⟨⟨row17673 h.agree (rest t A B), row17674 h.agree (rest t A B)⟩, ⟨row17683 h.agree (rest t A B), row17684 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17688 h.agree (rest t A B), row17813 h.agree (rest t A B)⟩, ⟨row17814 h.agree (rest t A B), row17816 h.agree (rest t A B)⟩⟩, ⟨⟨row17914 h.agree (rest t A B), row17915 h.agree (rest t A B)⟩, ⟨row17916 h.agree (rest t A B), row17918 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17939 h.agree (rest t A B), row18061 h.agree (rest t A B)⟩, ⟨row18062 h.agree (rest t A B), row18063 h.agree (rest t A B)⟩⟩, ⟨⟨row18067 h.agree (rest t A B), row18070 h.agree (rest t A B)⟩, ⟨row18072 h.agree (rest t A B), row18075 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18076 h.agree (rest t A B), row18205 h.agree (rest t A B)⟩, ⟨row18206 h.agree (rest t A B), row18208 h.agree (rest t A B)⟩⟩, ⟨⟨row18212 h.agree (rest t A B), row18226 h.agree (rest t A B)⟩, ⟨row18232 h.agree (rest t A B), row18233 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18355 h.agree (rest t A B), row18356 h.agree (rest t A B)⟩, ⟨row18363 h.agree (rest t A B), row18364 h.agree (rest t A B)⟩⟩, ⟨⟨row18453 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18454 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18455 h.agree (rest t A B), row18456 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18461 h.agree (rest t A B), row18462 h.agree (rest t A B)⟩, ⟨row18483 h.agree (rest t A B), row18551 h.agree (rest t A B)⟩⟩, ⟨⟨row18552 h.agree (rest t A B), row18553 h.agree (rest t A B)⟩, ⟨row18554 h.agree (rest t A B), row18560 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18561 h.agree (rest t A B), row18569 h.agree (rest t A B)⟩, ⟨row18572 h.agree (rest t A B), row18577 h.agree (rest t A B)⟩⟩, ⟨⟨row18578 h.agree (rest t A B), row18691 h.agree (rest t A B)⟩, ⟨row18692 h.agree (rest t A B), row18693 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18694 h.agree (rest t A B), row18695 h.agree (rest t A B)⟩, ⟨row18696 h.agree (rest t A B), row18697 h.agree (rest t A B)⟩⟩, ⟨⟨row18698 h.agree (rest t A B), row18699 h.agree (rest t A B)⟩, ⟨row18700 h.agree (rest t A B), row18704 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row18737 h.agree (rest t A B), row18795 h.agree (rest t A B)⟩, ⟨row18796 h.agree (rest t A B), row18797 h.agree (rest t A B)⟩⟩, ⟨⟨row18799 h.agree (rest t A B), row18800 h.agree (rest t A B)⟩, ⟨row18802 h.agree (rest t A B), row18805 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18806 h.agree (rest t A B), row18807 h.agree (rest t A B)⟩, ⟨row18813 h.agree (rest t A B), row18818 h.agree (rest t A B)⟩⟩, ⟨⟨row18822 h.agree (rest t A B), row18923 h.agree (rest t A B)⟩, ⟨row18924 h.agree (rest t A B), row18927 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18928 h.agree (rest t A B), row18935 h.agree (rest t A B)⟩, ⟨row19025 h.agree (rest t A B), row19026 h.agree (rest t A B)⟩⟩, ⟨⟨row19027 h.agree (rest t A B), row19033 h.agree (rest t A B)⟩, ⟨row19034 h.agree (rest t A B), row19051 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19052 h.agree (rest t A B), row19187 h.agree (rest t A B)⟩, ⟨row19188 h.agree (rest t A B), row19190 h.agree (rest t A B)⟩⟩, ⟨⟨row19193 h.agree (rest t A B), row19194 h.agree (rest t A B)⟩, ⟨row19299 h.agree (rest t A B), row19300 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19301 h.agree (rest t A B), row19302 h.agree (rest t A B)⟩, ⟨row19411 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19412 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19413 h.agree (rest t A B), row19414 h.agree (rest t A B)⟩, ⟨row19415 h.agree (rest t A B), row19416 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19424 h.agree (rest t A B), row19430 h.agree (rest t A B)⟩, ⟨row19495 h.agree (rest t A B), row19496 h.agree (rest t A B)⟩⟩, ⟨⟨row19503 h.agree (rest t A B), row19504 h.agree (rest t A B)⟩, ⟨row19506 h.agree (rest t A B), row19615 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19616 h.agree (rest t A B), row19621 h.agree (rest t A B)⟩, ⟨row19622 h.agree (rest t A B), row19623 h.agree (rest t A B)⟩⟩, ⟨⟨row19624 h.agree (rest t A B), row19714 h.agree (rest t A B)⟩, ⟨row19719 h.agree (rest t A B), row19720 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19721 h.agree (rest t A B), row19722 h.agree (rest t A B)⟩, ⟨row19843 h.agree (rest t A B), row19844 h.agree (rest t A B)⟩⟩, ⟨⟨row19847 h.agree (rest t A B), row19848 h.agree (rest t A B)⟩, ⟨row19860 h.agree (rest t A B), row19895 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row19957 h.agree (rest t A B), row19959 h.agree (rest t A B)⟩, ⟨row19960 h.agree (rest t A B), row19962 h.agree (rest t A B)⟩⟩, ⟨⟨row19964 h.agree (rest t A B), row19967 h.agree (rest t A B)⟩, ⟨row19968 h.agree (rest t A B), row19971 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20119 h.agree (rest t A B), row20120 h.agree (rest t A B)⟩, ⟨row20124 h.agree (rest t A B), row20130 h.agree (rest t A B)⟩⟩, ⟨⟨row20237 h.agree (rest t A B), row20238 h.agree (rest t A B)⟩, ⟨row20239 h.agree (rest t A B), row20240 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20246 h.agree (rest t A B), row20247 h.agree (rest t A B)⟩, ⟨row20347 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20348 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row20350 h.agree (rest t A B), row20352 h.agree (rest t A B)⟩, ⟨row20375 h.agree (rest t A B), row20466 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20467 h.agree (rest t A B), row20470 h.agree (rest t A B)⟩, ⟨row20576 h.agree (rest t A B), row20585 h.agree (rest t A B)⟩⟩, ⟨⟨row20586 h.agree (rest t A B), row20721 h.agree (rest t A B)⟩, ⟨row20722 h.agree (rest t A B), row20730 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20818 h.agree (rest t A B), row20831 h.agree (rest t A B)⟩, ⟨row20832 h.agree (rest t A B), row20834 h.agree (rest t A B)⟩⟩, ⟨⟨row20953 h.agree (rest t A B), row20954 h.agree (rest t A B)⟩, ⟨row20962 h.agree (rest t A B), row21089 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21090 h.agree (rest t A B), row21094 h.agree (rest t A B)⟩, ⟨row21217 h.agree (rest t A B), row21218 h.agree (rest t A B)⟩⟩, ⟨⟨row21220 h.agree (rest t A B), row21285 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row21286 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22161 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22162 h.agree (rest t A B), row22255 h.agree (rest t A B)⟩, ⟨row22256 h.agree (rest t A B), row22329 h.agree (rest t A B)⟩⟩, ⟨⟨row22330 h.agree (rest t A B), row22460 h.agree (rest t A B)⟩, ⟨row22467 h.agree (rest t A B), row22468 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22580 h.agree (rest t A B), row22601 h.agree (rest t A B)⟩, ⟨row22602 h.agree (rest t A B), row22726 h.agree (rest t A B)⟩⟩, ⟨⟨row22731 h.agree (rest t A B), row22732 h.agree (rest t A B)⟩, ⟨row22837 h.agree (rest t A B), row22838 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row22858 h.agree (rest t A B), row22973 h.agree (rest t A B)⟩, ⟨row22974 h.agree (rest t A B), row22998 h.agree (rest t A B)⟩⟩, ⟨⟨row23085 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23086 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23093 h.agree (rest t A B), row23094 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23175 h.agree (rest t A B), row23176 h.agree (rest t A B)⟩, ⟨row23180 h.agree (rest t A B), row23261 h.agree (rest t A B)⟩⟩, ⟨⟨row23266 h.agree (rest t A B), row23267 h.agree (rest t A B)⟩, ⟨row23268 h.agree (rest t A B), row23369 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23371 h.agree (rest t A B), row23372 h.agree (rest t A B)⟩, ⟨row23521 h.agree (rest t A B), row23522 h.agree (rest t A B)⟩⟩, ⟨⟨row23523 h.agree (rest t A B), row23619 h.agree (rest t A B)⟩, ⟨row23620 h.agree (rest t A B), row23771 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23772 h.agree (rest t A B), row23871 h.agree (rest t A B)⟩, ⟨row23897 h.agree (rest t A B), row23898 h.agree (rest t A B)⟩⟩, ⟨⟨row23997 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23998 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24000 h.agree (rest t A B), row24005 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24006 h.agree (rest t A B), row24087 h.agree (rest t A B)⟩, ⟨row24089 h.agree (rest t A B), row24090 h.agree (rest t A B)⟩⟩, ⟨⟨row24173 h.agree (rest t A B), row24174 h.agree (rest t A B)⟩, ⟨row24269 h.agree (rest t A B), row24270 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24403 h.agree (rest t A B), row24404 h.agree (rest t A B)⟩, ⟨row24408 h.agree (rest t A B), row24511 h.agree (rest t A B)⟩⟩, ⟨⟨row24513 h.agree (rest t A B), row24514 h.agree (rest t A B)⟩, ⟨row24528 h.agree (rest t A B), row24664 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24681 h.agree (rest t A B), row24682 h.agree (rest t A B)⟩, ⟨row24781 h.agree (rest t A B), row24782 h.agree (rest t A B)⟩⟩, ⟨⟨row24807 h.agree (rest t A B), row24808 h.agree (rest t A B)⟩, ⟨row24909 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24910 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row24912 h.agree (rest t A B), row24928 h.agree (rest t A B)⟩, ⟨row25024 h.agree (rest t A B), row25096 h.agree (rest t A B)⟩⟩, ⟨⟨row25124 h.agree (rest t A B), row25250 h.agree (rest t A B)⟩, ⟨row25262 h.agree (rest t A B), row25372 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row25510 h.agree (rest t A B), row25606 h.agree (rest t A B)⟩, ⟨row25624 h.agree (rest t A B), row25626 h.agree (rest t A B)⟩⟩, ⟨⟨row25628 h.agree (rest t A B), row25742 h.agree (rest t A B)⟩, ⟨row25744 h.agree (rest t A B), row25854 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row25855 h.agree (rest t A B), row25873 h.agree (rest t A B)⟩, ⟨row25874 h.agree (rest t A B), row25969 h.agree (rest t A B)⟩⟩, ⟨⟨row25970 h.agree (rest t A B), row26079 h.agree (rest t A B)⟩, ⟨row26085 h.agree (rest t A B), row26086 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26183 h.agree (rest t A B), row26184 h.agree (rest t A B)⟩, ⟨row26187 h.agree (rest t A B), row26323 h.agree (rest t A B)⟩⟩, ⟨⟨row26324 h.agree (rest t A B), row26427 h.agree (rest t A B)⟩, ⟨row26433 h.agree (rest t A B), row26436 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26581 h.agree (rest t A B), row26582 h.agree (rest t A B)⟩, ⟨row26689 h.agree (rest t A B), row26709 h.agree (rest t A B)⟩⟩, ⟨⟨row26710 h.agree (rest t A B), row26817 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row26818 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26825 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26827 h.agree (rest t A B), row26828 h.agree (rest t A B)⟩, ⟨row26838 h.agree (rest t A B), row26902 h.agree (rest t A B)⟩⟩, ⟨⟨row26911 h.agree (rest t A B), row26912 h.agree (rest t A B)⟩, ⟨row26987 h.agree (rest t A B), row26988 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26993 h.agree (rest t A B), row26994 h.agree (rest t A B)⟩, ⟨row27095 h.agree (rest t A B), row27096 h.agree (rest t A B)⟩⟩, ⟨⟨row27202 h.agree (rest t A B), row27203 h.agree (rest t A B)⟩, ⟨row27223 h.agree (rest t A B), row27329 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27330 h.agree (rest t A B), row27447 h.agree (rest t A B)⟩, ⟨row27448 h.agree (rest t A B), row27472 h.agree (rest t A B)⟩⟩, ⟨⟨row27587 h.agree (rest t A B), row27588 h.agree (rest t A B)⟩, ⟨row27589 h.agree (rest t A B), row27590 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27679 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27680 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row27688 h.agree (rest t A B), row27774 h.agree (rest t A B)⟩⟩, ⟨⟨row27850 h.agree (rest t A B), row27852 h.agree (rest t A B)⟩, ⟨row27976 h.agree (rest t A B), row28098 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row28204 h.agree (rest t A B), row28206 h.agree (rest t A B)⟩, ⟨row28312 h.agree (rest t A B), row28334 h.agree (rest t A B)⟩⟩, ⟨⟨row28454 h.agree (rest t A B), row28542 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row28549 h.agree (rest t A B), row28550 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28551 h.agree (rest t A B), row28552 h.agree (rest t A B)⟩, ⟨row28625 h.agree (rest t A B), row28626 h.agree (rest t A B)⟩⟩, ⟨⟨row28627 h.agree (rest t A B), row28628 h.agree (rest t A B)⟩, ⟨row28645 h.agree (rest t A B), row28646 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row28649 h.agree (rest t A B), row28650 h.agree (rest t A B)⟩, ⟨row28745 h.agree (rest t A B), row28746 h.agree (rest t A B)⟩⟩, ⟨⟨row28751 h.agree (rest t A B), row28752 h.agree (rest t A B)⟩, ⟨row28756 h.agree (rest t A B), row28853 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28854 h.agree (rest t A B), row28855 h.agree (rest t A B)⟩, ⟨row28856 h.agree (rest t A B), row28858 h.agree (rest t A B)⟩⟩, ⟨⟨row28860 h.agree (rest t A B), row28861 h.agree (rest t A B)⟩, ⟨row28864 h.agree (rest t A B), row28969 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row28970 h.agree (rest t A B), row28971 h.agree (rest t A B)⟩, ⟨row28972 h.agree (rest t A B), row28973 h.agree (rest t A B)⟩⟩, ⟨⟨row28974 h.agree (rest t A B), row28978 h.agree (rest t A B)⟩, ⟨row28983 h.agree (rest t A B), row28984 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29067 h.agree (rest t A B), row29068 h.agree (rest t A B)⟩, ⟨row29069 h.agree (rest t A B), row29070 h.agree (rest t A B)⟩⟩, ⟨⟨row29073 h.agree (rest t A B), row29074 h.agree (rest t A B)⟩, ⟨row29075 h.agree (rest t A B), row29076 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29080 h.agree (rest t A B), row29088 h.agree (rest t A B)⟩, ⟨row29089 h.agree (rest t A B), row29090 h.agree (rest t A B)⟩⟩, ⟨⟨row29191 h.agree (rest t A B), row29192 h.agree (rest t A B)⟩, ⟨row29201 h.agree (rest t A B), row29202 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29203 h.agree (rest t A B), row29204 h.agree (rest t A B)⟩, ⟨row29317 h.agree (rest t A B), row29318 h.agree (rest t A B)⟩⟩, ⟨⟨row29319 h.agree (rest t A B), row29323 h.agree (rest t A B)⟩, ⟨row29324 h.agree (rest t A B), row29417 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row29418 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row29425 h.agree (rest t A B)⟩, ⟨row29426 h.agree (rest t A B), row29427 h.agree (rest t A B)⟩⟩, ⟨⟨row29428 h.agree (rest t A B), row29501 h.agree (rest t A B)⟩, ⟨row29502 h.agree (rest t A B), row29503 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29504 h.agree (rest t A B), row29522 h.agree (rest t A B)⟩, ⟨row29523 h.agree (rest t A B), row29524 h.agree (rest t A B)⟩⟩, ⟨⟨row29622 h.agree (rest t A B), row29623 h.agree (rest t A B)⟩, ⟨row29624 h.agree (rest t A B), row29631 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29719 h.agree (rest t A B), row29720 h.agree (rest t A B)⟩, ⟨row29721 h.agree (rest t A B), row29843 h.agree (rest t A B)⟩⟩, ⟨⟨row29849 h.agree (rest t A B), row29850 h.agree (rest t A B)⟩, ⟨row29853 h.agree (rest t A B), row29951 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29952 h.agree (rest t A B), row29953 h.agree (rest t A B)⟩, ⟨row29961 h.agree (rest t A B), row30067 h.agree (rest t A B)⟩⟩, ⟨⟨row30077 h.agree (rest t A B), row30078 h.agree (rest t A B)⟩, ⟨row30079 h.agree (rest t A B), row30080 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row30195 h.agree (rest t A B), row30196 h.agree (rest t A B)⟩, ⟨row30197 h.agree (rest t A B), row30198 h.agree (rest t A B)⟩⟩, ⟨⟨row30293 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30294 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c30295 h, c30296 h⟩⟩⟩, ⟨⟨⟨c30297, c30299⟩, ⟨c30300, c30306⟩⟩, ⟨⟨c30308, c30310⟩, ⟨c30311 h, c30312⟩⟩⟩⟩, ⟨⟨⟨⟨c30314, c30318⟩, ⟨c30321, c30323⟩⟩, ⟨⟨c30325, c30326 h⟩, ⟨c30327 h, c30330⟩⟩⟩, ⟨⟨⟨c30331, c30337⟩, ⟨c30338 h, c30339⟩⟩, ⟨⟨c30340 h, c30341⟩, ⟨c30342 h, c30343⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c30345, c30348⟩, ⟨c30349, c30353 h⟩⟩, ⟨⟨c30355 h, c30356⟩, ⟨c30357 h, c30358 h⟩⟩⟩, ⟨⟨⟨c30359, c30361⟩, ⟨c30362, c30368⟩⟩, ⟨⟨c30370, c30372⟩, ⟨c30373 h, c30374⟩⟩⟩⟩, ⟨⟨⟨⟨c30383, c30385⟩, ⟨c30387, c30388 h⟩⟩, ⟨⟨c30389 h, c30390⟩, ⟨c30391, c30392⟩⟩⟩, ⟨⟨⟨c30393, c30399⟩, ⟨c30400 h, c30401⟩⟩, ⟨⟨c30402 h, c30403⟩, ⟨c30404 h, c30405⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30427 h, c30428 h⟩, ⟨c30430, c30434⟩⟩, ⟨⟨c30438, c30440⟩, ⟨c30442, c30443 h⟩⟩⟩, ⟨⟨⟨c30444, c30446⟩, ⟨c30447, c30450⟩⟩, ⟨⟨c30458 h, c30459 h⟩, ⟨c30460, c30461⟩⟩⟩⟩, ⟨⟨⟨⟨c30465, c30469⟩, ⟨c30471, c30473⟩⟩, ⟨⟨c30474 h, c30475⟩, ⟨c30476, c30477⟩⟩⟩, ⟨⟨⟨c30478, c30480⟩, ⟨c30481, c30482⟩⟩, ⟨⟨c30484, c30486⟩, ⟨c30488, c30489 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c30491 h, c30501 h⟩, ⟨c30502 h, c30503 h⟩⟩, ⟨⟨c30505 h, c30506 h⟩, ⟨c30507, c30508⟩⟩⟩, ⟨⟨⟨c30512, c30516⟩, ⟨c30518, c30520⟩⟩, ⟨⟨c30521 h, c30522⟩, ⟨c30524, c30528⟩⟩⟩⟩, ⟨⟨⟨⟨c30531, c30533⟩, ⟨c30535, c30536 h⟩⟩, ⟨⟨c30537 h, c30538⟩, ⟨c30539, c30543⟩⟩⟩, ⟨⟨⟨c30552 h, c30553⟩, ⟨c30555, c30556⟩⟩, ⟨⟨c30559, c30560⟩, ⟨c30562, c30564⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30566, c30575 h⟩, ⟨c30576 h, c30577 h⟩⟩, ⟨⟨c30578 h, c30584⟩, ⟨c30586, c30588⟩⟩⟩, ⟨⟨⟨c30591, c30592⟩, ⟨c30595 h, c30598 h⟩⟩, ⟨⟨c30600, c30607⟩, ⟨c30614, c30618⟩⟩⟩⟩, ⟨⟨⟨⟨c30620, c30622⟩, ⟨c30624, c30628 h⟩⟩, ⟨⟨c30629 h, c30631⟩, ⟨c30633, c30635⟩⟩⟩, ⟨⟨⟨c30638, c30667⟩, ⟨c30669, c30671⟩⟩, ⟨⟨c30675 h, c30678⟩, ⟨c30680, c30682⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c30685, c30686⟩, ⟨c30689 h, c30692 h⟩⟩, ⟨⟨c30694, c30701⟩, ⟨c30708, c30712⟩⟩⟩, ⟨⟨⟨c30713, c30714⟩, ⟨c30716, c30718⟩⟩, ⟨⟨c30721 h, c30722 h⟩, ⟨c30723 h, c30725⟩⟩⟩⟩, ⟨⟨⟨⟨c30727, c30729⟩, ⟨c30732, c30733⟩⟩, ⟨⟨c30736 h, c30738⟩, ⟨c30739 h, c30741⟩⟩⟩, ⟨⟨⟨c30742 h, c30746⟩, ⟨c30748, c30753⟩⟩, ⟨⟨c30755, c30759⟩, ⟨c30760, c30761⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c30763, c30765⟩, ⟨c30768 h, c30769 h⟩⟩, ⟨⟨c30770 h, c30772⟩, ⟨c30774, c30779⟩⟩⟩, ⟨⟨⟨c30780, c30783 h⟩, ⟨c30785, c30789 h⟩⟩, ⟨⟨c30793, c30800⟩, ⟨c30806, c30808⟩⟩⟩⟩, ⟨⟨⟨⟨c30810, c30816 h⟩, ⟨c30819, c30821⟩⟩, ⟨⟨c30826, c30855⟩, ⟨c30857, c30863 h⟩⟩⟩, ⟨⟨⟨c30865, c30866⟩, ⟨c30868, c30869⟩⟩, ⟨⟨c30870, c30873 h⟩, ⟨c30874 h, c30875 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c30876, c30877⟩, ⟨c30879, c30880⟩⟩, ⟨⟨c30881, c30884 h⟩, ⟨c30885 h, c30886 h⟩⟩⟩, ⟨⟨⟨c30887, c30888⟩, ⟨c30890, c30891⟩⟩, ⟨⟨c30892, c30895 h⟩, ⟨c30896 h, c30897 h⟩⟩⟩⟩, ⟨⟨⟨⟨c30898, c30899⟩, ⟨c30901, c30902⟩⟩, ⟨⟨c30903, c30906 h⟩, ⟨c30907 h, c30908 h⟩⟩⟩, ⟨⟨⟨c30912, c30917⟩, ⟨c30948, c30954 h⟩⟩, ⟨⟨c30957, c30964⟩, ⟨c30992, c30993⟩⟩⟩⟩⟩, ⟨⟨c30995, c30997⟩, c31001 h⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble35629
