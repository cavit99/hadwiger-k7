import Section6Pilot.Attach102182
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch12
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble102182
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask102182 Attach102182 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 703 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,6⟩
  | 704 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 2
  | 705 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 5
  | 706 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,2,5⟩
  | 709 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,6⟩
  | 710 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 2
  | 711 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 5
  | 712 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,2,5⟩
  | 713 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 4
  | 714 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 6
  | 715 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,4,5⟩
  | 716 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 2
  | 717 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 6
  | 718 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,6⟩
  | 721 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,4,5⟩
  | 722 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 2
  | 723 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 6
  | 724 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,6⟩
  | 725 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 4
  | 726 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 5
  | 727 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩
  | 728 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 2
  | 729 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 5
  | 733 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩
  | 736 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩
  | 742 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩
  | 745 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩
  | 746 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2
  | 747 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6
  | 751 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,1⟩
  | 754 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,0⟩
  | 755 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 1
  | 756 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 4
  | 757 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,1⟩
  | 760 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,0⟩
  | 763 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,1⟩
  | 764 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,1⟩ 0
  | 765 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,1⟩ 4
  | 766 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,0⟩
  | 769 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,1⟩
  | 770 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 0
  | 771 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 4
  | 772 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,0⟩
  | 773 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,0⟩ 1
  | 774 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,0⟩ 3
  | 775 => endFull t A B {0,1,3} {2,5,6} 4 2
  | 782 => ordFull t A {0,1,3} {2,5,6} 4 5
  | 783 => ordFull t A {0,1,3} {2,5,6} 4 6
  | 784 => endFull t B A {0,1,3} {2,5,6} 4 2
  | 785 => endC1 t A {0,1,3} {2,5,6} 4 2
  | 786 => endC2 t B A {0,1,3} {2,5,6} 4 2 0
  | 787 => endC2 t B A {0,1,3} {2,5,6} 4 2 1
  | 788 => endC2 t B A {0,1,3} {2,5,6} 4 2 3
  | 789 => False
  | 790 => endC3b t B A {0,1,3} {2,5,6} 4 2
  | 791 => ordFull t B {0,1,3} {2,5,6} 4 5
  | 792 => ordFull t B {0,1,3} {2,5,6} 4 6
  | 793 => ordFull t A {2,5,6} {0,1,3} 4 0
  | 794 => ordFull t A {2,5,6} {0,1,3} 4 1
  | 795 => endFull t A B {2,5,6} {0,1,3} 4 3
  | 802 => ordFull t B {2,5,6} {0,1,3} 4 0
  | 803 => ordFull t B {2,5,6} {0,1,3} 4 1
  | 804 => endFull t B A {2,5,6} {0,1,3} 4 3
  | 829 => endFull t A B {0,1,4} {2,5,6} 3 2
  | 830 => endC1 t B {0,1,4} {2,5,6} 3 2
  | 831 => endC2 t A B {0,1,4} {2,5,6} 3 2 0
  | 832 => endC2 t A B {0,1,4} {2,5,6} 3 2 1
  | 833 => endC2 t A B {0,1,4} {2,5,6} 3 2 4
  | 834 => False
  | 835 => endC3b t A B {0,1,4} {2,5,6} 3 2
  | 836 => ordFull t A {0,1,4} {2,5,6} 3 5
  | 837 => ordFull t A {0,1,4} {2,5,6} 3 6
  | 838 => endFull t B A {0,1,4} {2,5,6} 3 2
  | 839 => endC1 t A {0,1,4} {2,5,6} 3 2
  | 840 => endC2 t B A {0,1,4} {2,5,6} 3 2 0
  | 841 => endC2 t B A {0,1,4} {2,5,6} 3 2 1
  | 842 => endC2 t B A {0,1,4} {2,5,6} 3 2 4
  | 843 => False
  | 844 => endC3b t B A {0,1,4} {2,5,6} 3 2
  | 845 => ordFull t B {0,1,4} {2,5,6} 3 5
  | 846 => ordFull t B {0,1,4} {2,5,6} 3 6
  | 847 => ordFull t A {2,5,6} {0,1,4} 3 0
  | 848 => ordFull t A {2,5,6} {0,1,4} 3 1
  | 849 => endFull t A B {2,5,6} {0,1,4} 3 4
  | 850 => endC1 t B {2,5,6} {0,1,4} 3 4
  | 851 => endC2 t A B {2,5,6} {0,1,4} 3 4 2
  | 852 => endC2 t A B {2,5,6} {0,1,4} 3 4 5
  | 853 => endC2 t A B {2,5,6} {0,1,4} 3 4 6
  | 854 => False
  | 855 => endC3b t A B {2,5,6} {0,1,4} 3 4
  | 856 => ordFull t B {2,5,6} {0,1,4} 3 0
  | 857 => ordFull t B {2,5,6} {0,1,4} 3 1
  | 858 => endFull t B A {2,5,6} {0,1,4} 3 4
  | 859 => endC1 t A {2,5,6} {0,1,4} 3 4
  | 860 => endC2 t B A {2,5,6} {0,1,4} 3 4 2
  | 861 => endC2 t B A {2,5,6} {0,1,4} 3 4 5
  | 862 => endC2 t B A {2,5,6} {0,1,4} 3 4 6
  | 863 => False
  | 864 => endC3b t B A {2,5,6} {0,1,4} 3 4
  | 874 => endFull t B A {0,1,4} {3,5,6} 2 3
  | 881 => ordFull t B {0,1,4} {3,5,6} 2 5
  | 882 => ordFull t B {0,1,4} {3,5,6} 2 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach102182.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach102182.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach102182.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach102182.val Selector.valuation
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

private theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,6⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

private theorem aux704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 704 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 704 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 706 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,2,5⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 706 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,6⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 712 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,2,5⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 712 (by decide)]
  rfl

private theorem aux713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 713 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 713 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,4,5⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 718 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,6⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 718 (by decide)]
  rfl

private theorem aux721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 721 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,4,5⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 721 (by decide)]
  rfl

private theorem aux722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 722 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 722 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 724 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,6⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 724 (by decide)]
  rfl

private theorem aux725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 725 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 725 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 727 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 727 (by decide)]
  rfl

private theorem aux728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 728 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 728 (by decide)]
  rfl

private theorem aux729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 729 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 729 (by decide)]
  rfl

private theorem aux733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 733 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 733 (by decide)]
  rfl

private theorem aux736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 736 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 736 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,1⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,0⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 1 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,1⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,0⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,1⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,1⟩ 0 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,1⟩ 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

private theorem aux766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 766 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,0⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 766 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,1⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 0 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,0⟩ := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,0⟩ 1 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,0⟩ 3 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ endFull t A B {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ ordFull t A {0,1,3} {2,5,6} 4 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ ordFull t A {0,1,3} {2,5,6} 4 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

private theorem aux784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 784 ↔ endFull t B A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 784 (by decide)]
  rfl

private theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ endC1 t A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

private theorem aux786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 786 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 0 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 786 (by decide)]
  rfl

private theorem aux787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 787 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 1 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 787 (by decide)]
  rfl

private theorem aux788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 788 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 3 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 788 (by decide)]
  rfl

private theorem aux789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 789 ↔ False := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 789 (by decide)]
  rfl

private theorem aux790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 790 ↔ endC3b t B A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 790 (by decide)]
  rfl

private theorem aux791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 791 ↔ ordFull t B {0,1,3} {2,5,6} 4 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 791 (by decide)]
  rfl

private theorem aux792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 792 ↔ ordFull t B {0,1,3} {2,5,6} 4 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 792 (by decide)]
  rfl

private theorem aux793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 793 ↔ ordFull t A {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 793 (by decide)]
  rfl

private theorem aux794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 794 ↔ ordFull t A {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 794 (by decide)]
  rfl

private theorem aux795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 795 ↔ endFull t A B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 795 (by decide)]
  rfl

private theorem aux802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 802 ↔ ordFull t B {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 802 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ ordFull t B {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 804 ↔ endFull t B A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 804 (by decide)]
  rfl

private theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ endFull t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

private theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ endC1 t B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

private theorem aux831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 831 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 0 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 831 (by decide)]
  rfl

private theorem aux832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 832 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 1 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 832 (by decide)]
  rfl

private theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

private theorem aux834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 834 ↔ False := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 834 (by decide)]
  rfl

private theorem aux835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 835 ↔ endC3b t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 835 (by decide)]
  rfl

private theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ ordFull t A {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

private theorem aux837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 837 ↔ ordFull t A {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 837 (by decide)]
  rfl

private theorem aux838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 838 ↔ endFull t B A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 838 (by decide)]
  rfl

private theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ endC1 t A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

private theorem aux840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 840 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 0 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 840 (by decide)]
  rfl

private theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 1 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

private theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

private theorem aux843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 843 ↔ False := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 843 (by decide)]
  rfl

private theorem aux844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 844 ↔ endC3b t B A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 844 (by decide)]
  rfl

private theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ ordFull t B {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

private theorem aux846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 846 ↔ ordFull t B {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 846 (by decide)]
  rfl

private theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ ordFull t A {2,5,6} {0,1,4} 3 0 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

private theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ ordFull t A {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

private theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ endFull t A B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

private theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ endC1 t B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

private theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

private theorem aux852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 852 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 852 (by decide)]
  rfl

private theorem aux853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 853 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 853 (by decide)]
  rfl

private theorem aux854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 854 ↔ False := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 854 (by decide)]
  rfl

private theorem aux855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 855 ↔ endC3b t A B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 855 (by decide)]
  rfl

private theorem aux856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 856 ↔ ordFull t B {2,5,6} {0,1,4} 3 0 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 856 (by decide)]
  rfl

private theorem aux857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 857 ↔ ordFull t B {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 857 (by decide)]
  rfl

private theorem aux858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 858 ↔ endFull t B A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 858 (by decide)]
  rfl

private theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ endC1 t A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

private theorem aux860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 860 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 2 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 860 (by decide)]
  rfl

private theorem aux861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 861 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 861 (by decide)]
  rfl

private theorem aux862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 862 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 862 (by decide)]
  rfl

private theorem aux863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 863 ↔ False := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 863 (by decide)]
  rfl

private theorem aux864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 864 ↔ endC3b t B A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 864 (by decide)]
  rfl

private theorem aux874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 874 ↔ endFull t B A {0,1,4} {3,5,6} 2 3 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 874 (by decide)]
  rfl

private theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ ordFull t B {0,1,4} {3,5,6} 2 5 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

private theorem aux882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 882 ↔ ordFull t B {0,1,4} {3,5,6} 2 6 := by
  unfold v Attach102182.val Selector.valuation
  rw [Membership.selector 882 (by decide)]
  rfl

private theorem c25769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 703 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux703.mpr h3)

private theorem c25771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.paint ⟨2,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux703.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux703.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux703.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux703.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat false 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.paint ⟨2,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux703.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux703.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨2,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux703.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,5,4,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux704.mp p).1)

private theorem c25782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux705.mp p).1)

private theorem c25784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 704 → ¬ v t A B 705 → ¬ v t A B 104 → False := by
  intro p n0 n1 nb
  rcases (aux703.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux704.mpr hp)
  · exact n1 (aux705.mpr hq)

private theorem c25785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 706 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face ⟨4,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux706.mpr h3)

private theorem c25787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat false 64 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 105 → ¬ v t A B 111 → ¬ v t A B 106 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 105 → ¬ v t A B 111 → ¬ v t A B 104 → ¬ v t A B 709 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux709.mpr h3)

private theorem c25802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.paint ⟨2,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 163 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,4,6⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.paint ⟨2,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 162 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨2,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨2,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,5,4,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux710.mp p).1)

private theorem c25813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux711.mp p).1)

private theorem c25815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 710 → ¬ v t A B 711 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux709.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux710.mpr hp)
  · exact n1 (aux711.mpr hq)

private theorem c25816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 105 → ¬ v t A B 106 → ¬ v t A B 108 → ¬ v t A B 712 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face ⟨4,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux712.mpr h3)

private theorem c25817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨4,6,2,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux712.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat true 64 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux712.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux712.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 162 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux712.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux712.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨4,6,2,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux713.mp p).1)

private theorem c25828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.armFace ⟨4,6,2,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux714.mp p).1)

private theorem c25830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 713 → ¬ v t A B 714 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux712.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux713.mpr hp)
  · exact n1 (aux714.mpr hq)

private theorem c25831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 715 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux715.mpr h3)

private theorem c25834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,4,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat false 60 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux716.mp p).1)

private theorem c25844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux717.mp p).1)

private theorem c25846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 716 → ¬ v t A B 717 → ¬ v t A B 104 → False := by
  intro p n0 n1 nb
  rcases (aux715.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux716.mpr hp)
  · exact n1 (aux717.mpr hq)

private theorem c25847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 718 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux718.mpr h3)

private theorem c25848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨4,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux718.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 107 → ¬ v t A B 109 → ¬ v t A B 110 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 107 → ¬ v t A B 109 → ¬ v t A B 104 → ¬ v t A B 721 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux721.mpr h3)

private theorem c25865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 167 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux721.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux721.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 0, 1, 2, 3, 4, 1] (TradeIndex.paint ⟨2,6,4,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux721.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat true 60 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux721.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 149 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux721.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 722 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux722.mp p).1)

private theorem c25875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.armFace ⟨2,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux723.mp p).1)

private theorem c25877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 722 → ¬ v t A B 723 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux721.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux722.mpr hp)
  · exact n1 (aux723.mpr hq)

private theorem c25878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 107 → ¬ v t A B 110 → ¬ v t A B 108 → ¬ v t A B 724 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux724.mpr h3)

private theorem c25879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨4,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux724.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨4,5,2,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux725.mp p).1)

private theorem c25890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨4,5,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux726.mp p).1)

private theorem c25892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 725 → ¬ v t A B 726 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux724.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux725.mpr hp)
  · exact n1 (aux726.mpr hq)

private theorem c25893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 12 → ¬ v t A B 18 → ¬ v t A B 13 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 12 → ¬ v t A B 18 → ¬ v t A B 11 → ¬ v t A B 727 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux727.mpr h3)

private theorem c25895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.paint ⟨2,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat false 79 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 70 → False := by
  intro p deny
  exact deny ((litPat false 69 [0, 1, 2, 3, 0, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,5,3,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux728.mp p).1)

private theorem c25906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat false 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨2,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux729.mp p).1)

private theorem c25908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 728 → ¬ v t A B 729 → ¬ v t A B 114 → False := by
  intro p n0 n1 nb
  rcases (aux727.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux728.mpr hp)
  · exact n1 (aux729.mpr hq)

private theorem c25924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 115 → ¬ v t A B 121 → ¬ v t A B 116 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 115 → ¬ v t A B 121 → ¬ v t A B 114 → ¬ v t A B 733 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 17 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux733.mpr h3)

private theorem c25926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 733 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.paint ⟨2,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux733.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 733 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 0, 1, 2, 3, 1, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux733.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 115 → ¬ v t A B 116 → ¬ v t A B 118 → ¬ v t A B 736 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 11 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face ⟨3,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux736.mpr h3)

private theorem c25947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 172 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨3,6,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux736.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 14 → ¬ v t A B 16 → ¬ v t A B 17 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide)
    ((litPat false 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 14 → ¬ v t A B 17 → ¬ v t A B 15 → ¬ v t A B 742 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux742.mpr h3)

private theorem c25973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat false 82 [0, 1, 2, 3, 1, 3, 4] (TradeIndex.paint ⟨3,5,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat false 80 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨3,5,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 117 → ¬ v t A B 119 → ¬ v t A B 120 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 117 → ¬ v t A B 119 → ¬ v t A B 114 → ¬ v t A B 745 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 15 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux745.mpr h3)

private theorem c25988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.paint ⟨2,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux745.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 177 → False := by
  intro p deny
  exact deny ((litPat true 73 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux745.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 80 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux745.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 174 → False := by
  intro p deny
  exact deny ((litPat true 70 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux745.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux746.mp p).1)

private theorem c25999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux747.mp p).1)

private theorem c26001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 746 → ¬ v t A B 747 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux745.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux746.mpr hp)
  · exact n1 (aux747.mpr hq)

private theorem c26017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 38 → ¬ v t A B 78 → ¬ v t A B 43 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,4⟩) h (by decide) (by decide)
    ((litPat false 37 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 77 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 42 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 38 → ¬ v t A B 78 → ¬ v t A B 1 → ¬ v t A B 751 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 37 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 77 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux751.mpr h3)

private theorem c26021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux751.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 2, 0, 3, 2, 4] (TradeIndex.paint ⟨3,0,4,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux751.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c26025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux751.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨3,0,4,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux751.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 38 → ¬ v t A B 43 → ¬ v t A B 11 → ¬ v t A B 754 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 37 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 42 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux754.mpr h3)

private theorem c26034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat false 77 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.paint ⟨4,1,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux754.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨4,1,3,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux754.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨4,1,3,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux754.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.armFace ⟨4,1,3,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux755.mp p).1)

private theorem c26045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨4,1,3,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux756.mp p).1)

private theorem c26047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 755 → ¬ v t A B 756 → ¬ v t A B 114 → False := by
  intro p n0 n1 nb
  rcases (aux754.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux756.mpr hp)
  · exact n0 (aux755.mpr hq)

private theorem c26048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 141 → ¬ v t A B 181 → ¬ v t A B 146 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide)
    ((litPat true 37 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 77 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 42 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 141 → ¬ v t A B 181 → ¬ v t A B 104 → ¬ v t A B 757 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 37 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 77 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨3,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux757.mpr h3)

private theorem c26052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨3,0,4,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨3,0,4,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux757.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 141 → ¬ v t A B 146 → ¬ v t A B 114 → ¬ v t A B 760 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 37 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 42 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux760.mpr h3)

private theorem c26065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 181 → False := by
  intro p deny
  exact deny ((litPat true 77 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.paint ⟨4,1,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux760.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 187 → False := by
  intro p deny
  exact deny ((litPat true 83 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨4,1,3,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux760.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨4,1,3,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux760.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 53 → ¬ v t A B 58 → ¬ v t A B 68 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,3⟩) h (by decide) (by decide)
    ((litPat false 52 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 57 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 67 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 53 → ¬ v t A B 58 → ¬ v t A B 11 → ¬ v t A B 763 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 52 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 57 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux763.mpr h3)

private theorem c26081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.paint ⟨4,0,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux763.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat false 75 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨4,0,3,1⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux763.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨4,0,3,1⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux763.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat false 54 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux763.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨4,0,3,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux763.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat false 77 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.armFace ⟨4,0,3,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux764.mp p).1)

private theorem c26092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨4,0,3,1⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux765.mp p).1)

private theorem c26094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 764 → ¬ v t A B 765 → ¬ v t A B 114 → False := by
  intro p n0 n1 nb
  rcases (aux763.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux765.mpr hp)
  · exact n0 (aux764.mpr hq)

private theorem c26095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 53 → ¬ v t A B 68 → ¬ v t A B 1 → ¬ v t A B 766 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 52 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 67 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux766.mpr h3)

private theorem c26096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.paint ⟨3,1,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux766.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux766.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c26102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat false 54 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨3,1,4,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux766.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux766.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 156 → ¬ v t A B 161 → ¬ v t A B 171 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,3⟩) h.flip (by decide) (by decide)
    ((litPat true 52 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 57 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 67 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 156 → ¬ v t A B 161 → ¬ v t A B 114 → ¬ v t A B 769 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 52 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 57 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨4,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux769.mpr h3)

private theorem c26112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat true 67 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.paint ⟨4,0,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux769.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat true 69 [0, 1, 2, 3, 0, 2, 4] (TradeIndex.paint ⟨4,0,3,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux769.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c26118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 54 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux769.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨4,0,3,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux769.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 181 → False := by
  intro p deny
  exact deny ((litPat true 77 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.armFace ⟨4,0,3,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux770.mp p).1)

private theorem c26123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨4,0,3,1⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux771.mp p).1)

private theorem c26125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 770 → ¬ v t A B 771 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux769.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 10 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux771.mpr hp)
  · exact n0 (aux770.mpr hq)

private theorem c26126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 156 → ¬ v t A B 171 → ¬ v t A B 104 → ¬ v t A B 772 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 52 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 67 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux772.mpr h3)

private theorem c26128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 2, 1, 3, 4, 4] (TradeIndex.paint ⟨3,1,4,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux772.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 163 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux772.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c26132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨3,1,4,0⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux772.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 54 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨3,1,4,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux772.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨3,1,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux772.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c26136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.armFace ⟨3,1,4,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux773.mp p).1)

private theorem c26138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 1, 1] (TradeIndex.armFace ⟨3,1,4,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux774.mp p).1)

private theorem c26140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 773 → ¬ v t A B 774 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux772.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux774.mpr hp)
  · exact n0 (aux773.mpr hq)

private theorem c26141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,3} {2,5,6} 4 2 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 3] rfl (by decide +kernel))

private theorem c26142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 104 → ¬ v t A B 110 → ¬ v t A B 106 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,3} {2,5,6} 4 2 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 3] rfl (by decide +kernel))

private theorem c26143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 1 → ¬ v t A B 58 → ¬ v t A B 43 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 57 42 {2,5,6} {0,1,3} 4 3 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 2, 2] rfl (by decide +kernel))

private theorem c26144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 104 → ¬ v t A B 161 → ¬ v t A B 146 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 57 42 {2,5,6} {0,1,3} 4 3 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 2, 2] rfl (by decide +kernel))

private theorem c26145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 5 → ¬ v t A B 8 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 7 5 {0,1,3} {4,5,6} 2 4 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 3] rfl (by decide +kernel))

private theorem c26147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 11 → ¬ v t A B 17 → ¬ v t A B 13 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 16 12 {0,1,4} {2,5,6} 3 2 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 3] rfl (by decide +kernel))

private theorem c26148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 114 → ¬ v t A B 120 → ¬ v t A B 116 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 16 12 {0,1,4} {2,5,6} 3 2 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 3] rfl (by decide +kernel))

private theorem c26149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 11 → ¬ v t A B 78 → ¬ v t A B 68 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 77 67 {2,5,6} {0,1,4} 3 4 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 2, 2] rfl (by decide +kernel))

private theorem c26150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 114 → ¬ v t A B 181 → ¬ v t A B 171 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 77 67 {2,5,6} {0,1,4} 3 4 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 2, 2] rfl (by decide +kernel))

private theorem c26153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux775.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux782.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux782.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := ((aux782.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 42 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux783.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux783.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := ((aux783.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 42 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := ((aux783.mp p).2.1 1 (by decide)).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide,
      show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 2, 0, 3, 2, 4] rfl {0,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → v t A B 2 → ¬ v t A B 88 → False := by
  intro p hd deny
  have htr : triple t A {0,1,3} (({2,5,6} : Finset V).erase 6) {4,6} := by
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
        show ({4,6} : Finset V) = {4,6} by decide]
    exact (litTriple false 1 (by decide) [0, 0, 1, 0, 2, 1, 2] rfl {0,1,3} {2,5} {4,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle false 87 (by decide) [0, 1, 2, 3, 4, 2, 2] rfl {2,5,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux783.mp p).2.2 htr))

private theorem c26197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 1 → ¬ v t A B 775 → ¬ v t A B 782 → ¬ v t A B 783 → ¬ v t A B 9 → False := by
  intro p na775 na782 na783 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102182 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na775 (aux775.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na782 (aux782.mpr hand)
    · exact na783 (aux783.mpr hand)

private theorem c26200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := (aux784.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := aux785.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = {4,5,6} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := (aux786.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 786 → ¬ v t A B 5 → ¬ v t A B 62 → False := by
  intro p
  have hw := (aux786.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 0 = Joint.decode 10 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 10 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 62] (by decide +kernel) hw

private theorem c26206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 787 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := (aux787.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 787 → ¬ v t A B 5 → ¬ v t A B 47 → False := by
  intro p
  have hw := (aux787.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 1 = Joint.decode 9 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 9 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 47] (by decide +kernel) hw

private theorem c26208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 139 → False := by
  intro p deny
  have mem := (aux788.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide,
      show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 35 (by decide) [0, 0, 1, 2, 3, 4, 4] rfl {0,1} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 788 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := (aux788.mp p).2.1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 788 → ¬ v t A B 5 → ¬ v t A B 31 → False := by
  intro p
  have hw := (aux788.mp p).2.2
  rw [show insert (4 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 112 by decide,
      show ({0,1,3} : Finset V).erase 3 = Joint.decode 3 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 3 4)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 3 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 31] (by decide +kernel) hw

private theorem c26212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 789 → ¬ v t A B 161 → False := by
  intro p; exact (aux789.mp p).elim

private theorem c26214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 789 → ¬ v t A B 146 → False := by
  intro p; exact (aux789.mp p).elim

private theorem c26219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 790 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux790.mp p).1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 790 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := ((aux790.mp p).1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 785 → ¬ v t A B 786 → ¬ v t A B 787 → ¬ v t A B 788 → ¬ v t A B 789 → ¬ v t A B 790 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux784.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux785.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,3} : Finset V), d = 0 ∨ d = 1 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux786.mpr h2)
    · exact n2b (aux787.mpr h2)
    · exact n2c (aux788.mpr h2)
  · exact n3b (aux790.mpr h3)

private theorem c26228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := (aux791.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux791.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 791 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := ((aux791.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 792 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux792.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 792 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux792.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 792 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := ((aux792.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {0,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 104 → ¬ v t A B 784 → ¬ v t A B 791 → ¬ v t A B 792 → ¬ v t A B 112 → False := by
  intro p na784 na791 na792 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102182 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na784 (aux784.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na791 (aux791.mpr hand)
    · exact na792 (aux792.mpr hand)

private theorem c26245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 104 → ¬ v t A B 784 → ¬ v t A B 791 → ¬ v t A B 792 → ¬ v t A B 110 → False := by
  intro p na784 na791 na792 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
    exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {0,1,3} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102182 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na784 (aux784.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na791 (aux791.mpr hand)
    · exact na792 (aux792.mpr hand)

private theorem c26246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 104 → ¬ v t A B 784 → ¬ v t A B 791 → ¬ v t A B 792 → ¬ v t A B 106 → False := by
  intro p na784 na791 na792 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {2,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {0,1,3} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {0,1,3} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 4 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102182 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na784 (aux784.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na791 (aux791.mpr hand)
    · exact na792 (aux792.mpr hand)

private theorem c26247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 793 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := (aux793.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 793 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux793.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 793 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux793.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux794.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux794.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux795.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 1 → ¬ v t A B 793 → ¬ v t A B 794 → ¬ v t A B 795 → ¬ v t A B 58 → False := by
  intro p na793 na794 na795 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na795 (aux795.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na793 (aux793.mpr hand)
    · exact na794 (aux794.mpr hand)

private theorem c26292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 1 → ¬ v t A B 793 → ¬ v t A B 794 → ¬ v t A B 795 → ¬ v t A B 43 → False := by
  intro p na793 na794 na795 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 42 (by decide) [0, 1, 2, 0, 3, 2, 2] rfl {2,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na795 (aux795.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na793 (aux793.mpr hand)
    · exact na794 (aux794.mpr hand)

private theorem c26293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 1 → ¬ v t A B 793 → ¬ v t A B 794 → ¬ v t A B 795 → ¬ v t A B 21 → False := by
  intro p na793 na794 na795 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na795 (aux795.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na793 (aux793.mpr hand)
    · exact na794 (aux794.mpr hand)

private theorem c26294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := (aux802.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux802.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux803.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux803.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := (aux804.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 104 → ¬ v t A B 802 → ¬ v t A B 803 → ¬ v t A B 804 → ¬ v t A B 161 → False := by
  intro p na802 na803 na804 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 57 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na804 (aux804.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na802 (aux802.mpr hand)
    · exact na803 (aux803.mpr hand)

private theorem c26340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 104 → ¬ v t A B 802 → ¬ v t A B 803 → ¬ v t A B 804 → ¬ v t A B 124 → False := by
  intro p na802 na803 na804 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na804 (aux804.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na802 (aux802.mpr hand)
    · exact na803 (aux803.mpr hand)

private theorem c26435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 5 → ¬ v t A B 62 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 61 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 5 → ¬ v t A B 47 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 46 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 5 → ¬ v t A B 31 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 108 → ¬ v t A B 165 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 61 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 108 → ¬ v t A B 150 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 46 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 108 → ¬ v t A B 134 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 30 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux829.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 830 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := aux830.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = {3,5,6} by decide] at mem
  exact deny ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 831 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := (aux831.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 832 → ¬ v t A B 118 → ¬ v t A B 175 → False := by
  intro p
  have hw := (aux832.mp p).2.2
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 104 by decide,
      show ({0,1,4} : Finset V).erase 1 = Joint.decode 17 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 17 4)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [118, 175] (by decide +kernel) hw

private theorem c26450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 833 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux833.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 833 → ¬ v t A B 118 → ¬ v t A B 129 → False := by
  intro p
  have hw := (aux833.mp p).2.2
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 104 by decide,
      show ({0,1,4} : Finset V).erase 4 = Joint.decode 3 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 3 4)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 3 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [118, 129] (by decide +kernel) hw

private theorem c26453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 834 → ¬ v t A B 78 → False := by
  intro p; exact (aux834.mp p).elim

private theorem c26460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 835 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux835.mp p).1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 829 → ¬ v t A B 830 → ¬ v t A B 831 → ¬ v t A B 832 → ¬ v t A B 833 → ¬ v t A B 834 → ¬ v t A B 835 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux829.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux830.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,4} : Finset V), d = 0 ∨ d = 1 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux831.mpr h2)
    · exact n2b (aux832.mpr h2)
    · exact n2c (aux833.mpr h2)
  · exact n3b (aux835.mpr h3)

private theorem c26470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 836 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux836.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux837.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {0,1,4} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 837 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux837.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 11 → ¬ v t A B 829 → ¬ v t A B 836 → ¬ v t A B 837 → ¬ v t A B 13 → False := by
  intro p na829 na836 na837 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
    exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {0,1,4} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102182 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na829 (aux829.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na836 (aux836.mpr hand)
    · exact na837 (aux837.mpr hand)

private theorem c26489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 839 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := aux839.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = {3,5,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 840 → ¬ v t A B 181 → False := by
  intro p deny
  have mem := (aux840.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 841 → ¬ v t A B 15 → ¬ v t A B 72 → False := by
  intro p
  have hw := (aux841.mp p).2.2
  rw [show insert (3 : V) (({2,5,6} : Finset V).erase 2) = Joint.decode 104 by decide,
      show ({0,1,4} : Finset V).erase 1 = Joint.decode 17 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 17 4)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [15, 72] (by decide +kernel) hw

private theorem c26497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 842 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := (aux842.mp p).2.1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 843 → ¬ v t A B 124 → False := by
  intro p; exact (aux843.mp p).elim

private theorem c26511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 844 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := ((aux844.mp p).1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 838 → ¬ v t A B 839 → ¬ v t A B 840 → ¬ v t A B 841 → ¬ v t A B 842 → ¬ v t A B 843 → ¬ v t A B 844 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux838.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux839.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,4} : Finset V), d = 0 ∨ d = 1 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux840.mpr h2)
    · exact n2b (aux841.mpr h2)
    · exact n2c (aux842.mpr h2)
  · exact n3b (aux844.mpr h3)

private theorem c26521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 845 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := ((aux845.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 846 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := ((aux846.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 114 → ¬ v t A B 838 → ¬ v t A B 845 → ¬ v t A B 846 → ¬ v t A B 120 → False := by
  intro p na838 na845 na846 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {0,1,4} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 102182 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na838 (aux838.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 102182 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na845 (aux845.mpr hand)
    · exact na846 (aux846.mpr hand)

private theorem c26535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := (aux847.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 847 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux847.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 68 → False := by
  intro p deny
  have mem := (aux848.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 67 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 848 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux848.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux849.mp p).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 850 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := aux850.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = {0,1,3} by decide] at mem
  exact deny ((litBoth true 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 851 → ¬ v t A B 104 → ¬ v t A B 108 → ¬ v t A B 112 → False := by
  intro p
  have hw := (aux851.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 11 96 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [104, 108, 112] (by decide +kernel) hw

private theorem c26556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 852 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux852.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 852 → ¬ v t A B 104 → ¬ v t A B 107 → ¬ v t A B 110 → False := by
  intro p
  have hw := (aux852.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 5 = Joint.decode 68 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 11 68 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [104, 107, 110] (by decide +kernel) hw

private theorem c26559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 853 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := (aux853.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 853 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux853.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 853 → ¬ v t A B 104 → ¬ v t A B 105 → ¬ v t A B 106 → False := by
  intro p
  have hw := (aux853.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 6 = Joint.decode 36 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 11 36 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [104, 105, 106] (by decide +kernel) hw

private theorem c26564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 33 → False := by
  intro p; exact (aux854.mp p).elim

private theorem c26566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 24 → False := by
  intro p; exact (aux854.mp p).elim

private theorem c26567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 854 → ¬ v t A B 13 → False := by
  intro p; exact (aux854.mp p).elim

private theorem c26571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 855 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux855.mp p).1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 855 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux855.mp p).1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 855 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux855.mp p).1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 849 → ¬ v t A B 850 → ¬ v t A B 851 → ¬ v t A B 852 → ¬ v t A B 853 → ¬ v t A B 854 → ¬ v t A B 855 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux849.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux850.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux851.mpr h2)
    · exact n2b (aux852.mpr h2)
    · exact n2c (aux853.mpr h2)
  · exact n3b (aux855.mpr h3)

private theorem c26579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 11 → ¬ v t A B 847 → ¬ v t A B 848 → ¬ v t A B 849 → ¬ v t A B 78 → False := by
  intro p na847 na848 na849 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na849 (aux849.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na847 (aux847.mpr hand)
    · exact na848 (aux848.mpr hand)

private theorem c26580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 11 → ¬ v t A B 847 → ¬ v t A B 848 → ¬ v t A B 849 → ¬ v t A B 68 → False := by
  intro p na847 na848 na849 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 67 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na849 (aux849.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na847 (aux847.mpr hand)
    · exact na848 (aux848.mpr hand)

private theorem c26581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 11 → ¬ v t A B 847 → ¬ v t A B 848 → ¬ v t A B 849 → ¬ v t A B 21 → False := by
  intro p na847 na848 na849 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na849 (aux849.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na847 (aux847.mpr hand)
    · exact na848 (aux848.mpr hand)

private theorem c26582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 181 → False := by
  intro p deny
  have mem := (aux856.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := ((aux856.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 856 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux856.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := (aux857.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 67 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := ((aux857.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 857 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux857.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 858 → ¬ v t A B 124 → False := by
  intro p deny
  have mem := (aux858.mp p).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 859 → ¬ v t A B 1 → False := by
  intro p deny
  have mem := aux859.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = {0,1,3} by decide] at mem
  exact deny ((litBoth false 0 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 860 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  have hw := (aux860.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 2 = Joint.decode 96 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 11 96 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 5, 9] (by decide +kernel) hw

private theorem c26603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 861 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := (aux861.mp p).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 861 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 7 → False := by
  intro p
  have hw := (aux861.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 5 = Joint.decode 68 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 11 68 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 4, 7] (by decide +kernel) hw

private theorem c26606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := (aux862.mp p).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 862 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := (aux862.mp p).2.1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 862 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  have hw := (aux862.mp p).2.2
  rw [show insert (3 : V) (({0,1,4} : Finset V).erase 4) = Joint.decode 11 by decide,
      show ({2,5,6} : Finset V).erase 6 = Joint.decode 36 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 11 36 16)
    (fun q => Joint.decode 11 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 11).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 2, 3] (by decide +kernel) hw

private theorem c26611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 136 → False := by
  intro p; exact (aux863.mp p).elim

private theorem c26613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 127 → False := by
  intro p; exact (aux863.mp p).elim

private theorem c26614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 863 → ¬ v t A B 116 → False := by
  intro p; exact (aux863.mp p).elim

private theorem c26618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := ((aux864.mp p).1 5 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 0, 1, 2, 3, 4, 1] rfl {2,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := ((aux864.mp p).1 6 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide,
      show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 1, 4] rfl {2,5} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 864 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux864.mp p).1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 858 → ¬ v t A B 859 → ¬ v t A B 860 → ¬ v t A B 861 → ¬ v t A B 862 → ¬ v t A B 863 → ¬ v t A B 864 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux858.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux859.mpr h1)
  · have hcases : ∀ d ∈ ({2,5,6} : Finset V), d = 2 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux860.mpr h2)
    · exact n2b (aux861.mpr h2)
    · exact n2c (aux862.mpr h2)
  · exact n3b (aux864.mpr h3)

private theorem c26626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 114 → ¬ v t A B 856 → ¬ v t A B 857 → ¬ v t A B 858 → ¬ v t A B 181 → False := by
  intro p na856 na857 na858 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 77 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na858 (aux858.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na856 (aux856.mpr hand)
    · exact na857 (aux857.mpr hand)

private theorem c26627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 114 → ¬ v t A B 856 → ¬ v t A B 857 → ¬ v t A B 858 → ¬ v t A B 171 → False := by
  intro p na856 na857 na858 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 67 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na858 (aux858.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na856 (aux856.mpr hand)
    · exact na857 (aux857.mpr hand)

private theorem c26628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 114 → ¬ v t A B 856 → ¬ v t A B 857 → ¬ v t A B 858 → ¬ v t A B 124 → False := by
  intro p na856 na857 na858 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na858 (aux858.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na856 (aux856.mpr hand)
    · exact na857 (aux857.mpr hand)

private theorem c26676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := (aux874.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 185 → False := by
  intro p deny
  have mem := ((aux881.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 81 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux881.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux881.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 25 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 185 → False := by
  intro p deny
  have mem := ((aux882.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 81 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux882.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 71 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux882.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 25 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 118 → ¬ v t A B 874 → ¬ v t A B 881 → ¬ v t A B 882 → ¬ v t A B 122 → False := by
  intro p na874 na881 na882 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 102182 2 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 102182 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na874 (aux874.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 102182 2 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na881 (aux881.mpr hand)
    · exact na882 (aux882.mpr hand)

private theorem c26723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 15 → ¬ v t A B 82 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 81 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 15 → ¬ v t A B 72 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 71 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 15 → ¬ v t A B 26 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 25 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 118 → ¬ v t A B 185 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 81 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true) j hj)

private theorem c26727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 102182) : v t A B 118 → ¬ v t A B 175 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 71 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 102182 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 102182 2 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 102182 i j = true) : False := by
  have agree : Realizes G t 102182 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 102182 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R102182.unsat (v t A B) (show R102182.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 11 (by decide), no 12 (by decide)⟩⟩, ⟨⟨no 13 (by decide), no 14 (by decide)⟩, ⟨no 15 (by decide), no 16 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 17 (by decide), no 18 (by decide)⟩, ⟨no 20 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 25 (by decide), no 30 (by decide)⟩, ⟨no 32 (by decide), no 35 (by decide)⟩⟩⟩, ⟨⟨⟨no 37 (by decide), no 38 (by decide)⟩, ⟨no 39 (by decide), no 42 (by decide)⟩⟩, ⟨⟨no 43 (by decide), no 44 (by decide)⟩, ⟨no 45 (by decide), no 46 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 48 (by decide), no 49 (by decide)⟩, ⟨no 52 (by decide), no 53 (by decide)⟩⟩, ⟨⟨no 54 (by decide), no 55 (by decide)⟩, ⟨no 57 (by decide), no 58 (by decide)⟩⟩⟩, ⟨⟨⟨no 59 (by decide), no 60 (by decide)⟩, ⟨no 61 (by decide), no 63 (by decide)⟩⟩, ⟨⟨no 64 (by decide), no 65 (by decide)⟩, ⟨no 67 (by decide), no 68 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 69 (by decide), no 70 (by decide)⟩, ⟨no 71 (by decide), no 73 (by decide)⟩⟩, ⟨⟨no 75 (by decide), no 77 (by decide)⟩, ⟨no 78 (by decide), no 79 (by decide)⟩⟩⟩, ⟨⟨⟨no 80 (by decide), no 81 (by decide)⟩, ⟨no 82 (by decide), no 83 (by decide)⟩⟩, ⟨⟨no 87 (by decide), row485 h.agree (rest t A B)⟩, ⟨row486 h.agree (rest t A B), row487 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row489 h.agree (rest t A B), row490 h.agree (rest t A B)⟩, ⟨row491 h.agree (rest t A B), row492 h.agree (rest t A B)⟩⟩, ⟨⟨row571 h.agree (rest t A B), row572 h.agree (rest t A B)⟩, ⟨row573 h.agree (rest t A B), row574 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row579 h.agree (rest t A B), row580 h.agree (rest t A B)⟩, ⟨row590 h.agree (rest t A B), row591 h.agree (rest t A B)⟩⟩, ⟨⟨row597 h.agree (rest t A B), row663 h.agree (rest t A B)⟩, ⟨row664 h.agree (rest t A B), row665 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row666 h.agree (rest t A B), row669 h.agree (rest t A B)⟩, ⟨row670 h.agree (rest t A B), row672 h.agree (rest t A B)⟩⟩, ⟨⟨row675 h.agree (rest t A B), row676 h.agree (rest t A B)⟩, ⟨row677 h.agree (rest t A B), row678 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row680 h.agree (rest t A B), row684 h.agree (rest t A B)⟩, ⟨row686 h.agree (rest t A B), row703 h.agree (rest t A B)⟩⟩, ⟨⟨row712 h.agree (rest t A B), row713 h.agree (rest t A B)⟩, ⟨row714 h.agree (rest t A B), row823 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row824 h.agree (rest t A B), row825 h.agree (rest t A B)⟩, ⟨row826 h.agree (rest t A B), row831 h.agree (rest t A B)⟩⟩, ⟨⟨row835 h.agree (rest t A B), row836 h.agree (rest t A B)⟩, ⟨row844 h.agree (rest t A B), row845 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row856 h.agree (rest t A B), row934 h.agree (rest t A B)⟩, ⟨row935 h.agree (rest t A B), row937 h.agree (rest t A B)⟩⟩, ⟨⟨row938 h.agree (rest t A B), row939 h.agree (rest t A B)⟩, ⟨row940 h.agree (rest t A B), row941 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row947 h.agree (rest t A B), row968 h.agree (rest t A B)⟩, ⟨row1015 h.agree (rest t A B), row1016 h.agree (rest t A B)⟩⟩, ⟨⟨row1017 h.agree (rest t A B), row1018 h.agree (rest t A B)⟩, ⟨row1023 h.agree (rest t A B), row1024 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1027 h.agree (rest t A B), row1028 h.agree (rest t A B)⟩, ⟨row1036 h.agree (rest t A B), row1052 h.agree (rest t A B)⟩⟩, ⟨⟨row1125 h.agree (rest t A B), row1126 h.agree (rest t A B)⟩, ⟨row1128 h.agree (rest t A B), row1131 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1133 h.agree (rest t A B), row1134 h.agree (rest t A B)⟩, ⟨row1135 h.agree (rest t A B), row1136 h.agree (rest t A B)⟩⟩, ⟨⟨row1139 h.agree (rest t A B), row1146 h.agree (rest t A B)⟩, ⟨row1147 h.agree (rest t A B), row1151 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1152 h.agree (rest t A B), row1160 h.agree (rest t A B)⟩, ⟨row1239 h.agree (rest t A B), row1240 h.agree (rest t A B)⟩⟩, ⟨⟨row1241 h.agree (rest t A B), row1242 h.agree (rest t A B)⟩, ⟨row1247 h.agree (rest t A B), row1248 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1258 h.agree (rest t A B), row1268 h.agree (rest t A B)⟩, ⟨row1331 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1332 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1333 h.agree (rest t A B), row1334 h.agree (rest t A B)⟩, ⟨row1338 h.agree (rest t A B), row1339 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1340 h.agree (rest t A B), row1360 h.agree (rest t A B)⟩, ⟨row1367 h.agree (rest t A B), row1419 h.agree (rest t A B)⟩⟩, ⟨⟨row1420 h.agree (rest t A B), row1421 h.agree (rest t A B)⟩, ⟨row1422 h.agree (rest t A B), row1428 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1445 h.agree (rest t A B), row1446 h.agree (rest t A B)⟩, ⟨row1447 h.agree (rest t A B), row1448 h.agree (rest t A B)⟩⟩, ⟨⟨row1514 h.agree (rest t A B), row1515 h.agree (rest t A B)⟩, ⟨row1516 h.agree (rest t A B), row1525 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1526 h.agree (rest t A B), row1527 h.agree (rest t A B)⟩, ⟨row1530 h.agree (rest t A B), row1543 h.agree (rest t A B)⟩⟩, ⟨⟨row1544 h.agree (rest t A B), row1671 h.agree (rest t A B)⟩, ⟨row1673 h.agree (rest t A B), row1674 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1680 h.agree (rest t A B), row1699 h.agree (rest t A B)⟩, ⟨row1700 h.agree (rest t A B), row1701 h.agree (rest t A B)⟩⟩, ⟨⟨row1702 h.agree (rest t A B), row1781 h.agree (rest t A B)⟩, ⟨row1782 h.agree (rest t A B), row1785 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1786 h.agree (rest t A B), row1787 h.agree (rest t A B)⟩, ⟨row1788 h.agree (rest t A B), row1795 h.agree (rest t A B)⟩⟩, ⟨⟨row1796 h.agree (rest t A B), row1863 h.agree (rest t A B)⟩, ⟨row1864 h.agree (rest t A B), row1865 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1866 h.agree (rest t A B), row1893 h.agree (rest t A B)⟩, ⟨row1895 h.agree (rest t A B), row1896 h.agree (rest t A B)⟩⟩, ⟨⟨row1974 h.agree (rest t A B), row1975 h.agree (rest t A B)⟩, ⟨row1976 h.agree (rest t A B), row1981 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1983 h.agree (rest t A B), row1985 h.agree (rest t A B)⟩, ⟨row1990 h.agree (rest t A B), row1995 h.agree (rest t A B)⟩⟩, ⟨⟨row1996 h.agree (rest t A B), row2000 h.agree (rest t A B)⟩, ⟨row2087 h.agree (rest t A B), row2088 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2089 h.agree (rest t A B), row2090 h.agree (rest t A B)⟩, ⟨row2096 h.agree (rest t A B), row2113 h.agree (rest t A B)⟩⟩, ⟨⟨row2115 h.agree (rest t A B), row2116 h.agree (rest t A B)⟩, ⟨row2179 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2180 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row2985 h.agree (rest t A B), row2986 h.agree (rest t A B)⟩, ⟨row2987 h.agree (rest t A B), row2988 h.agree (rest t A B)⟩⟩, ⟨⟨row3053 h.agree (rest t A B), row3054 h.agree (rest t A B)⟩, ⟨row3055 h.agree (rest t A B), row3056 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3065 h.agree (rest t A B), row3075 h.agree (rest t A B)⟩, ⟨row3174 h.agree (rest t A B), row3175 h.agree (rest t A B)⟩⟩, ⟨⟨row3176 h.agree (rest t A B), row3178 h.agree (rest t A B)⟩, ⟨row3179 h.agree (rest t A B), row3261 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3262 h.agree (rest t A B), row3263 h.agree (rest t A B)⟩, ⟨row3264 h.agree (rest t A B), row3275 h.agree (rest t A B)⟩⟩, ⟨⟨row3367 h.agree (rest t A B), row3368 h.agree (rest t A B)⟩, ⟨row3369 h.agree (rest t A B), row3370 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3375 h.agree (rest t A B), row3377 h.agree (rest t A B)⟩, ⟨row3385 h.agree (rest t A B), row3465 h.agree (rest t A B)⟩⟩, ⟨⟨row3466 h.agree (rest t A B), row3467 h.agree (rest t A B)⟩, ⟨row3468 h.agree (rest t A B), row3479 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3571 h.agree (rest t A B), row3572 h.agree (rest t A B)⟩, ⟨row3573 h.agree (rest t A B), row3574 h.agree (rest t A B)⟩⟩, ⟨⟨row3577 h.agree (rest t A B), row3578 h.agree (rest t A B)⟩, ⟨row3579 h.agree (rest t A B), row3580 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row3591 h.agree (rest t A B), row3593 h.agree (rest t A B)⟩, ⟨row3595 h.agree (rest t A B), row3598 h.agree (rest t A B)⟩⟩, ⟨⟨row3600 h.agree (rest t A B), row3605 h.agree (rest t A B)⟩, ⟨row3639 h.agree (rest t A B), row3755 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3756 h.agree (rest t A B), row3757 h.agree (rest t A B)⟩, ⟨row3758 h.agree (rest t A B), row3767 h.agree (rest t A B)⟩⟩, ⟨⟨row3777 h.agree (rest t A B), row3871 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3872 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4701 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4702 h.agree (rest t A B), row4705 h.agree (rest t A B)⟩, ⟨row4706 h.agree (rest t A B), row4711 h.agree (rest t A B)⟩⟩, ⟨⟨row4712 h.agree (rest t A B), row4781 h.agree (rest t A B)⟩, ⟨row4782 h.agree (rest t A B), row4785 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4786 h.agree (rest t A B), row4787 h.agree (rest t A B)⟩, ⟨row4788 h.agree (rest t A B), row4789 h.agree (rest t A B)⟩⟩, ⟨⟨row4790 h.agree (rest t A B), row4885 h.agree (rest t A B)⟩, ⟨row4886 h.agree (rest t A B), row4890 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4892 h.agree (rest t A B), row4897 h.agree (rest t A B)⟩, ⟨row4898 h.agree (rest t A B), row4989 h.agree (rest t A B)⟩⟩, ⟨⟨row4990 h.agree (rest t A B), row4993 h.agree (rest t A B)⟩, ⟨row4994 h.agree (rest t A B), row4996 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5083 h.agree (rest t A B), row5084 h.agree (rest t A B)⟩, ⟨row5085 h.agree (rest t A B), row5086 h.agree (rest t A B)⟩⟩, ⟨⟨row5087 h.agree (rest t A B), row5088 h.agree (rest t A B)⟩, ⟨row5090 h.agree (rest t A B), row5094 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5179 h.agree (rest t A B), row5180 h.agree (rest t A B)⟩, ⟨row5181 h.agree (rest t A B), row5182 h.agree (rest t A B)⟩⟩, ⟨⟨row5185 h.agree (rest t A B), row5186 h.agree (rest t A B)⟩, ⟨row5191 h.agree (rest t A B), row5194 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5196 h.agree (rest t A B), row5200 h.agree (rest t A B)⟩, ⟨row5202 h.agree (rest t A B), row5219 h.agree (rest t A B)⟩⟩, ⟨⟨row5220 h.agree (rest t A B), row5228 h.agree (rest t A B)⟩, ⟨row5229 h.agree (rest t A B), row5230 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5338 h.agree (rest t A B), row5340 h.agree (rest t A B)⟩, ⟨row5341 h.agree (rest t A B), row5342 h.agree (rest t A B)⟩⟩, ⟨⟨row5343 h.agree (rest t A B), row5344 h.agree (rest t A B)⟩, ⟨row5351 h.agree (rest t A B), row5443 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5444 h.agree (rest t A B), row5446 h.agree (rest t A B)⟩, ⟨row5451 h.agree (rest t A B), row5452 h.agree (rest t A B)⟩⟩, ⟨⟨row5453 h.agree (rest t A B), row5463 h.agree (rest t A B)⟩, ⟨row5465 h.agree (rest t A B), row5477 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5478 h.agree (rest t A B), row5561 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5562 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5563 h.agree (rest t A B)⟩⟩, ⟨⟨row5564 h.agree (rest t A B), row5568 h.agree (rest t A B)⟩, ⟨row5573 h.agree (rest t A B), row5574 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5643 h.agree (rest t A B), row5644 h.agree (rest t A B)⟩, ⟨row5647 h.agree (rest t A B), row5648 h.agree (rest t A B)⟩⟩, ⟨⟨row5650 h.agree (rest t A B), row5652 h.agree (rest t A B)⟩, ⟨row5747 h.agree (rest t A B), row5748 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5757 h.agree (rest t A B), row5758 h.agree (rest t A B)⟩, ⟨row5851 h.agree (rest t A B), row5852 h.agree (rest t A B)⟩⟩, ⟨⟨row5855 h.agree (rest t A B), row5856 h.agree (rest t A B)⟩, ⟨row5945 h.agree (rest t A B), row5946 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5949 h.agree (rest t A B), row5950 h.agree (rest t A B)⟩, ⟨row5952 h.agree (rest t A B), row5958 h.agree (rest t A B)⟩⟩, ⟨⟨row6042 h.agree (rest t A B), row6044 h.agree (rest t A B)⟩, ⟨row6047 h.agree (rest t A B), row6048 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6053 h.agree (rest t A B), row6054 h.agree (rest t A B)⟩, ⟨row6062 h.agree (rest t A B), row6200 h.agree (rest t A B)⟩⟩, ⟨⟨row6203 h.agree (rest t A B), row6204 h.agree (rest t A B)⟩, ⟨row6205 h.agree (rest t A B), row6305 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6306 h.agree (rest t A B), row6308 h.agree (rest t A B)⟩, ⟨row6314 h.agree (rest t A B), row6315 h.agree (rest t A B)⟩⟩, ⟨⟨row6423 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6424 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7253 h.agree (rest t A B), row7254 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row7259 h.agree (rest t A B), row7260 h.agree (rest t A B)⟩, ⟨row7333 h.agree (rest t A B), row7334 h.agree (rest t A B)⟩⟩, ⟨⟨row7337 h.agree (rest t A B), row7338 h.agree (rest t A B)⟩, ⟨row7437 h.agree (rest t A B), row7438 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7445 h.agree (rest t A B), row7446 h.agree (rest t A B)⟩, ⟨row7467 h.agree (rest t A B), row7541 h.agree (rest t A B)⟩⟩, ⟨⟨row7542 h.agree (rest t A B), row7545 h.agree (rest t A B)⟩, ⟨row7546 h.agree (rest t A B), row7567 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7636 h.agree (rest t A B), row7639 h.agree (rest t A B)⟩, ⟨row7640 h.agree (rest t A B), row7641 h.agree (rest t A B)⟩⟩, ⟨⟨row7731 h.agree (rest t A B), row7732 h.agree (rest t A B)⟩, ⟨row7733 h.agree (rest t A B), row7734 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7736 h.agree (rest t A B), row7745 h.agree (rest t A B)⟩, ⟨row7766 h.agree (rest t A B), row7805 h.agree (rest t A B)⟩⟩, ⟨⟨row7889 h.agree (rest t A B), row7890 h.agree (rest t A B)⟩, ⟨row7891 h.agree (rest t A B), row7893 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7896 h.agree (rest t A B), row7995 h.agree (rest t A B)⟩, ⟨row7996 h.agree (rest t A B), row7997 h.agree (rest t A B)⟩⟩, ⟨⟨row7998 h.agree (rest t A B), row8003 h.agree (rest t A B)⟩, ⟨row8006 h.agree (rest t A B), row8030 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8053 h.agree (rest t A B), row8113 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8114 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8115 h.agree (rest t A B)⟩⟩, ⟨⟨row8116 h.agree (rest t A B), row8120 h.agree (rest t A B)⟩, ⟨row8121 h.agree (rest t A B), row8122 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8142 h.agree (rest t A B), row8195 h.agree (rest t A B)⟩, ⟨row8196 h.agree (rest t A B), row8199 h.agree (rest t A B)⟩⟩, ⟨⟨row8200 h.agree (rest t A B), row8202 h.agree (rest t A B)⟩, ⟨row8204 h.agree (rest t A B), row8223 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8224 h.agree (rest t A B), row8299 h.agree (rest t A B)⟩, ⟨row8300 h.agree (rest t A B), row8303 h.agree (rest t A B)⟩⟩, ⟨⟨row8304 h.agree (rest t A B), row8305 h.agree (rest t A B)⟩, ⟨row8306 h.agree (rest t A B), row8311 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8312 h.agree (rest t A B), row8328 h.agree (rest t A B)⟩, ⟨row8403 h.agree (rest t A B), row8404 h.agree (rest t A B)⟩⟩, ⟨⟨row8407 h.agree (rest t A B), row8408 h.agree (rest t A B)⟩, ⟨row8409 h.agree (rest t A B), row8426 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8498 h.agree (rest t A B), row8501 h.agree (rest t A B)⟩, ⟨row8502 h.agree (rest t A B), row8503 h.agree (rest t A B)⟩⟩, ⟨⟨row8522 h.agree (rest t A B), row8593 h.agree (rest t A B)⟩, ⟨row8594 h.agree (rest t A B), row8595 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8596 h.agree (rest t A B), row8598 h.agree (rest t A B)⟩, ⟨row8607 h.agree (rest t A B), row8612 h.agree (rest t A B)⟩⟩, ⟨⟨row8625 h.agree (rest t A B), row8751 h.agree (rest t A B)⟩, ⟨row8752 h.agree (rest t A B), row8755 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8756 h.agree (rest t A B), row8758 h.agree (rest t A B)⟩, ⟨row8857 h.agree (rest t A B), row8858 h.agree (rest t A B)⟩⟩, ⟨⟨row8859 h.agree (rest t A B), row8860 h.agree (rest t A B)⟩, ⟨row8865 h.agree (rest t A B), row8866 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8868 h.agree (rest t A B), row8874 h.agree (rest t A B)⟩, ⟨row8975 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8976 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row9049 h.agree (rest t A B), row9649 h.agree (rest t A B)⟩, ⟨row10513 h.agree (rest t A B), row10514 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10515 h.agree (rest t A B), row10516 h.agree (rest t A B)⟩, ⟨row10581 h.agree (rest t A B), row10582 h.agree (rest t A B)⟩⟩, ⟨⟨row10584 h.agree (rest t A B), row10701 h.agree (rest t A B)⟩, ⟨row10702 h.agree (rest t A B), row10703 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10704 h.agree (rest t A B), row10705 h.agree (rest t A B)⟩, ⟨row10706 h.agree (rest t A B), row10708 h.agree (rest t A B)⟩⟩, ⟨⟨row10789 h.agree (rest t A B), row10790 h.agree (rest t A B)⟩, ⟨row10792 h.agree (rest t A B), row10895 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10896 h.agree (rest t A B), row10898 h.agree (rest t A B)⟩, ⟨row10904 h.agree (rest t A B), row10906 h.agree (rest t A B)⟩⟩, ⟨⟨row10907 h.agree (rest t A B), row10908 h.agree (rest t A B)⟩, ⟨row10994 h.agree (rest t A B), row10995 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row10996 h.agree (rest t A B), row11101 h.agree (rest t A B)⟩, ⟨row11105 h.agree (rest t A B), row11106 h.agree (rest t A B)⟩⟩, ⟨⟨row11108 h.agree (rest t A B), row11120 h.agree (rest t A B)⟩, ⟨row11123 h.agree (rest t A B), row11128 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11132 h.agree (rest t A B), row11284 h.agree (rest t A B)⟩, ⟨row11285 h.agree (rest t A B), row11286 h.agree (rest t A B)⟩⟩, ⟨⟨row11399 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11400 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12229 h.agree (rest t A B), row12230 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12233 h.agree (rest t A B), row12234 h.agree (rest t A B)⟩, ⟨row12239 h.agree (rest t A B), row12240 h.agree (rest t A B)⟩⟩, ⟨⟨row12253 h.agree (rest t A B), row12309 h.agree (rest t A B)⟩, ⟨row12310 h.agree (rest t A B), row12313 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12314 h.agree (rest t A B), row12315 h.agree (rest t A B)⟩, ⟨row12316 h.agree (rest t A B), row12317 h.agree (rest t A B)⟩⟩, ⟨⟨row12318 h.agree (rest t A B), row12341 h.agree (rest t A B)⟩, ⟨row12342 h.agree (rest t A B), row12413 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12414 h.agree (rest t A B), row12417 h.agree (rest t A B)⟩, ⟨row12420 h.agree (rest t A B), row12425 h.agree (rest t A B)⟩⟩, ⟨⟨row12426 h.agree (rest t A B), row12517 h.agree (rest t A B)⟩, ⟨row12518 h.agree (rest t A B), row12521 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12522 h.agree (rest t A B), row12523 h.agree (rest t A B)⟩, ⟨row12524 h.agree (rest t A B), row12611 h.agree (rest t A B)⟩⟩, ⟨⟨row12612 h.agree (rest t A B), row12615 h.agree (rest t A B)⟩, ⟨row12616 h.agree (rest t A B), row12617 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12618 h.agree (rest t A B), row12619 h.agree (rest t A B)⟩, ⟨row12707 h.agree (rest t A B), row12708 h.agree (rest t A B)⟩⟩, ⟨⟨row12709 h.agree (rest t A B), row12710 h.agree (rest t A B)⟩, ⟨row12713 h.agree (rest t A B), row12714 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12719 h.agree (rest t A B), row12722 h.agree (rest t A B)⟩, ⟨row12724 h.agree (rest t A B), row12725 h.agree (rest t A B)⟩⟩, ⟨⟨row12728 h.agree (rest t A B), row12731 h.agree (rest t A B)⟩, ⟨row12756 h.agree (rest t A B), row12757 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12758 h.agree (rest t A B), row12866 h.agree (rest t A B)⟩, ⟨row12869 h.agree (rest t A B), row12870 h.agree (rest t A B)⟩⟩, ⟨⟨row12871 h.agree (rest t A B), row12873 h.agree (rest t A B)⟩, ⟨row12877 h.agree (rest t A B), row12879 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12899 h.agree (rest t A B), row12971 h.agree (rest t A B)⟩, ⟨row12972 h.agree (rest t A B), row12979 h.agree (rest t A B)⟩⟩, ⟨⟨row12980 h.agree (rest t A B), row12981 h.agree (rest t A B)⟩, ⟨row12985 h.agree (rest t A B), row12993 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12997 h.agree (rest t A B), row13005 h.agree (rest t A B)⟩, ⟨row13006 h.agree (rest t A B), row13089 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13090 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13091 h.agree (rest t A B)⟩, ⟨row13096 h.agree (rest t A B), row13101 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13102 h.agree (rest t A B), row13171 h.agree (rest t A B)⟩, ⟨row13172 h.agree (rest t A B), row13175 h.agree (rest t A B)⟩⟩, ⟨⟨row13176 h.agree (rest t A B), row13178 h.agree (rest t A B)⟩, ⟨row13179 h.agree (rest t A B), row13180 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13275 h.agree (rest t A B), row13276 h.agree (rest t A B)⟩, ⟨row13279 h.agree (rest t A B), row13281 h.agree (rest t A B)⟩⟩, ⟨⟨row13285 h.agree (rest t A B), row13303 h.agree (rest t A B)⟩, ⟨row13305 h.agree (rest t A B), row13379 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13380 h.agree (rest t A B), row13383 h.agree (rest t A B)⟩, ⟨row13385 h.agree (rest t A B), row13473 h.agree (rest t A B)⟩⟩, ⟨⟨row13474 h.agree (rest t A B), row13477 h.agree (rest t A B)⟩, ⟨row13478 h.agree (rest t A B), row13479 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13482 h.agree (rest t A B), row13571 h.agree (rest t A B)⟩, ⟨row13572 h.agree (rest t A B), row13575 h.agree (rest t A B)⟩⟩, ⟨⟨row13576 h.agree (rest t A B), row13578 h.agree (rest t A B)⟩, ⟨row13582 h.agree (rest t A B), row13583 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13585 h.agree (rest t A B), row13586 h.agree (rest t A B)⟩, ⟨row13588 h.agree (rest t A B), row13728 h.agree (rest t A B)⟩⟩, ⟨⟨row13730 h.agree (rest t A B), row13731 h.agree (rest t A B)⟩, ⟨row13733 h.agree (rest t A B), row13760 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row13833 h.agree (rest t A B), row13834 h.agree (rest t A B)⟩, ⟨row13836 h.agree (rest t A B), row13840 h.agree (rest t A B)⟩⟩, ⟨⟨row13841 h.agree (rest t A B), row13845 h.agree (rest t A B)⟩, ⟨row13854 h.agree (rest t A B), row13867 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13951 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13952 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14781 h.agree (rest t A B), row14782 h.agree (rest t A B)⟩⟩, ⟨⟨row14786 h.agree (rest t A B), row14787 h.agree (rest t A B)⟩, ⟨row14788 h.agree (rest t A B), row14861 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14862 h.agree (rest t A B), row14865 h.agree (rest t A B)⟩, ⟨row14866 h.agree (rest t A B), row14870 h.agree (rest t A B)⟩⟩, ⟨⟨row14965 h.agree (rest t A B), row14966 h.agree (rest t A B)⟩, ⟨row14973 h.agree (rest t A B), row14974 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14977 h.agree (rest t A B), row14993 h.agree (rest t A B)⟩, ⟨row14994 h.agree (rest t A B), row15069 h.agree (rest t A B)⟩⟩, ⟨⟨row15070 h.agree (rest t A B), row15073 h.agree (rest t A B)⟩, ⟨row15074 h.agree (rest t A B), row15095 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15096 h.agree (rest t A B), row15164 h.agree (rest t A B)⟩, ⟨row15167 h.agree (rest t A B), row15168 h.agree (rest t A B)⟩⟩, ⟨⟨row15169 h.agree (rest t A B), row15188 h.agree (rest t A B)⟩, ⟨row15206 h.agree (rest t A B), row15259 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15261 h.agree (rest t A B), row15262 h.agree (rest t A B)⟩, ⟨row15263 h.agree (rest t A B), row15264 h.agree (rest t A B)⟩⟩, ⟨⟨row15272 h.agree (rest t A B), row15275 h.agree (rest t A B)⟩, ⟨row15276 h.agree (rest t A B), row15294 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15417 h.agree (rest t A B), row15418 h.agree (rest t A B)⟩, ⟨row15421 h.agree (rest t A B), row15423 h.agree (rest t A B)⟩⟩, ⟨⟨row15424 h.agree (rest t A B), row15523 h.agree (rest t A B)⟩, ⟨row15524 h.agree (rest t A B), row15525 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15526 h.agree (rest t A B), row15531 h.agree (rest t A B)⟩, ⟨row15533 h.agree (rest t A B), row15534 h.agree (rest t A B)⟩⟩, ⟨⟨row15558 h.agree (rest t A B), row15641 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15642 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15643 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15644 h.agree (rest t A B), row15649 h.agree (rest t A B)⟩, ⟨row15650 h.agree (rest t A B), row15668 h.agree (rest t A B)⟩⟩, ⟨⟨row15723 h.agree (rest t A B), row15724 h.agree (rest t A B)⟩, ⟨row15727 h.agree (rest t A B), row15728 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15752 h.agree (rest t A B), row15827 h.agree (rest t A B)⟩, ⟨row15828 h.agree (rest t A B), row15831 h.agree (rest t A B)⟩⟩, ⟨⟨row15833 h.agree (rest t A B), row15834 h.agree (rest t A B)⟩, ⟨row15851 h.agree (rest t A B), row15931 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15932 h.agree (rest t A B), row15935 h.agree (rest t A B)⟩, ⟨row15936 h.agree (rest t A B), row15937 h.agree (rest t A B)⟩⟩, ⟨⟨row16026 h.agree (rest t A B), row16029 h.agree (rest t A B)⟩, ⟨row16030 h.agree (rest t A B), row16031 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16050 h.agree (rest t A B), row16121 h.agree (rest t A B)⟩, ⟨row16122 h.agree (rest t A B), row16123 h.agree (rest t A B)⟩⟩, ⟨⟨row16124 h.agree (rest t A B), row16126 h.agree (rest t A B)⟩, ⟨row16134 h.agree (rest t A B), row16135 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16137 h.agree (rest t A B), row16138 h.agree (rest t A B)⟩, ⟨row16153 h.agree (rest t A B), row16154 h.agree (rest t A B)⟩⟩, ⟨⟨row16157 h.agree (rest t A B), row16279 h.agree (rest t A B)⟩, ⟨row16280 h.agree (rest t A B), row16283 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16284 h.agree (rest t A B), row16286 h.agree (rest t A B)⟩, ⟨row16287 h.agree (rest t A B), row16385 h.agree (rest t A B)⟩⟩, ⟨⟨row16386 h.agree (rest t A B), row16387 h.agree (rest t A B)⟩, ⟨row16388 h.agree (rest t A B), row16393 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16396 h.agree (rest t A B), row16398 h.agree (rest t A B)⟩, ⟨row16399 h.agree (rest t A B), row16412 h.agree (rest t A B)⟩⟩, ⟨⟨row16503 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16504 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22001 h.agree (rest t A B), row22009 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22014 h.agree (rest t A B), row22103 h.agree (rest t A B)⟩, ⟨row22109 h.agree (rest t A B), row22128 h.agree (rest t A B)⟩⟩, ⟨⟨row22245 h.agree (rest t A B), row22246 h.agree (rest t A B)⟩, ⟨row22333 h.agree (rest t A B), row22334 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row22439 h.agree (rest t A B), row22440 h.agree (rest t A B)⟩, ⟨row22525 h.agree (rest t A B), row22526 h.agree (rest t A B)⟩⟩, ⟨⟨row22629 h.agree (rest t A B), row22630 h.agree (rest t A B)⟩, ⟨row22634 h.agree (rest t A B), row22702 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22705 h.agree (rest t A B), row22773 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22774 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24291 h.agree (rest t A B)⟩⟩, ⟨⟨row24292 h.agree (rest t A B), row24293 h.agree (rest t A B)⟩, ⟨row24294 h.agree (rest t A B), row24302 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24303 h.agree (rest t A B), row24326 h.agree (rest t A B)⟩, ⟨row24393 h.agree (rest t A B), row24394 h.agree (rest t A B)⟩⟩, ⟨⟨row24395 h.agree (rest t A B), row24398 h.agree (rest t A B)⟩, ⟨row24409 h.agree (rest t A B), row24410 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24533 h.agree (rest t A B), row24534 h.agree (rest t A B)⟩, ⟨row24619 h.agree (rest t A B), row24620 h.agree (rest t A B)⟩⟩, ⟨⟨row24727 h.agree (rest t A B), row24728 h.agree (rest t A B)⟩, ⟨row24811 h.agree (rest t A B), row24812 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24920 h.agree (rest t A B), row24923 h.agree (rest t A B)⟩, ⟨row24924 h.agree (rest t A B), row24925 h.agree (rest t A B)⟩⟩, ⟨⟨row24991 h.agree (rest t A B), row24992 h.agree (rest t A B)⟩, ⟨row24996 h.agree (rest t A B), row24998 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25063 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25064 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c25769 h, c25770 h⟩⟩, ⟨⟨c25771, c25772⟩, ⟨c25773, c25774⟩⟩⟩⟩, ⟨⟨⟨⟨c25775, c25776⟩, ⟨c25777, c25780⟩⟩, ⟨⟨c25782, c25784⟩, ⟨c25785 h, c25787⟩⟩⟩, ⟨⟨⟨c25788, c25791⟩, ⟨c25792, c25800 h⟩⟩, ⟨⟨c25801 h, c25802⟩, ⟨c25803, c25804⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c25805, c25806⟩, ⟨c25807, c25808⟩⟩, ⟨⟨c25811, c25813⟩, ⟨c25815, c25816 h⟩⟩⟩, ⟨⟨⟨c25817, c25818⟩, ⟨c25819, c25822⟩⟩, ⟨⟨c25823, c25826⟩, ⟨c25828, c25830⟩⟩⟩⟩, ⟨⟨⟨⟨c25831 h, c25832 h⟩, ⟨c25834, c25835⟩⟩, ⟨⟨c25836, c25838⟩, ⟨c25839, c25842⟩⟩⟩, ⟨⟨⟨c25844, c25846⟩, ⟨c25847 h, c25848⟩⟩, ⟨⟨c25862 h, c25863 h⟩, ⟨c25865, c25866⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25867, c25869⟩, ⟨c25870, c25873⟩⟩, ⟨⟨c25875, c25877⟩, ⟨c25878 h, c25879⟩⟩⟩, ⟨⟨⟨c25888, c25890⟩, ⟨c25892, c25893 h⟩⟩, ⟨⟨c25894 h, c25895⟩, ⟨c25896, c25897⟩⟩⟩⟩, ⟨⟨⟨⟨c25898, c25900⟩, ⟨c25901, c25904⟩⟩, ⟨⟨c25906, c25908⟩, ⟨c25924 h, c25925 h⟩⟩⟩, ⟨⟨⟨c25926, c25929⟩, ⟨c25940 h, c25947⟩⟩, ⟨⟨c25955 h, c25971 h⟩, ⟨c25973, c25977⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c25986 h, c25987 h⟩, ⟨c25988, c25990⟩⟩, ⟨⟨c25993, c25994⟩, ⟨c25997, c25999⟩⟩⟩, ⟨⟨⟨c26001, c26017 h⟩, ⟨c26018 h, c26021⟩⟩, ⟨⟨c26022, c26025⟩, ⟨c26026, c26033 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26034, c26040⟩, ⟨c26041, c26043⟩⟩, ⟨⟨c26045, c26047⟩, ⟨c26048 h, c26049 h⟩⟩⟩, ⟨⟨⟨c26052, c26056⟩, ⟨c26057, c26064 h⟩⟩, ⟨⟨c26065, c26067⟩, ⟨c26071, c26079 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26080 h, c26081⟩, ⟨c26082, c26086⟩⟩, ⟨⟨c26087, c26088⟩, ⟨c26090, c26092⟩⟩⟩, ⟨⟨⟨c26094, c26095 h⟩, ⟨c26096, c26099⟩⟩, ⟨⟨c26102, c26103⟩, ⟨c26110 h, c26111 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26112, c26115⟩, ⟨c26118, c26119⟩⟩, ⟨⟨c26121, c26123⟩, ⟨c26125, c26126 h⟩⟩⟩, ⟨⟨⟨c26128, c26130⟩, ⟨c26132, c26133⟩⟩, ⟨⟨c26134, c26136⟩, ⟨c26138, c26140⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26141 h, c26142 h⟩, ⟨c26143 h, c26144 h⟩⟩, ⟨⟨c26145 h, c26147 h⟩, ⟨c26148 h, c26149 h⟩⟩⟩, ⟨⟨⟨c26150 h, c26153⟩, ⟨c26181, c26182⟩⟩, ⟨⟨c26184, c26189⟩, ⟨c26190, c26192⟩⟩⟩⟩, ⟨⟨⟨⟨c26193, c26196⟩, ⟨c26197 h, c26200⟩⟩, ⟨⟨c26201, c26203⟩, ⟨c26204 h, c26206⟩⟩⟩, ⟨⟨⟨c26207 h, c26208⟩, ⟨c26209, c26210 h⟩⟩, ⟨⟨c26212, c26214⟩, ⟨c26219, c26221⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26227, c26228⟩, ⟨c26229, c26231⟩⟩, ⟨⟨c26236, c26237⟩, ⟨c26239, c26244 h⟩⟩⟩, ⟨⟨⟨c26245 h, c26246 h⟩, ⟨c26247, c26250⟩⟩, ⟨⟨c26252, c26258⟩, ⟨c26260, c26263⟩⟩⟩⟩, ⟨⟨⟨⟨c26291 h, c26292 h⟩, ⟨c26293 h, c26294⟩⟩, ⟨⟨c26297, c26305⟩, ⟨c26307, c26310⟩⟩⟩, ⟨⟨⟨c26338 h, c26340 h⟩, ⟨c26435 h, c26436 h⟩⟩, ⟨⟨c26437 h, c26438 h⟩, ⟨c26439 h, c26440 h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c26441, c26442⟩, ⟨c26444, c26448 h⟩⟩, ⟨⟨c26450, c26451 h⟩, ⟨c26453, c26460⟩⟩⟩, ⟨⟨⟨c26468, c26470⟩, ⟨c26477, c26478⟩⟩, ⟨⟨c26487 h, c26489⟩, ⟨c26491, c26495 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26497, c26504⟩, ⟨c26511, c26515⟩⟩, ⟨⟨c26521, c26529⟩, ⟨c26533 h, c26535⟩⟩⟩, ⟨⟨⟨c26538, c26540⟩, ⟨c26543, c26548⟩⟩, ⟨⟨c26551, c26552⟩, ⟨c26555 h, c26556⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26558 h, c26559⟩, ⟨c26560, c26561 h⟩⟩, ⟨⟨c26564, c26566⟩, ⟨c26567, c26571⟩⟩⟩, ⟨⟨⟨c26573, c26574⟩, ⟨c26578, c26579 h⟩⟩, ⟨⟨c26580 h, c26581 h⟩, ⟨c26582, c26585⟩⟩⟩⟩, ⟨⟨⟨⟨c26587, c26590⟩, ⟨c26593, c26595⟩⟩, ⟨⟨c26598, c26599⟩, ⟨c26602 h, c26603⟩⟩⟩, ⟨⟨⟨c26605 h, c26606⟩, ⟨c26607, c26608 h⟩⟩, ⟨⟨c26611, c26613⟩, ⟨c26614, c26618⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26620, c26621⟩, ⟨c26625, c26626 h⟩⟩, ⟨⟨c26627 h, c26628 h⟩, ⟨c26676, c26705⟩⟩⟩, ⟨⟨⟨c26707, c26709⟩, ⟨c26713, c26715⟩⟩, ⟨⟨c26717, c26720 h⟩, ⟨c26723 h, c26724 h⟩⟩⟩⟩, ⟨⟨c26725 h, c26726 h⟩, c26727 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble102182
