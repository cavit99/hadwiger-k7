import Section6Pilot.Attach104101
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch22
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104101
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104101 Attach104101 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 699 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩
  | 700 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 1
  | 701 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 3
  | 702 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩
  | 705 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩
  | 706 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1
  | 707 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3
  | 708 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩
  | 709 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 5
  | 710 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 6
  | 711 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,4⟩
  | 712 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,4⟩ 0
  | 713 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,4⟩ 2
  | 714 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,0,2⟩
  | 715 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 4
  | 716 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 6
  | 717 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩
  | 718 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 0
  | 719 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 2
  | 720 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,0,2⟩
  | 721 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,4,0,2⟩ 4
  | 722 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,4,0,2⟩ 6
  | 723 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩
  | 724 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1
  | 725 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5
  | 726 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩
  | 727 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 3
  | 728 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 6
  | 729 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩
  | 730 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1
  | 731 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5
  | 732 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩
  | 735 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩
  | 736 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,4,6,2⟩ 0
  | 737 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,4,6,2⟩ 4
  | 738 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,4⟩
  | 741 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,4,6,2⟩
  | 742 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 0
  | 743 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 4
  | 744 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩
  | 745 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,4⟩ 2
  | 746 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,4⟩ 6
  | 747 => endFull t A B {0,2,4} {1,3,5} 6 1
  | 748 => endC1 t B {0,2,4} {1,3,5} 6 1
  | 749 => endC2 t A B {0,2,4} {1,3,5} 6 1 0
  | 750 => endC2 t A B {0,2,4} {1,3,5} 6 1 2
  | 751 => endC2 t A B {0,2,4} {1,3,5} 6 1 4
  | 752 => False
  | 753 => endC3b t A B {0,2,4} {1,3,5} 6 1
  | 754 => ordFull t A {0,2,4} {1,3,5} 6 3
  | 755 => ordFull t A {0,2,4} {1,3,5} 6 5
  | 756 => endFull t B A {0,2,4} {1,3,5} 6 1
  | 757 => endC1 t A {0,2,4} {1,3,5} 6 1
  | 758 => endC2 t B A {0,2,4} {1,3,5} 6 1 0
  | 759 => endC2 t B A {0,2,4} {1,3,5} 6 1 2
  | 760 => endC2 t B A {0,2,4} {1,3,5} 6 1 4
  | 761 => False
  | 762 => endC3b t B A {0,2,4} {1,3,5} 6 1
  | 763 => ordFull t B {0,2,4} {1,3,5} 6 3
  | 764 => ordFull t B {0,2,4} {1,3,5} 6 5
  | 765 => endFull t A B {1,3,5} {0,2,4} 6 0
  | 766 => endC1 t B {1,3,5} {0,2,4} 6 0
  | 767 => endC2 t A B {1,3,5} {0,2,4} 6 0 1
  | 768 => endC2 t A B {1,3,5} {0,2,4} 6 0 3
  | 769 => endC2 t A B {1,3,5} {0,2,4} 6 0 5
  | 770 => False
  | 771 => endC3b t A B {1,3,5} {0,2,4} 6 0
  | 772 => ordFull t A {1,3,5} {0,2,4} 6 2
  | 773 => ordFull t A {1,3,5} {0,2,4} 6 4
  | 774 => endFull t B A {1,3,5} {0,2,4} 6 0
  | 775 => endC1 t A {1,3,5} {0,2,4} 6 0
  | 776 => endC2 t B A {1,3,5} {0,2,4} 6 0 1
  | 777 => endC2 t B A {1,3,5} {0,2,4} 6 0 3
  | 778 => endC2 t B A {1,3,5} {0,2,4} 6 0 5
  | 779 => False
  | 780 => endC3b t B A {1,3,5} {0,2,4} 6 0
  | 781 => ordFull t B {1,3,5} {0,2,4} 6 2
  | 782 => ordFull t B {1,3,5} {0,2,4} 6 4
  | 801 => ordFull t A {1,3,5} {2,4,6} 0 2
  | 802 => ordFull t A {1,3,5} {2,4,6} 0 4
  | 803 => endFull t A B {1,3,5} {2,4,6} 0 6
  | 819 => ordFull t A {2,4,6} {1,3,5} 0 3
  | 820 => ordFull t B {2,4,6} {1,3,5} 0 3
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104101.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104101.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104101.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104101.val Selector.valuation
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

private theorem aux699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 699 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 700 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 700 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,3,6,5⟩ 3 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 706 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 706 (by decide)]
  rfl

private theorem aux707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 707 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 707 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 5 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 6 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,4⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 712 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,4⟩ 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 712 (by decide)]
  rfl

private theorem aux713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 713 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,4⟩ 2 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 713 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,0,2⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 4 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 6 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 718 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 718 (by decide)]
  rfl

private theorem aux719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 719 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,4⟩ 2 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 719 (by decide)]
  rfl

private theorem aux720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 720 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,0,2⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 720 (by decide)]
  rfl

private theorem aux721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 721 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,4,0,2⟩ 4 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 721 (by decide)]
  rfl

private theorem aux722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 722 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,4,0,2⟩ 6 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 722 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 724 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 724 (by decide)]
  rfl

private theorem aux725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 725 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 725 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 727 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 3 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 727 (by decide)]
  rfl

private theorem aux728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 728 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 6 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 728 (by decide)]
  rfl

private theorem aux729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 729 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 729 (by decide)]
  rfl

private theorem aux730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 730 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 730 (by decide)]
  rfl

private theorem aux731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 731 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 731 (by decide)]
  rfl

private theorem aux732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 732 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 732 (by decide)]
  rfl

private theorem aux735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 735 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 735 (by decide)]
  rfl

private theorem aux736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 736 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,4,6,2⟩ 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 736 (by decide)]
  rfl

private theorem aux737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 737 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,4,6,2⟩ 4 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 737 (by decide)]
  rfl

private theorem aux738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 738 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,4⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 738 (by decide)]
  rfl

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,4,6,2⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 4 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩ := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,4⟩ 2 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,4⟩ 6 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ endFull t A B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 748 ↔ endC1 t B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 748 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ endC2 t A B {0,2,4} {1,3,5} 6 1 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ endC2 t A B {0,2,4} {1,3,5} 6 1 2 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ endC2 t A B {0,2,4} {1,3,5} 6 1 4 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ False := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ endC3b t A B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ ordFull t A {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ ordFull t A {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ endFull t B A {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ endC1 t A {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ endC2 t B A {0,2,4} {1,3,5} 6 1 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ endC2 t B A {0,2,4} {1,3,5} 6 1 2 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ endC2 t B A {0,2,4} {1,3,5} 6 1 4 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ False := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ endC3b t B A {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ ordFull t B {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ ordFull t B {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ endFull t A B {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

private theorem aux766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 766 ↔ endC1 t B {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 766 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ endC2 t A B {1,3,5} {0,2,4} 6 0 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 768 ↔ endC2 t A B {1,3,5} {0,2,4} 6 0 3 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 768 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ endC2 t A B {1,3,5} {0,2,4} 6 0 5 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ False := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ endC3b t A B {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ ordFull t A {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ ordFull t A {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ endFull t B A {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ endC1 t A {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ endC2 t B A {1,3,5} {0,2,4} 6 0 1 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ endC2 t B A {1,3,5} {0,2,4} 6 0 3 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ endC2 t B A {1,3,5} {0,2,4} 6 0 5 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ False := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ endC3b t B A {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ ordFull t B {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ ordFull t B {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 801 ↔ ordFull t A {1,3,5} {2,4,6} 0 2 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 801 (by decide)]
  rfl

private theorem aux802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 802 ↔ ordFull t A {1,3,5} {2,4,6} 0 4 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 802 (by decide)]
  rfl

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ endFull t A B {1,3,5} {2,4,6} 0 6 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 819 ↔ ordFull t A {2,4,6} {1,3,5} 0 3 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 819 (by decide)]
  rfl

private theorem aux820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 820 ↔ ordFull t B {2,4,6} {1,3,5} 0 3 := by
  unfold v Attach104101.val Selector.valuation
  rw [Membership.selector 820 (by decide)]
  rfl

private theorem c399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 70 → ¬ v t A B 91 → ¬ v t A B 74 → ¬ v t A B 71 → ¬ v t A B 73 → ¬ v t A B 114 → ¬ v t A B 171 → False := by
  intro hp
  have hm : ps[69] ∈ family G t A := (Membership.left 69 (by decide)).mp hp
  have hsub : ∀ s ∈ ([17, 104] : List Nat), Joint.decode s ∈ ps[69] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[69] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([17, 104] : List Nat), s ∈ raw[69] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 69 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[69].card = raw[69].length := by
    have hok := matched.2 69 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([17, 104] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[69].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := ps.length) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [17, 104] hsub hbud [91, 74, 71, 73, 114, 171]
    (by decide +kernel) (by decide +kernel)

private theorem c25873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 2 → ¬ v t A B 16 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 2 → ¬ v t A B 16 → ¬ v t A B 1 → ¬ v t A B 699 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux699.mpr h3)

private theorem c25875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat false 54 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux700.mp p).1)

private theorem c25886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux701.mp p).1)

private theorem c25888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 700 → ¬ v t A B 701 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux699.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux700.mpr hp)
  · exact n1 (aux701.mpr hq)

private theorem c25889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 13 → ¬ v t A B 702 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux702.mpr h3)

private theorem c25892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 74 → False := by
  intro p deny
  exact deny ((litPat false 73 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c25904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 103 → ¬ v t A B 117 → ¬ v t A B 104 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 103 → ¬ v t A B 117 → ¬ v t A B 102 → ¬ v t A B 705 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux705.mpr h3)

private theorem c25906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 54 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat true 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 150 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 115 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux706.mp p).1)

private theorem c25917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux707.mp p).1)

private theorem c25919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 706 → ¬ v t A B 707 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux705.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux706.mpr hp)
  · exact n1 (aux707.mpr hq)

private theorem c25920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 103 → ¬ v t A B 104 → ¬ v t A B 114 → ¬ v t A B 708 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux708.mpr h3)

private theorem c25923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 175 → False := by
  intro p deny
  exact deny ((litPat true 73 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 150 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c25930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨6,5,1,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux709.mp p).1)

private theorem c25932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 115 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨6,5,1,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux710.mp p).1)

private theorem c25934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 709 → ¬ v t A B 710 → ¬ v t A B 13 → False := by
  intro p n0 n1 nb
  rcases (aux708.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux710.mpr hp)
  · exact n0 (aux709.mpr hq)

private theorem c25935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 4 → ¬ v t A B 57 → ¬ v t A B 5 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 56 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 4 → ¬ v t A B 57 → ¬ v t A B 1 → ¬ v t A B 711 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 56 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux711.mpr h3)

private theorem c25937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 5 → False := by
  intro p deny
  exact deny ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨0,2,6,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat false 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c25942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux712.mp p).1)

private theorem c25948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux713.mp p).1)

private theorem c25950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 712 → ¬ v t A B 713 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux711.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux712.mpr hp)
  · exact n1 (aux713.mpr hq)

private theorem c25951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 4 → ¬ v t A B 5 → ¬ v t A B 51 → ¬ v t A B 714 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,0,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face ⟨6,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 50 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux714.mpr h3)

private theorem c25952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.paint ⟨6,4,0,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat false 91 [0, 1, 2, 3, 4, 3, 4] (TradeIndex.paint ⟨6,4,0,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c25956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨6,4,0,2⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c25959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c25961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.armFace ⟨6,4,0,2⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux715.mp p).1)

private theorem c25962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 715 → ¬ v t A B 102 → ¬ v t A B 152 → ¬ v t A B 153 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 42 20) (fun q => TradeIndex.armTest ⟨6,4,0,2⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [102, 152, 153] (by decide +kernel) (aux715.mp p).2

private theorem c25963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨6,4,0,2⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux716.mp p).1)

private theorem c25964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 716 → ¬ v t A B 147 → ¬ v t A B 152 → ¬ v t A B 157 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 42 68) (fun q => TradeIndex.armTest ⟨6,4,0,2⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [147, 152, 157] (by decide +kernel) (aux716.mp p).2

private theorem c25965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 715 → ¬ v t A B 716 → ¬ v t A B 152 → False := by
  intro p n0 n1 nb
  rcases (aux714.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 50 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux716.mpr hp)
  · exact n0 (aux715.mpr hq)

private theorem c25966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 105 → ¬ v t A B 158 → ¬ v t A B 106 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 56 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 105 → ¬ v t A B 158 → ¬ v t A B 102 → ¬ v t A B 717 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 56 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux717.mpr h3)

private theorem c25969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat true 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux718.mp p).1)

private theorem c25978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 718 → ¬ v t A B 1 → ¬ v t A B 46 → ¬ v t A B 47 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 42 17) (fun q => TradeIndex.armTest ⟨0,2,6,4⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 46, 47] (by decide +kernel) (aux718.mp p).2

private theorem c25979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 719 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux719.mp p).1)

private theorem c25980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 719 → ¬ v t A B 1 → ¬ v t A B 51 → ¬ v t A B 52 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 42 20) (fun q => TradeIndex.armTest ⟨0,2,6,4⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 51, 52] (by decide +kernel) (aux719.mp p).2

private theorem c25981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 718 → ¬ v t A B 719 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux717.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux718.mpr hp)
  · exact n1 (aux719.mpr hq)

private theorem c25982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 105 → ¬ v t A B 106 → ¬ v t A B 152 → ¬ v t A B 720 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,0,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face ⟨6,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 50 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux720.mpr h3)

private theorem c25983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.paint ⟨6,4,0,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 193 → False := by
  intro p deny
  exact deny ((litPat true 91 [0, 1, 2, 3, 4, 3, 4] (TradeIndex.paint ⟨6,4,0,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c25988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat true 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨6,4,0,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c25993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 721 → ¬ v t A B 1 → ¬ v t A B 51 → ¬ v t A B 52 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 42 20) (fun q => TradeIndex.armTest ⟨6,4,0,2⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 51, 52] (by decide +kernel) (aux721.mp p).2

private theorem c25995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 722 → ¬ v t A B 46 → ¬ v t A B 51 → ¬ v t A B 56 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 42 68) (fun q => TradeIndex.armTest ⟨6,4,0,2⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [46, 51, 56] (by decide +kernel) (aux722.mp p).2

private theorem c25996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 721 → ¬ v t A B 722 → ¬ v t A B 51 → False := by
  intro p n0 n1 nb
  rcases (aux720.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 50 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux722.mpr hp)
  · exact n0 (aux721.mpr hq)

private theorem c26005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 11 → ¬ v t A B 15 → ¬ v t A B 12 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 11 → ¬ v t A B 15 → ¬ v t A B 1 → ¬ v t A B 723 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux723.mpr h3)

private theorem c26007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 3, 0, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c26013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat false 17 [0, 1, 0, 2, 3, 1, 2] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c26017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 724 → ¬ v t A B 102 → ¬ v t A B 103 → ¬ v t A B 104 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 10) (fun q => TradeIndex.armTest ⟨1,5,6,3⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [102, 103, 104] (by decide +kernel) (aux724.mp p).2

private theorem c26019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 725 → ¬ v t A B 102 → ¬ v t A B 114 → ¬ v t A B 115 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 21 40) (fun q => TradeIndex.armTest ⟨1,5,6,3⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [102, 114, 115] (by decide +kernel) (aux725.mp p).2

private theorem c26020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 724 → ¬ v t A B 725 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux723.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux724.mpr hp)
  · exact n1 (aux725.mpr hq)

private theorem c26021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 11 → ¬ v t A B 12 → ¬ v t A B 13 → ¬ v t A B 726 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux726.mpr h3)

private theorem c26023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat false 82 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c26031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux727.mp p).1)

private theorem c26033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux728.mp p).1)

private theorem c26035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 727 → ¬ v t A B 728 → ¬ v t A B 114 → False := by
  intro p n0 n1 nb
  rcases (aux726.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux728.mpr hp)
  · exact n0 (aux727.mpr hq)

private theorem c26036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 112 → ¬ v t A B 116 → ¬ v t A B 113 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 112 → ¬ v t A B 116 → ¬ v t A B 102 → ¬ v t A B 729 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux729.mpr h3)

private theorem c26039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 179 → False := by
  intro p deny
  exact deny ((litPat true 77 [0, 1, 2, 3, 2, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat true 67 [0, 1, 2, 3, 0, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c26041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c26047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 730 → ¬ v t A B 115 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux730.mp p).1)

private theorem c26049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 731 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux731.mp p).1)

private theorem c26051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 730 → ¬ v t A B 731 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux729.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux730.mpr hp)
  · exact n1 (aux731.mpr hq)

private theorem c26052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 112 → ¬ v t A B 113 → ¬ v t A B 114 → ¬ v t A B 732 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux732.mpr h3)

private theorem c26053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.paint ⟨6,3,1,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 82 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c26058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 178 → False := by
  intro p deny
  exact deny ((litPat true 76 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c26067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 31 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat false 75 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,5⟩) h (by decide) (by decide) ((litPat false 30 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 132 → ¬ v t A B 177 → False := by
  intro p deny
  exact deny ((litPat true 75 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,5⟩) h.flip (by decide) (by decide) ((litPat true 30 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c26071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 46 → ¬ v t A B 56 → ¬ v t A B 47 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide)
    ((litPat false 45 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 55 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 46 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 46 → ¬ v t A B 56 → ¬ v t A B 1 → ¬ v t A B 735 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,4,6,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 45 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 55 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux735.mpr h3)

private theorem c26073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.paint ⟨0,4,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat false 70 [0, 1, 2, 3, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 3, 0, 1, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c26076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.paint ⟨0,4,6,2⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c26078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨0,4,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 2, 3, 0, 1, 2] (TradeIndex.paint ⟨0,4,6,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c26082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,4,6,2⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux736.mp p).1)

private theorem c26084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 5 → False := by
  intro p deny
  exact deny ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,4,6,2⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux737.mp p).1)

private theorem c26086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 736 → ¬ v t A B 737 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux735.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux736.mpr hp)
  · exact n1 (aux737.mpr hq)

private theorem c26087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 46 → ¬ v t A B 47 → ¬ v t A B 51 → ¬ v t A B 738 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 45 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 46 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face ⟨6,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 50 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux738.mpr h3)

private theorem c26088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat false 89 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 2, 3, 0, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c26102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 147 → ¬ v t A B 157 → ¬ v t A B 148 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 45 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 55 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 46 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c26103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 147 → ¬ v t A B 157 → ¬ v t A B 102 → ¬ v t A B 741 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,4,6,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 45 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 55 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux741.mpr h3)

private theorem c26105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 172 → False := by
  intro p deny
  exact deny ((litPat true 70 [0, 1, 2, 3, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat true 67 [0, 1, 2, 3, 0, 1, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c26107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c26109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 170 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨0,4,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 167 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 2, 3, 0, 1, 2] (TradeIndex.paint ⟨0,4,6,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c26111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 149 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨0,4,6,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c26113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,4,6,2⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux742.mp p).1)

private theorem c26115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,4,6,2⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux743.mp p).1)

private theorem c26117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 742 → ¬ v t A B 743 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux741.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux742.mpr hp)
  · exact n1 (aux743.mpr hq)

private theorem c26118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 147 → ¬ v t A B 148 → ¬ v t A B 152 → ¬ v t A B 744 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 45 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 46 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face ⟨6,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 50 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux744.mpr h3)

private theorem c26119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c26120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 191 → False := by
  intro p deny
  exact deny ((litPat true 89 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c26124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 170 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c26128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.armFace ⟨6,2,0,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux745.mp p).1)

private theorem c26130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨6,2,0,4⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux746.mp p).1)

private theorem c26132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 745 → ¬ v t A B 746 → ¬ v t A B 51 → False := by
  intro p n0 n1 nb
  rcases (aux744.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 50 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux746.mpr hp)
  · exact n0 (aux745.mpr hq)

private theorem c26133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 1 → ¬ v t A B 12 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 11 2 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c26134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 102 → ¬ v t A B 113 → ¬ v t A B 104 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 11 2 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c26135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 1 → ¬ v t A B 47 → ¬ v t A B 5 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 46 4 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c26136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 102 → ¬ v t A B 148 → ¬ v t A B 106 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 46 4 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c26137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 13 → ¬ v t A B 16 → ¬ v t A B 15 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 12 15 14 {0,2,4} {3,5,6} 1 6 3 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 2] rfl (by decide +kernel))

private theorem c26140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 152 → ¬ v t A B 158 → ¬ v t A B 157 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 50 56 55 {1,3,5} {2,4,6} 0 6 2 4
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 2, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 1, 2] rfl (by decide +kernel))

private theorem c26141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := (aux747.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 114 → False := by
  intro p deny
  have mem := aux748.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 749 → ¬ v t A B 114 → ¬ v t A B 181 → False := by
  intro p
  have hw := (aux749.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [114, 181] (by decide +kernel) hw

private theorem c26147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 47 → False := by
  intro p deny
  have mem := (aux750.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 750 → ¬ v t A B 114 → ¬ v t A B 171 → False := by
  intro p
  have hw := (aux750.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 2 = Joint.decode 17 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 17 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [114, 171] (by decide +kernel) hw

private theorem c26150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := (aux751.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 751 → ¬ v t A B 114 → ¬ v t A B 122 → False := by
  intro p
  have hw := (aux751.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 4 = Joint.decode 5 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 5 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [114, 122] (by decide +kernel) hw

private theorem c26155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 47 → False := by
  intro p; exact (aux752.mp p).elim

private theorem c26157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 5 → False := by
  intro p; exact (aux752.mp p).elim

private theorem c26162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 47 → False := by
  intro p deny
  have mem := ((aux753.mp p).1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux753.mp p).1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 748 → ¬ v t A B 749 → ¬ v t A B 750 → ¬ v t A B 751 → ¬ v t A B 752 → ¬ v t A B 753 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux747.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux748.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux749.mpr h2)
    · exact n2b (aux750.mpr h2)
    · exact n2c (aux751.mpr h2)
  · exact n3b (aux753.mpr h3)

private theorem c26169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := (aux754.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 47 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux755.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 47 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 1 → ¬ v t A B 747 → ¬ v t A B 754 → ¬ v t A B 755 → ¬ v t A B 14 → False := by
  intro p na747 na754 na755 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na747 (aux747.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na754 (aux754.mpr hand)
    · exact na755 (aux755.mpr hand)

private theorem c26186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 1 → ¬ v t A B 747 → ¬ v t A B 754 → ¬ v t A B 755 → ¬ v t A B 12 → False := by
  intro p na747 na754 na755 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na747 (aux747.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na754 (aux754.mpr hand)
    · exact na755 (aux755.mpr hand)

private theorem c26187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 1 → ¬ v t A B 747 → ¬ v t A B 754 → ¬ v t A B 755 → ¬ v t A B 3 → False := by
  intro p na747 na754 na755 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na747 (aux747.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na754 (aux754.mpr hand)
    · exact na755 (aux755.mpr hand)

private theorem c26188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := (aux756.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := aux757.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 758 → ¬ v t A B 13 → ¬ v t A B 80 → False := by
  intro p
  have hw := (aux758.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [13, 80] (by decide +kernel) hw

private theorem c26194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := (aux759.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 759 → ¬ v t A B 13 → ¬ v t A B 70 → False := by
  intro p
  have hw := (aux759.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 2 = Joint.decode 17 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 17 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [13, 70] (by decide +kernel) hw

private theorem c26197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux760.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 760 → ¬ v t A B 13 → ¬ v t A B 21 → False := by
  intro p
  have hw := (aux760.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 4 = Joint.decode 5 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 5 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [13, 21] (by decide +kernel) hw

private theorem c26202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 148 → False := by
  intro p; exact (aux761.mp p).elim

private theorem c26204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 106 → False := by
  intro p; exact (aux761.mp p).elim

private theorem c26209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux762.mp p).1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux762.mp p).1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 757 → ¬ v t A B 758 → ¬ v t A B 759 → ¬ v t A B 760 → ¬ v t A B 761 → ¬ v t A B 762 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux756.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux757.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux758.mpr h2)
    · exact n2b (aux759.mpr h2)
    · exact n2c (aux760.mpr h2)
  · exact n3b (aux762.mpr h3)

private theorem c26216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := (aux763.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := (aux764.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 102 → ¬ v t A B 756 → ¬ v t A B 763 → ¬ v t A B 764 → ¬ v t A B 115 → False := by
  intro p na756 na763 na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na756 (aux756.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na763 (aux763.mpr hand)
    · exact na764 (aux764.mpr hand)

private theorem c26233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 102 → ¬ v t A B 756 → ¬ v t A B 763 → ¬ v t A B 764 → ¬ v t A B 113 → False := by
  intro p na756 na763 na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na756 (aux756.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na763 (aux763.mpr hand)
    · exact na764 (aux764.mpr hand)

private theorem c26234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 102 → ¬ v t A B 756 → ¬ v t A B 763 → ¬ v t A B 764 → ¬ v t A B 104 → False := by
  intro p na756 na763 na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na756 (aux756.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na763 (aux763.mpr hand)
    · exact na764 (aux764.mpr hand)

private theorem c26235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := (aux765.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 152 → False := by
  intro p deny
  have mem := aux766.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = {2,4,6} by decide] at mem
  exact deny ((litBoth true 50 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := (aux767.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide,
      show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 80 (by decide) [0, 1, 2, 3, 2, 3, 4] rfl {3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 767 → ¬ v t A B 152 → ¬ v t A B 180 → False := by
  intro p
  have hw := (aux767.mp p).2.2
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = Joint.decode 84 by decide,
      show ({1,3,5} : Finset V).erase 1 = Joint.decode 40 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 84 40 1)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [152, 180] (by decide +kernel) hw

private theorem c26242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 768 → ¬ v t A B 132 → ¬ v t A B 152 → ¬ v t A B 177 → False := by
  intro p
  have hw := (aux768.mp p).2.2
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = Joint.decode 84 by decide,
      show ({1,3,5} : Finset V).erase 3 = Joint.decode 34 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 84 34 1)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 34 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [132, 152, 177] (by decide +kernel) hw

private theorem c26244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux769.mp p).2.1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 3 → False := by
  intro p; exact (aux770.mp p).elim

private theorem c26258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux771.mp p).1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 766 → ¬ v t A B 767 → ¬ v t A B 768 → ¬ v t A B 769 → ¬ v t A B 770 → ¬ v t A B 771 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux765.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux766.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,5} : Finset V), d = 1 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux767.mpr h2)
    · exact n2b (aux768.mpr h2)
    · exact n2c (aux769.mpr h2)
  · exact n3b (aux771.mpr h3)

private theorem c26263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 47 → False := by
  intro p deny
  have mem := (aux772.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := ((aux772.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux772.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux772.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := (aux773.mp p).1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {1,3,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux773.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 1 → ¬ v t A B 765 → ¬ v t A B 772 → ¬ v t A B 773 → ¬ v t A B 52 → False := by
  intro p na765 na772 na773 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na765 (aux765.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na772 (aux772.mpr hand)
    · exact na773 (aux773.mpr hand)

private theorem c26280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 1 → ¬ v t A B 765 → ¬ v t A B 772 → ¬ v t A B 773 → ¬ v t A B 47 → False := by
  intro p na765 na772 na773 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na765 (aux765.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na772 (aux772.mpr hand)
    · exact na773 (aux773.mpr hand)

private theorem c26281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 1 → ¬ v t A B 765 → ¬ v t A B 772 → ¬ v t A B 773 → ¬ v t A B 5 → False := by
  intro p na765 na772 na773 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {1,3,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na765 (aux765.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na772 (aux772.mpr hand)
    · exact na773 (aux773.mpr hand)

private theorem c26282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := (aux774.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := aux775.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = {2,4,6} by decide] at mem
  exact deny ((litBoth false 50 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := (aux776.mp p).2.1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 776 → ¬ v t A B 51 → ¬ v t A B 79 → False := by
  intro p
  have hw := (aux776.mp p).2.2
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = Joint.decode 84 by decide,
      show ({1,3,5} : Finset V).erase 1 = Joint.decode 40 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 84 40 1)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [51, 79] (by decide +kernel) hw

private theorem c26288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := (aux777.mp p).2.1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 777 → ¬ v t A B 31 → ¬ v t A B 51 → ¬ v t A B 76 → False := by
  intro p
  have hw := (aux777.mp p).2.2
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = Joint.decode 84 by decide,
      show ({1,3,5} : Finset V).erase 3 = Joint.decode 34 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 84 34 1)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 34 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [31, 51, 76] (by decide +kernel) hw

private theorem c26291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := (aux778.mp p).2.1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 778 → ¬ v t A B 51 → ¬ v t A B 53 → False := by
  intro p
  have hw := (aux778.mp p).2.2
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = Joint.decode 84 by decide,
      show ({1,3,5} : Finset V).erase 5 = Joint.decode 10 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 84 10 1)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [51, 53] (by decide +kernel) hw

private theorem c26294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 115 → False := by
  intro p; exact (aux779.mp p).elim

private theorem c26296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 113 → False := by
  intro p; exact (aux779.mp p).elim

private theorem c26298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 104 → False := by
  intro p; exact (aux779.mp p).elim

private theorem c26301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux780.mp p).1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux780.mp p).1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux780.mp p).1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 775 → ¬ v t A B 776 → ¬ v t A B 777 → ¬ v t A B 778 → ¬ v t A B 779 → ¬ v t A B 780 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux774.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux775.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,5} : Finset V), d = 1 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux776.mpr h2)
    · exact n2b (aux777.mpr h2)
    · exact n2c (aux778.mpr h2)
  · exact n3b (aux780.mpr h3)

private theorem c26310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := (aux781.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux781.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux781.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux781.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux782.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux782.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux782.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 102 → ¬ v t A B 774 → ¬ v t A B 781 → ¬ v t A B 782 → ¬ v t A B 153 → False := by
  intro p na774 na781 na782 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na774 (aux774.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na781 (aux781.mpr hand)
    · exact na782 (aux782.mpr hand)

private theorem c26327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 102 → ¬ v t A B 774 → ¬ v t A B 781 → ¬ v t A B 782 → ¬ v t A B 148 → False := by
  intro p na774 na781 na782 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 46 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na774 (aux774.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na781 (aux781.mpr hand)
    · exact na782 (aux782.mpr hand)

private theorem c26328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 102 → ¬ v t A B 774 → ¬ v t A B 781 → ¬ v t A B 782 → ¬ v t A B 106 → False := by
  intro p na774 na781 na782 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {1,3,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na774 (aux774.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na781 (aux781.mpr hand)
    · exact na782 (aux782.mpr hand)

private theorem c26423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 13 → ¬ v t A B 80 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 79 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true) j hj)

private theorem c26424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 13 → ¬ v t A B 70 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 69 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true) j hj)

private theorem c26425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 13 → ¬ v t A B 21 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true) j hj)

private theorem c26426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 114 → ¬ v t A B 181 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 79 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true) j hj)

private theorem c26427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 114 → ¬ v t A B 171 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 69 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true) j hj)

private theorem c26428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 114 → ¬ v t A B 122 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104101 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104101 1 j = true) j hj)

private theorem c26430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := ((aux801.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 801 → ¬ v t A B 53 → False := by
  intro p deny
  have mem := ((aux801.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 52 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := ((aux802.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 78 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 802 → ¬ v t A B 53 → False := by
  intro p deny
  have mem := ((aux802.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 52 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := (aux803.mp p).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 51 → ¬ v t A B 801 → ¬ v t A B 802 → ¬ v t A B 803 → ¬ v t A B 52 → False := by
  intro p na801 na802 na803 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104101 0 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104101 0 u ≠ true) → j = 6 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na803 (aux803.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104101 0 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na801 (aux801.mpr hand)
    · exact na802 (aux802.mpr hand)

private theorem c26523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := (aux819.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 75 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := ((aux819.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := ((aux819.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux819.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 819 → ¬ v t A B 78 → False := by
  intro p deny
  have mem := ((aux819.mp p).2.1 6 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide,
      show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 77 (by decide) [0, 1, 2, 3, 2, 1, 4] rfl {2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 51 → ¬ v t A B 819 → ¬ v t A B 79 → False := by
  intro p na819 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth false 78 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na819 (aux819.mpr hand)

private theorem c26532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 51 → ¬ v t A B 819 → ¬ v t A B 76 → False := by
  intro p na819 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth false 75 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na819 (aux819.mpr hand)

private theorem c26533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 51 → ¬ v t A B 819 → ¬ v t A B 53 → False := by
  intro p na819 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth false 52 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na819 (aux819.mpr hand)

private theorem c26534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := (aux820.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 75 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := ((aux820.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := ((aux820.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 55 (by decide) [0, 1, 2, 1, 3, 1, 2] rfl {2,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 820 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux820.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 152 → ¬ v t A B 820 → ¬ v t A B 180 → False := by
  intro p na820 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth true 78 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na820 (aux820.mpr hand)

private theorem c26543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 152 → ¬ v t A B 820 → ¬ v t A B 177 → False := by
  intro p na820 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth true 75 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na820 (aux820.mpr hand)

private theorem c26544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104101) : v t A B 152 → ¬ v t A B 820 → ¬ v t A B 154 → False := by
  intro p na820 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth true 52 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104101 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104101 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na820 (aux820.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104101 i j = true) : False := by
  have agree : Realizes G t 104101 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104101 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104101.unsat (v t A B) (show R104101.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 7 (by decide)⟩, ⟨no 8 (by decide), no 9 (by decide)⟩⟩⟩, ⟨⟨⟨no 10 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 13 (by decide)⟩⟩, ⟨⟨no 14 (by decide), no 15 (by decide)⟩, ⟨no 17 (by decide), no 18 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 22 (by decide)⟩⟩, ⟨⟨no 28 (by decide), no 39 (by decide)⟩, ⟨no 45 (by decide), no 46 (by decide)⟩⟩⟩, ⟨⟨⟨no 47 (by decide), no 48 (by decide)⟩, ⟨no 49 (by decide), no 50 (by decide)⟩⟩, ⟨⟨no 51 (by decide), no 52 (by decide)⟩, ⟨no 53 (by decide), no 54 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 55 (by decide), no 56 (by decide)⟩, ⟨no 62 (by decide), no 65 (by decide)⟩⟩, ⟨⟨no 66 (by decide), no 67 (by decide)⟩, ⟨no 68 (by decide), no 69 (by decide)⟩⟩⟩, ⟨⟨⟨no 70 (by decide), no 72 (by decide)⟩, ⟨no 73 (by decide), no 75 (by decide)⟩⟩, ⟨⟨no 76 (by decide), no 77 (by decide)⟩, ⟨no 78 (by decide), no 79 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 80 (by decide), no 82 (by decide)⟩, ⟨no 89 (by decide), no 90 (by decide)⟩⟩, ⟨⟨no 91 (by decide), c399 h⟩, ⟨row479 h.agree (rest t A B), row480 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row495 h.agree (rest t A B), row496 h.agree (rest t A B)⟩, ⟨row501 h.agree (rest t A B), row502 h.agree (rest t A B)⟩⟩, ⟨⟨row567 h.agree (rest t A B), row568 h.agree (rest t A B)⟩, ⟨row579 h.agree (rest t A B), row581 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row582 h.agree (rest t A B), row589 h.agree (rest t A B)⟩, ⟨row590 h.agree (rest t A B), row679 h.agree (rest t A B)⟩⟩, ⟨⟨row680 h.agree (rest t A B), row681 h.agree (rest t A B)⟩, ⟨row682 h.agree (rest t A B), row683 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row684 h.agree (rest t A B), row686 h.agree (rest t A B)⟩, ⟨row696 h.agree (rest t A B), row699 h.agree (rest t A B)⟩⟩, ⟨⟨row705 h.agree (rest t A B), row706 h.agree (rest t A B)⟩, ⟨row707 h.agree (rest t A B), row708 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row803 h.agree (rest t A B), row804 h.agree (rest t A B)⟩, ⟨row813 h.agree (rest t A B), row814 h.agree (rest t A B)⟩⟩, ⟨⟨row815 h.agree (rest t A B), row816 h.agree (rest t A B)⟩, ⟨row835 h.agree (rest t A B), row836 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row856 h.agree (rest t A B), row927 h.agree (rest t A B)⟩, ⟨row928 h.agree (rest t A B), row929 h.agree (rest t A B)⟩⟩, ⟨⟨row931 h.agree (rest t A B), row932 h.agree (rest t A B)⟩, ⟨row933 h.agree (rest t A B), row934 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row939 h.agree (rest t A B), row940 h.agree (rest t A B)⟩, ⟨row952 h.agree (rest t A B), row1023 h.agree (rest t A B)⟩⟩, ⟨⟨row1024 h.agree (rest t A B), row1025 h.agree (rest t A B)⟩, ⟨row1026 h.agree (rest t A B), row1027 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1031 h.agree (rest t A B), row1032 h.agree (rest t A B)⟩, ⟨row1034 h.agree (rest t A B), row1035 h.agree (rest t A B)⟩⟩, ⟨⟨row1036 h.agree (rest t A B), row1037 h.agree (rest t A B)⟩, ⟨row1038 h.agree (rest t A B), row1040 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1041 h.agree (rest t A B), row1044 h.agree (rest t A B)⟩, ⟨row1053 h.agree (rest t A B), row1054 h.agree (rest t A B)⟩⟩, ⟨⟨row1067 h.agree (rest t A B), row1079 h.agree (rest t A B)⟩, ⟨row1080 h.agree (rest t A B), row1185 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1186 h.agree (rest t A B), row1189 h.agree (rest t A B)⟩, ⟨row1190 h.agree (rest t A B), row1198 h.agree (rest t A B)⟩⟩, ⟨⟨row1216 h.agree (rest t A B), row1269 h.agree (rest t A B)⟩, ⟨row1270 h.agree (rest t A B), row1273 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1274 h.agree (rest t A B), row1275 h.agree (rest t A B)⟩, ⟨row1276 h.agree (rest t A B), row1296 h.agree (rest t A B)⟩⟩, ⟨⟨row1300 h.agree (rest t A B), row1303 h.agree (rest t A B)⟩, ⟨row1357 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1358 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1359 h.agree (rest t A B), row1360 h.agree (rest t A B)⟩, ⟨row1361 h.agree (rest t A B), row1362 h.agree (rest t A B)⟩⟩, ⟨⟨row1363 h.agree (rest t A B), row1365 h.agree (rest t A B)⟩, ⟨row1366 h.agree (rest t A B), row1367 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1377 h.agree (rest t A B), row1378 h.agree (rest t A B)⟩, ⟨row1445 h.agree (rest t A B), row1446 h.agree (rest t A B)⟩⟩, ⟨⟨row1447 h.agree (rest t A B), row1448 h.agree (rest t A B)⟩, ⟨row1449 h.agree (rest t A B), row1450 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1451 h.agree (rest t A B), row1452 h.agree (rest t A B)⟩, ⟨row1453 h.agree (rest t A B), row1454 h.agree (rest t A B)⟩⟩, ⟨⟨row1455 h.agree (rest t A B), row1456 h.agree (rest t A B)⟩, ⟨row1457 h.agree (rest t A B), row1458 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1459 h.agree (rest t A B), row1460 h.agree (rest t A B)⟩, ⟨row1461 h.agree (rest t A B), row1462 h.agree (rest t A B)⟩⟩, ⟨⟨row1463 h.agree (rest t A B), row1464 h.agree (rest t A B)⟩, ⟨row1469 h.agree (rest t A B), row1472 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1473 h.agree (rest t A B), row1476 h.agree (rest t A B)⟩, ⟨row1479 h.agree (rest t A B), row1480 h.agree (rest t A B)⟩⟩, ⟨⟨row1483 h.agree (rest t A B), row1484 h.agree (rest t A B)⟩, ⟨row1485 h.agree (rest t A B), row1607 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1608 h.agree (rest t A B), row1613 h.agree (rest t A B)⟩, ⟨row1614 h.agree (rest t A B), row1697 h.agree (rest t A B)⟩⟩, ⟨⟨row1698 h.agree (rest t A B), row1703 h.agree (rest t A B)⟩, ⟨row1704 h.agree (rest t A B), row1705 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1706 h.agree (rest t A B), row1749 h.agree (rest t A B)⟩, ⟨row1750 h.agree (rest t A B), row1813 h.agree (rest t A B)⟩⟩, ⟨⟨row1814 h.agree (rest t A B), row1815 h.agree (rest t A B)⟩, ⟨row1816 h.agree (rest t A B), row1833 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1834 h.agree (rest t A B), row1871 h.agree (rest t A B)⟩, ⟨row1872 h.agree (rest t A B), row1921 h.agree (rest t A B)⟩⟩, ⟨⟨row1922 h.agree (rest t A B), row1923 h.agree (rest t A B)⟩, ⟨row1924 h.agree (rest t A B), row1935 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1941 h.agree (rest t A B), row1942 h.agree (rest t A B)⟩, ⟨row2047 h.agree (rest t A B), row2048 h.agree (rest t A B)⟩⟩, ⟨⟨row2049 h.agree (rest t A B), row2050 h.agree (rest t A B)⟩, ⟨row2051 h.agree (rest t A B), row2052 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2053 h.agree (rest t A B), row2054 h.agree (rest t A B)⟩, ⟨row2065 h.agree (rest t A B), row2067 h.agree (rest t A B)⟩⟩, ⟨⟨row2074 h.agree (rest t A B), row2075 h.agree (rest t A B)⟩, ⟨row2076 h.agree (rest t A B), row2155 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2156 h.agree (rest t A B), row2165 h.agree (rest t A B)⟩, ⟨row2166 h.agree (rest t A B), row2167 h.agree (rest t A B)⟩⟩, ⟨⟨row2168 h.agree (rest t A B), row2177 h.agree (rest t A B)⟩, ⟨row2184 h.agree (rest t A B), row2241 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2242 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2243 h.agree (rest t A B)⟩, ⟨row2244 h.agree (rest t A B), row2247 h.agree (rest t A B)⟩⟩, ⟨⟨row2248 h.agree (rest t A B), row2327 h.agree (rest t A B)⟩, ⟨row2328 h.agree (rest t A B), row2333 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2334 h.agree (rest t A B), row2437 h.agree (rest t A B)⟩, ⟨row2438 h.agree (rest t A B), row2439 h.agree (rest t A B)⟩⟩, ⟨⟨row2440 h.agree (rest t A B), row2441 h.agree (rest t A B)⟩, ⟨row2443 h.agree (rest t A B), row2450 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2526 h.agree (rest t A B), row2528 h.agree (rest t A B)⟩, ⟨row2531 h.agree (rest t A B), row2532 h.agree (rest t A B)⟩⟩, ⟨⟨row2533 h.agree (rest t A B), row2534 h.agree (rest t A B)⟩, ⟨row2536 h.agree (rest t A B), row2538 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2556 h.agree (rest t A B), row2563 h.agree (rest t A B)⟩, ⟨row2681 h.agree (rest t A B), row2682 h.agree (rest t A B)⟩⟩, ⟨⟨row2683 h.agree (rest t A B), row2684 h.agree (rest t A B)⟩, ⟨row2685 h.agree (rest t A B), row2686 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row2701 h.agree (rest t A B), row2709 h.agree (rest t A B)⟩, ⟨row2710 h.agree (rest t A B), row2711 h.agree (rest t A B)⟩⟩, ⟨⟨row2811 h.agree (rest t A B), row2812 h.agree (rest t A B)⟩, ⟨row2823 h.agree (rest t A B), row2824 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2825 h.agree (rest t A B), row2826 h.agree (rest t A B)⟩, ⟨row2847 h.agree (rest t A B), row2848 h.agree (rest t A B)⟩⟩, ⟨⟨row2937 h.agree (rest t A B), row2938 h.agree (rest t A B)⟩, ⟨row2943 h.agree (rest t A B), row2944 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3029 h.agree (rest t A B), row3030 h.agree (rest t A B)⟩, ⟨row3039 h.agree (rest t A B), row3040 h.agree (rest t A B)⟩⟩, ⟨⟨row3123 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3124 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3133 h.agree (rest t A B), row3134 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3217 h.agree (rest t A B), row3218 h.agree (rest t A B)⟩, ⟨row3315 h.agree (rest t A B), row3316 h.agree (rest t A B)⟩⟩, ⟨⟨row3318 h.agree (rest t A B), row3323 h.agree (rest t A B)⟩, ⟨row3326 h.agree (rest t A B), row3329 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3339 h.agree (rest t A B), row3353 h.agree (rest t A B)⟩, ⟨row3467 h.agree (rest t A B), row3468 h.agree (rest t A B)⟩⟩, ⟨⟨row3474 h.agree (rest t A B), row3577 h.agree (rest t A B)⟩, ⟨row3578 h.agree (rest t A B), row3665 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3681 h.agree (rest t A B), row3689 h.agree (rest t A B)⟩, ⟨row3690 h.agree (rest t A B), row3777 h.agree (rest t A B)⟩⟩, ⟨⟨row3787 h.agree (rest t A B), row3788 h.agree (rest t A B)⟩, ⟨row3873 h.agree (rest t A B), row3874 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3935 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3936 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3937 h.agree (rest t A B), row3938 h.agree (rest t A B)⟩⟩, ⟨⟨row4001 h.agree (rest t A B), row4002 h.agree (rest t A B)⟩, ⟨row4014 h.agree (rest t A B), row4023 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4024 h.agree (rest t A B), row4103 h.agree (rest t A B)⟩, ⟨row4104 h.agree (rest t A B), row4105 h.agree (rest t A B)⟩⟩, ⟨⟨row4106 h.agree (rest t A B), row4114 h.agree (rest t A B)⟩, ⟨row4118 h.agree (rest t A B), row4202 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4209 h.agree (rest t A B), row4210 h.agree (rest t A B)⟩, ⟨row4225 h.agree (rest t A B), row4226 h.agree (rest t A B)⟩⟩, ⟨⟨row4310 h.agree (rest t A B), row4319 h.agree (rest t A B)⟩, ⟨row4320 h.agree (rest t A B), row4353 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4354 h.agree (rest t A B), row4417 h.agree (rest t A B)⟩, ⟨row4418 h.agree (rest t A B), row4421 h.agree (rest t A B)⟩⟩, ⟨⟨row4422 h.agree (rest t A B), row4428 h.agree (rest t A B)⟩, ⟨row4429 h.agree (rest t A B), row4430 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4448 h.agree (rest t A B), row4464 h.agree (rest t A B)⟩, ⟨row4581 h.agree (rest t A B), row4582 h.agree (rest t A B)⟩⟩, ⟨⟨row4595 h.agree (rest t A B), row4596 h.agree (rest t A B)⟩, ⟨row4612 h.agree (rest t A B), row4693 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4694 h.agree (rest t A B), row4699 h.agree (rest t A B)⟩, ⟨row4700 h.agree (rest t A B), row4777 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4778 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4781 h.agree (rest t A B)⟩, ⟨row4782 h.agree (rest t A B), row4783 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4784 h.agree (rest t A B), row4859 h.agree (rest t A B)⟩, ⟨row4860 h.agree (rest t A B), row4865 h.agree (rest t A B)⟩⟩, ⟨⟨row4866 h.agree (rest t A B), row4867 h.agree (rest t A B)⟩, ⟨row4868 h.agree (rest t A B), row4883 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4884 h.agree (rest t A B), row4959 h.agree (rest t A B)⟩, ⟨row4960 h.agree (rest t A B), row4961 h.agree (rest t A B)⟩⟩, ⟨⟨row4962 h.agree (rest t A B), row4963 h.agree (rest t A B)⟩, ⟨row4964 h.agree (rest t A B), row4968 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4971 h.agree (rest t A B), row4972 h.agree (rest t A B)⟩, ⟨row4973 h.agree (rest t A B), row4974 h.agree (rest t A B)⟩⟩, ⟨⟨row4976 h.agree (rest t A B), row5007 h.agree (rest t A B)⟩, ⟨row5065 h.agree (rest t A B), row5066 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5067 h.agree (rest t A B), row5068 h.agree (rest t A B)⟩, ⟨row5089 h.agree (rest t A B), row5090 h.agree (rest t A B)⟩⟩, ⟨⟨row5091 h.agree (rest t A B), row5093 h.agree (rest t A B)⟩, ⟨row5094 h.agree (rest t A B), row5157 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row5158 h.agree (rest t A B), row5161 h.agree (rest t A B)⟩, ⟨row5162 h.agree (rest t A B), row5164 h.agree (rest t A B)⟩⟩, ⟨⟨row5166 h.agree (rest t A B), row5169 h.agree (rest t A B)⟩, ⟨row5187 h.agree (rest t A B), row5188 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5269 h.agree (rest t A B), row5270 h.agree (rest t A B)⟩, ⟨row5271 h.agree (rest t A B), row5272 h.agree (rest t A B)⟩⟩, ⟨⟨row5277 h.agree (rest t A B), row5278 h.agree (rest t A B)⟩, ⟨row5279 h.agree (rest t A B), row5280 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5281 h.agree (rest t A B), row5283 h.agree (rest t A B)⟩, ⟨row5286 h.agree (rest t A B), row5287 h.agree (rest t A B)⟩⟩, ⟨⟨row5288 h.agree (rest t A B), row5290 h.agree (rest t A B)⟩, ⟨row5299 h.agree (rest t A B), row5319 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5443 h.agree (rest t A B), row5444 h.agree (rest t A B)⟩, ⟨row5453 h.agree (rest t A B), row5454 h.agree (rest t A B)⟩⟩, ⟨⟨row5458 h.agree (rest t A B), row5477 h.agree (rest t A B)⟩, ⟨row5551 h.agree (rest t A B), row5552 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5561 h.agree (rest t A B), row5562 h.agree (rest t A B)⟩, ⟨row5570 h.agree (rest t A B), row5572 h.agree (rest t A B)⟩⟩, ⟨⟨row5581 h.agree (rest t A B), row5667 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5668 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5669 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5670 h.agree (rest t A B), row5671 h.agree (rest t A B)⟩, ⟨row5672 h.agree (rest t A B), row5674 h.agree (rest t A B)⟩⟩, ⟨⟨row5682 h.agree (rest t A B), row5683 h.agree (rest t A B)⟩, ⟨row5684 h.agree (rest t A B), row5685 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5686 h.agree (rest t A B), row5765 h.agree (rest t A B)⟩, ⟨row5766 h.agree (rest t A B), row5767 h.agree (rest t A B)⟩⟩, ⟨⟨row5768 h.agree (rest t A B), row5777 h.agree (rest t A B)⟩, ⟨row5781 h.agree (rest t A B), row5782 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5784 h.agree (rest t A B), row5840 h.agree (rest t A B)⟩, ⟨row5843 h.agree (rest t A B), row5844 h.agree (rest t A B)⟩⟩, ⟨⟨row5911 h.agree (rest t A B), row5912 h.agree (rest t A B)⟩, ⟨row5917 h.agree (rest t A B), row5918 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5919 h.agree (rest t A B), row6011 h.agree (rest t A B)⟩, ⟨row6012 h.agree (rest t A B), row6023 h.agree (rest t A B)⟩⟩, ⟨⟨row6024 h.agree (rest t A B), row6034 h.agree (rest t A B)⟩, ⟨row6129 h.agree (rest t A B), row6130 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6159 h.agree (rest t A B), row6160 h.agree (rest t A B)⟩, ⟨row6263 h.agree (rest t A B), row6264 h.agree (rest t A B)⟩⟩, ⟨⟨row6265 h.agree (rest t A B), row6266 h.agree (rest t A B)⟩, ⟨row6268 h.agree (rest t A B), row6269 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6270 h.agree (rest t A B), row6276 h.agree (rest t A B)⟩, ⟨row6286 h.agree (rest t A B), row6345 h.agree (rest t A B)⟩⟩, ⟨⟨row6346 h.agree (rest t A B), row6347 h.agree (rest t A B)⟩, ⟨row6348 h.agree (rest t A B), row6352 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6353 h.agree (rest t A B), row6354 h.agree (rest t A B)⟩, ⟨row6356 h.agree (rest t A B), row6357 h.agree (rest t A B)⟩⟩, ⟨⟨row6358 h.agree (rest t A B), row6360 h.agree (rest t A B)⟩, ⟨row6362 h.agree (rest t A B), row6363 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6368 h.agree (rest t A B), row6376 h.agree (rest t A B)⟩, ⟨row6397 h.agree (rest t A B), row6493 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6494 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6495 h.agree (rest t A B)⟩, ⟨row6496 h.agree (rest t A B), row6563 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6564 h.agree (rest t A B), row6649 h.agree (rest t A B)⟩, ⟨row6650 h.agree (rest t A B), row6747 h.agree (rest t A B)⟩⟩, ⟨⟨row6748 h.agree (rest t A B), row6827 h.agree (rest t A B)⟩, ⟨row6855 h.agree (rest t A B), row6856 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6951 h.agree (rest t A B), row6952 h.agree (rest t A B)⟩, ⟨row7067 h.agree (rest t A B), row7068 h.agree (rest t A B)⟩⟩, ⟨⟨row7199 h.agree (rest t A B), row7204 h.agree (rest t A B)⟩, ⟨row7273 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7274 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row7275 h.agree (rest t A B), row7276 h.agree (rest t A B)⟩, ⟨row7278 h.agree (rest t A B), row7364 h.agree (rest t A B)⟩⟩, ⟨⟨row7365 h.agree (rest t A B), row7372 h.agree (rest t A B)⟩, ⟨row7392 h.agree (rest t A B), row7541 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row7542 h.agree (rest t A B), row7646 h.agree (rest t A B)⟩, ⟨row7648 h.agree (rest t A B), row7655 h.agree (rest t A B)⟩⟩, ⟨⟨row7656 h.agree (rest t A B), row7766 h.agree (rest t A B)⟩, ⟨row7799 h.agree (rest t A B), row7860 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7861 h.agree (rest t A B), row7862 h.agree (rest t A B)⟩, ⟨row7953 h.agree (rest t A B), row7954 h.agree (rest t A B)⟩⟩, ⟨⟨row7964 h.agree (rest t A B), row7966 h.agree (rest t A B)⟩, ⟨row8051 h.agree (rest t A B), row8052 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8123 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8124 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8129 h.agree (rest t A B), row8130 h.agree (rest t A B)⟩⟩, ⟨⟨row8136 h.agree (rest t A B), row8201 h.agree (rest t A B)⟩, ⟨row8202 h.agree (rest t A B), row8207 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8208 h.agree (rest t A B), row8307 h.agree (rest t A B)⟩, ⟨row8308 h.agree (rest t A B), row8309 h.agree (rest t A B)⟩⟩, ⟨⟨row8310 h.agree (rest t A B), row8312 h.agree (rest t A B)⟩, ⟨row8318 h.agree (rest t A B), row8324 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8405 h.agree (rest t A B), row8406 h.agree (rest t A B)⟩, ⟨row8407 h.agree (rest t A B), row8408 h.agree (rest t A B)⟩⟩, ⟨⟨row8423 h.agree (rest t A B), row8424 h.agree (rest t A B)⟩, ⟨row8493 h.agree (rest t A B), row8494 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8496 h.agree (rest t A B), row8500 h.agree (rest t A B)⟩, ⟨row8506 h.agree (rest t A B), row8530 h.agree (rest t A B)⟩⟩, ⟨⟨row8584 h.agree (rest t A B), row8585 h.agree (rest t A B)⟩, ⟨row8586 h.agree (rest t A B), row8591 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8592 h.agree (rest t A B), row8595 h.agree (rest t A B)⟩, ⟨row8596 h.agree (rest t A B), row8602 h.agree (rest t A B)⟩⟩, ⟨⟨row8622 h.agree (rest t A B), row8741 h.agree (rest t A B)⟩, ⟨row8742 h.agree (rest t A B), row8744 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8755 h.agree (rest t A B), row8756 h.agree (rest t A B)⟩, ⟨row8814 h.agree (rest t A B), row8867 h.agree (rest t A B)⟩⟩, ⟨⟨row8868 h.agree (rest t A B), row8870 h.agree (rest t A B)⟩, ⟨row8895 h.agree (rest t A B), row8896 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9001 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9002 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9003 h.agree (rest t A B), row9093 h.agree (rest t A B)⟩⟩, ⟨⟨row9123 h.agree (rest t A B), row9179 h.agree (rest t A B)⟩, ⟨row9269 h.agree (rest t A B), row9281 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9363 h.agree (rest t A B), row9367 h.agree (rest t A B)⟩, ⟨row9513 h.agree (rest t A B), row9641 h.agree (rest t A B)⟩⟩, ⟨⟨row9689 h.agree (rest t A B), row9755 h.agree (rest t A B)⟩, ⟨row9831 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9834 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9846 h.agree (rest t A B), row9912 h.agree (rest t A B)⟩, ⟨row10038 h.agree (rest t A B), row10042 h.agree (rest t A B)⟩⟩, ⟨⟨row10162 h.agree (rest t A B), row10316 h.agree (rest t A B)⟩, ⟨row10398 h.agree (rest t A B), row10504 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10632 h.agree (rest t A B), row10640 h.agree (rest t A B)⟩, ⟨row10642 h.agree (rest t A B), row10716 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row10717 h.agree (rest t A B), row10718 h.agree (rest t A B)⟩, ⟨row10781 h.agree (rest t A B), row10782 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10788 h.agree (rest t A B), row10880 h.agree (rest t A B)⟩, ⟨row10887 h.agree (rest t A B), row10892 h.agree (rest t A B)⟩⟩, ⟨⟨row10957 h.agree (rest t A B), row10958 h.agree (rest t A B)⟩, ⟨row11045 h.agree (rest t A B), row11046 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11138 h.agree (rest t A B), row11144 h.agree (rest t A B)⟩, ⟨row11146 h.agree (rest t A B), row11149 h.agree (rest t A B)⟩⟩, ⟨⟨row11150 h.agree (rest t A B), row11160 h.agree (rest t A B)⟩, ⟨row11161 h.agree (rest t A B), row11175 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11272 h.agree (rest t A B), row11283 h.agree (rest t A B)⟩, ⟨row11284 h.agree (rest t A B), row11340 h.agree (rest t A B)⟩⟩, ⟨⟨row11402 h.agree (rest t A B), row11411 h.agree (rest t A B)⟩, ⟨row11412 h.agree (rest t A B), row11479 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row11480 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13055 h.agree (rest t A B)⟩, ⟨row13056 h.agree (rest t A B), row13059 h.agree (rest t A B)⟩⟩, ⟨⟨row13060 h.agree (rest t A B), row13076 h.agree (rest t A B)⟩, ⟨row13139 h.agree (rest t A B), row13140 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row13145 h.agree (rest t A B), row13146 h.agree (rest t A B)⟩, ⟨row13241 h.agree (rest t A B), row13242 h.agree (rest t A B)⟩⟩, ⟨⟨row13244 h.agree (rest t A B), row13250 h.agree (rest t A B)⟩, ⟨row13259 h.agree (rest t A B), row13260 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13265 h.agree (rest t A B), row13266 h.agree (rest t A B)⟩, ⟨row13353 h.agree (rest t A B), row13354 h.agree (rest t A B)⟩⟩, ⟨⟨row13355 h.agree (rest t A B), row13356 h.agree (rest t A B)⟩, ⟨row13425 h.agree (rest t A B), row13426 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13439 h.agree (rest t A B), row13440 h.agree (rest t A B)⟩, ⟨row13442 h.agree (rest t A B), row13447 h.agree (rest t A B)⟩⟩, ⟨⟨row13448 h.agree (rest t A B), row13523 h.agree (rest t A B)⟩, ⟨row13524 h.agree (rest t A B), row13525 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13526 h.agree (rest t A B), row13527 h.agree (rest t A B)⟩, ⟨row13529 h.agree (rest t A B), row13530 h.agree (rest t A B)⟩⟩, ⟨⟨row13543 h.agree (rest t A B), row13544 h.agree (rest t A B)⟩, ⟨row13550 h.agree (rest t A B), row13647 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13648 h.agree (rest t A B), row13649 h.agree (rest t A B)⟩, ⟨row13654 h.agree (rest t A B), row13657 h.agree (rest t A B)⟩⟩, ⟨⟨row13675 h.agree (rest t A B), row13676 h.agree (rest t A B)⟩, ⟨row13678 h.agree (rest t A B), row13767 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13771 h.agree (rest t A B), row13772 h.agree (rest t A B)⟩, ⟨row13775 h.agree (rest t A B), row13776 h.agree (rest t A B)⟩⟩, ⟨⟨row13859 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13860 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13861 h.agree (rest t A B), row13862 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13867 h.agree (rest t A B), row13868 h.agree (rest t A B)⟩, ⟨row13869 h.agree (rest t A B), row13885 h.agree (rest t A B)⟩⟩, ⟨⟨row13943 h.agree (rest t A B), row13944 h.agree (rest t A B)⟩, ⟨row13945 h.agree (rest t A B), row13947 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13948 h.agree (rest t A B), row13952 h.agree (rest t A B)⟩, ⟨row13953 h.agree (rest t A B), row13964 h.agree (rest t A B)⟩⟩, ⟨⟨row13972 h.agree (rest t A B), row14059 h.agree (rest t A B)⟩, ⟨row14060 h.agree (rest t A B), row14069 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14070 h.agree (rest t A B), row14071 h.agree (rest t A B)⟩, ⟨row14072 h.agree (rest t A B), row14101 h.agree (rest t A B)⟩⟩, ⟨⟨row14173 h.agree (rest t A B), row14174 h.agree (rest t A B)⟩, ⟨row14184 h.agree (rest t A B), row14185 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14186 h.agree (rest t A B), row14223 h.agree (rest t A B)⟩, ⟨row14265 h.agree (rest t A B), row14266 h.agree (rest t A B)⟩⟩, ⟨⟨row14279 h.agree (rest t A B), row14280 h.agree (rest t A B)⟩, ⟨row14285 h.agree (rest t A B), row14286 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14355 h.agree (rest t A B), row14356 h.agree (rest t A B)⟩, ⟨row14357 h.agree (rest t A B), row14358 h.agree (rest t A B)⟩⟩, ⟨⟨row14360 h.agree (rest t A B), row14363 h.agree (rest t A B)⟩, ⟨row14365 h.agree (rest t A B), row14373 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14374 h.agree (rest t A B), row14384 h.agree (rest t A B)⟩, ⟨row14388 h.agree (rest t A B), row14395 h.agree (rest t A B)⟩⟩, ⟨⟨row14503 h.agree (rest t A B), row14504 h.agree (rest t A B)⟩, ⟨row14508 h.agree (rest t A B), row14509 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14511 h.agree (rest t A B), row14512 h.agree (rest t A B)⟩, ⟨row14516 h.agree (rest t A B), row14603 h.agree (rest t A B)⟩⟩, ⟨⟨row14604 h.agree (rest t A B), row14607 h.agree (rest t A B)⟩, ⟨row14608 h.agree (rest t A B), row14611 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14612 h.agree (rest t A B), row14632 h.agree (rest t A B)⟩, ⟨row14647 h.agree (rest t A B), row14709 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14710 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14712 h.agree (rest t A B)⟩, ⟨row14717 h.agree (rest t A B), row14718 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14723 h.agree (rest t A B), row14729 h.agree (rest t A B)⟩, ⟨row14734 h.agree (rest t A B), row14741 h.agree (rest t A B)⟩⟩, ⟨⟨row14743 h.agree (rest t A B), row14821 h.agree (rest t A B)⟩, ⟨row14822 h.agree (rest t A B), row14824 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14889 h.agree (rest t A B), row14890 h.agree (rest t A B)⟩, ⟨row14894 h.agree (rest t A B), row14979 h.agree (rest t A B)⟩⟩, ⟨⟨row14980 h.agree (rest t A B), row14985 h.agree (rest t A B)⟩, ⟨row14986 h.agree (rest t A B), row15062 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row15063 h.agree (rest t A B), row15066 h.agree (rest t A B)⟩, ⟨row15069 h.agree (rest t A B), row15071 h.agree (rest t A B)⟩⟩, ⟨⟨row15085 h.agree (rest t A B), row15187 h.agree (rest t A B)⟩, ⟨row15193 h.agree (rest t A B), row15194 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15196 h.agree (rest t A B), row15298 h.agree (rest t A B)⟩, ⟨row15313 h.agree (rest t A B), row15314 h.agree (rest t A B)⟩⟩, ⟨⟨row15409 h.agree (rest t A B), row15410 h.agree (rest t A B)⟩, ⟨row15411 h.agree (rest t A B), row15412 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15413 h.agree (rest t A B), row15423 h.agree (rest t A B)⟩, ⟨row15426 h.agree (rest t A B), row15433 h.agree (rest t A B)⟩⟩, ⟨⟨row15507 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15508 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15509 h.agree (rest t A B), row15510 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15519 h.agree (rest t A B), row15520 h.agree (rest t A B)⟩, ⟨row15521 h.agree (rest t A B), row15522 h.agree (rest t A B)⟩⟩, ⟨⟨row15547 h.agree (rest t A B), row15548 h.agree (rest t A B)⟩, ⟨row15595 h.agree (rest t A B), row15596 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15597 h.agree (rest t A B), row15598 h.agree (rest t A B)⟩, ⟨row15607 h.agree (rest t A B), row15608 h.agree (rest t A B)⟩⟩, ⟨⟨row15689 h.agree (rest t A B), row15690 h.agree (rest t A B)⟩, ⟨row15697 h.agree (rest t A B), row15698 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15707 h.agree (rest t A B), row15727 h.agree (rest t A B)⟩, ⟨row15746 h.agree (rest t A B), row15803 h.agree (rest t A B)⟩⟩, ⟨⟨row15804 h.agree (rest t A B), row15805 h.agree (rest t A B)⟩, ⟨row15807 h.agree (rest t A B), row15810 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15811 h.agree (rest t A B), row15827 h.agree (rest t A B)⟩, ⟨row15921 h.agree (rest t A B), row15922 h.agree (rest t A B)⟩⟩, ⟨⟨row15923 h.agree (rest t A B), row15924 h.agree (rest t A B)⟩, ⟨row15925 h.agree (rest t A B), row15929 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16005 h.agree (rest t A B), row16006 h.agree (rest t A B)⟩, ⟨row16009 h.agree (rest t A B), row16010 h.agree (rest t A B)⟩⟩, ⟨⟨row16015 h.agree (rest t A B), row16131 h.agree (rest t A B)⟩, ⟨row16132 h.agree (rest t A B), row16133 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16134 h.agree (rest t A B), row16149 h.agree (rest t A B)⟩, ⟨row16150 h.agree (rest t A B), row16151 h.agree (rest t A B)⟩⟩, ⟨⟨row16245 h.agree (rest t A B), row16246 h.agree (rest t A B)⟩, ⟨row16247 h.agree (rest t A B), row16248 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16249 h.agree (rest t A B), row16253 h.agree (rest t A B)⟩, ⟨row16254 h.agree (rest t A B), row16255 h.agree (rest t A B)⟩⟩, ⟨⟨row16258 h.agree (rest t A B), row16273 h.agree (rest t A B)⟩, ⟨row16286 h.agree (rest t A B), row16381 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row16382 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16383 h.agree (rest t A B)⟩, ⟨row16384 h.agree (rest t A B), row16385 h.agree (rest t A B)⟩⟩, ⟨⟨row16386 h.agree (rest t A B), row16455 h.agree (rest t A B)⟩, ⟨row16456 h.agree (rest t A B), row16457 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16460 h.agree (rest t A B), row16467 h.agree (rest t A B)⟩, ⟨row16468 h.agree (rest t A B), row16478 h.agree (rest t A B)⟩⟩, ⟨⟨row16485 h.agree (rest t A B), row16549 h.agree (rest t A B)⟩, ⟨row16550 h.agree (rest t A B), row16555 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16556 h.agree (rest t A B), row16564 h.agree (rest t A B)⟩, ⟨row16653 h.agree (rest t A B), row16654 h.agree (rest t A B)⟩⟩, ⟨⟨row16655 h.agree (rest t A B), row16656 h.agree (rest t A B)⟩, ⟨row16665 h.agree (rest t A B), row16733 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16734 h.agree (rest t A B), row16739 h.agree (rest t A B)⟩, ⟨row16740 h.agree (rest t A B), row16827 h.agree (rest t A B)⟩⟩, ⟨⟨row16828 h.agree (rest t A B), row16829 h.agree (rest t A B)⟩, ⟨row16835 h.agree (rest t A B), row16837 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16842 h.agree (rest t A B), row16854 h.agree (rest t A B)⟩, ⟨row16943 h.agree (rest t A B), row16945 h.agree (rest t A B)⟩⟩, ⟨⟨row16946 h.agree (rest t A B), row16947 h.agree (rest t A B)⟩, ⟨row16948 h.agree (rest t A B), row16964 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16971 h.agree (rest t A B), row16972 h.agree (rest t A B)⟩, ⟨row17063 h.agree (rest t A B), row17064 h.agree (rest t A B)⟩⟩, ⟨⟨row17069 h.agree (rest t A B), row17070 h.agree (rest t A B)⟩, ⟨row17147 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17148 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row17153 h.agree (rest t A B), row17154 h.agree (rest t A B)⟩, ⟨row17219 h.agree (rest t A B), row17220 h.agree (rest t A B)⟩⟩, ⟨⟨row17232 h.agree (rest t A B), row17235 h.agree (rest t A B)⟩, ⟨row17236 h.agree (rest t A B), row17317 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17318 h.agree (rest t A B), row17331 h.agree (rest t A B)⟩, ⟨row17332 h.agree (rest t A B), row17334 h.agree (rest t A B)⟩⟩, ⟨⟨row17435 h.agree (rest t A B), row17436 h.agree (rest t A B)⟩, ⟨row17437 h.agree (rest t A B), row17537 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17538 h.agree (rest t A B), row17631 h.agree (rest t A B)⟩, ⟨row17632 h.agree (rest t A B), row17633 h.agree (rest t A B)⟩⟩, ⟨⟨row17635 h.agree (rest t A B), row17733 h.agree (rest t A B)⟩, ⟨row17744 h.agree (rest t A B), row17747 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17748 h.agree (rest t A B), row17750 h.agree (rest t A B)⟩, ⟨row17873 h.agree (rest t A B), row17877 h.agree (rest t A B)⟩⟩, ⟨⟨row17878 h.agree (rest t A B), row17881 h.agree (rest t A B)⟩, ⟨row17882 h.agree (rest t A B), row17969 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17970 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17973 h.agree (rest t A B)⟩, ⟨row17974 h.agree (rest t A B), row18043 h.agree (rest t A B)⟩⟩, ⟨⟨row18044 h.agree (rest t A B), row18075 h.agree (rest t A B)⟩, ⟨row18083 h.agree (rest t A B), row18169 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18176 h.agree (rest t A B), row18269 h.agree (rest t A B)⟩, ⟨row18270 h.agree (rest t A B), row18273 h.agree (rest t A B)⟩⟩, ⟨⟨row18371 h.agree (rest t A B), row18372 h.agree (rest t A B)⟩, ⟨row18373 h.agree (rest t A B), row18437 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18438 h.agree (rest t A B), row18461 h.agree (rest t A B)⟩, ⟨row18567 h.agree (rest t A B), row18568 h.agree (rest t A B)⟩⟩, ⟨⟨row18649 h.agree (rest t A B), row18650 h.agree (rest t A B)⟩, ⟨row18733 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18734 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row18735 h.agree (rest t A B), row18736 h.agree (rest t A B)⟩, ⟨row18739 h.agree (rest t A B), row18740 h.agree (rest t A B)⟩⟩, ⟨⟨row18809 h.agree (rest t A B), row18810 h.agree (rest t A B)⟩, ⟨row18811 h.agree (rest t A B), row18812 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row18821 h.agree (rest t A B), row18825 h.agree (rest t A B)⟩, ⟨row18826 h.agree (rest t A B), row18891 h.agree (rest t A B)⟩⟩, ⟨⟨row18892 h.agree (rest t A B), row18893 h.agree (rest t A B)⟩, ⟨row18894 h.agree (rest t A B), row18895 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18897 h.agree (rest t A B), row18899 h.agree (rest t A B)⟩, ⟨row18901 h.agree (rest t A B), row18902 h.agree (rest t A B)⟩⟩, ⟨⟨row18907 h.agree (rest t A B), row18909 h.agree (rest t A B)⟩, ⟨row18910 h.agree (rest t A B), row19015 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19016 h.agree (rest t A B), row19017 h.agree (rest t A B)⟩, ⟨row19018 h.agree (rest t A B), row19055 h.agree (rest t A B)⟩⟩, ⟨⟨row19105 h.agree (rest t A B), row19106 h.agree (rest t A B)⟩, ⟨row19109 h.agree (rest t A B), row19124 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19195 h.agree (rest t A B), row19196 h.agree (rest t A B)⟩, ⟨row19197 h.agree (rest t A B), row19198 h.agree (rest t A B)⟩⟩, ⟨⟨row19199 h.agree (rest t A B), row19200 h.agree (rest t A B)⟩, ⟨row19206 h.agree (rest t A B), row19209 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19210 h.agree (rest t A B), row19295 h.agree (rest t A B)⟩, ⟨row19296 h.agree (rest t A B), row19297 h.agree (rest t A B)⟩⟩, ⟨⟨row19299 h.agree (rest t A B), row19302 h.agree (rest t A B)⟩, ⟨row19304 h.agree (rest t A B), row19306 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19307 h.agree (rest t A B), row19308 h.agree (rest t A B)⟩, ⟨row19310 h.agree (rest t A B), row19329 h.agree (rest t A B)⟩⟩, ⟨⟨row19330 h.agree (rest t A B), row19331 h.agree (rest t A B)⟩, ⟨row19429 h.agree (rest t A B), row19430 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19439 h.agree (rest t A B), row19443 h.agree (rest t A B)⟩, ⟨row19444 h.agree (rest t A B), row19451 h.agree (rest t A B)⟩⟩, ⟨⟨row19452 h.agree (rest t A B), row19539 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19540 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19541 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19542 h.agree (rest t A B), row19551 h.agree (rest t A B)⟩, ⟨row19552 h.agree (rest t A B), row19557 h.agree (rest t A B)⟩⟩, ⟨⟨row19558 h.agree (rest t A B), row19627 h.agree (rest t A B)⟩, ⟨row19628 h.agree (rest t A B), row19629 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row19635 h.agree (rest t A B), row19636 h.agree (rest t A B)⟩, ⟨row19637 h.agree (rest t A B), row19638 h.agree (rest t A B)⟩⟩, ⟨⟨row19639 h.agree (rest t A B), row19640 h.agree (rest t A B)⟩, ⟨row19661 h.agree (rest t A B), row19662 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19745 h.agree (rest t A B), row19746 h.agree (rest t A B)⟩, ⟨row19749 h.agree (rest t A B), row19750 h.agree (rest t A B)⟩⟩, ⟨⟨row19775 h.agree (rest t A B), row19776 h.agree (rest t A B)⟩, ⟨row19798 h.agree (rest t A B), row19857 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19858 h.agree (rest t A B), row19876 h.agree (rest t A B)⟩, ⟨row19961 h.agree (rest t A B), row19962 h.agree (rest t A B)⟩⟩, ⟨⟨row19965 h.agree (rest t A B), row20061 h.agree (rest t A B)⟩, ⟨row20062 h.agree (rest t A B), row20067 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20068 h.agree (rest t A B), row20069 h.agree (rest t A B)⟩, ⟨row20070 h.agree (rest t A B), row20081 h.agree (rest t A B)⟩⟩, ⟨⟨row20082 h.agree (rest t A B), row20086 h.agree (rest t A B)⟩, ⟨row20213 h.agree (rest t A B), row20215 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20217 h.agree (rest t A B), row20218 h.agree (rest t A B)⟩, ⟨row20219 h.agree (rest t A B), row20220 h.agree (rest t A B)⟩⟩, ⟨⟨row20221 h.agree (rest t A B), row20222 h.agree (rest t A B)⟩, ⟨row20313 h.agree (rest t A B), row20314 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20323 h.agree (rest t A B), row20327 h.agree (rest t A B)⟩, ⟨row20328 h.agree (rest t A B), row20331 h.agree (rest t A B)⟩⟩, ⟨⟨row20332 h.agree (rest t A B), row20367 h.agree (rest t A B)⟩, ⟨row20419 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20420 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row20421 h.agree (rest t A B), row20422 h.agree (rest t A B)⟩, ⟨row20423 h.agree (rest t A B), row20424 h.agree (rest t A B)⟩⟩, ⟨⟨row20433 h.agree (rest t A B), row20434 h.agree (rest t A B)⟩, ⟨row20491 h.agree (rest t A B), row20492 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20495 h.agree (rest t A B), row20496 h.agree (rest t A B)⟩, ⟨row20571 h.agree (rest t A B), row20572 h.agree (rest t A B)⟩⟩, ⟨⟨row20575 h.agree (rest t A B), row20576 h.agree (rest t A B)⟩, ⟨row20669 h.agree (rest t A B), row20670 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row20671 h.agree (rest t A B), row20672 h.agree (rest t A B)⟩, ⟨row20673 h.agree (rest t A B), row20675 h.agree (rest t A B)⟩⟩, ⟨⟨row20676 h.agree (rest t A B), row20680 h.agree (rest t A B)⟩, ⟨row20685 h.agree (rest t A B), row20695 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20771 h.agree (rest t A B), row20772 h.agree (rest t A B)⟩, ⟨row20773 h.agree (rest t A B), row20774 h.agree (rest t A B)⟩⟩, ⟨⟨row20776 h.agree (rest t A B), row20779 h.agree (rest t A B)⟩, ⟨row20780 h.agree (rest t A B), row20785 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20786 h.agree (rest t A B), row20855 h.agree (rest t A B)⟩, ⟨row20856 h.agree (rest t A B), row20861 h.agree (rest t A B)⟩⟩, ⟨⟨row20862 h.agree (rest t A B), row20941 h.agree (rest t A B)⟩, ⟨row20942 h.agree (rest t A B), row20953 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20954 h.agree (rest t A B), row20961 h.agree (rest t A B)⟩, ⟨row20962 h.agree (rest t A B), row20964 h.agree (rest t A B)⟩⟩, ⟨⟨row21061 h.agree (rest t A B), row21062 h.agree (rest t A B)⟩, ⟨row21068 h.agree (rest t A B), row21069 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21070 h.agree (rest t A B), row21071 h.agree (rest t A B)⟩, ⟨row21072 h.agree (rest t A B), row21074 h.agree (rest t A B)⟩⟩, ⟨⟨row21091 h.agree (rest t A B), row21161 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row21162 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21163 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21164 h.agree (rest t A B), row21172 h.agree (rest t A B)⟩, ⟨row21176 h.agree (rest t A B), row21267 h.agree (rest t A B)⟩⟩, ⟨⟨row21268 h.agree (rest t A B), row21281 h.agree (rest t A B)⟩, ⟨row21282 h.agree (rest t A B), row21283 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21284 h.agree (rest t A B), row21293 h.agree (rest t A B)⟩, ⟨row21359 h.agree (rest t A B), row21360 h.agree (rest t A B)⟩⟩, ⟨⟨row21448 h.agree (rest t A B), row21449 h.agree (rest t A B)⟩, ⟨row21450 h.agree (rest t A B), row21535 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21536 h.agree (rest t A B), row21541 h.agree (rest t A B)⟩, ⟨row21546 h.agree (rest t A B), row21671 h.agree (rest t A B)⟩⟩, ⟨⟨row21679 h.agree (rest t A B), row21680 h.agree (rest t A B)⟩, ⟨row21783 h.agree (rest t A B), row21784 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row21795 h.agree (rest t A B), row21803 h.agree (rest t A B)⟩, ⟨row21804 h.agree (rest t A B), row21895 h.agree (rest t A B)⟩⟩, ⟨⟨row21896 h.agree (rest t A B), row21900 h.agree (rest t A B)⟩, ⟨row21903 h.agree (rest t A B), row21969 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row21970 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21971 h.agree (rest t A B)⟩, ⟨row21972 h.agree (rest t A B), row21973 h.agree (rest t A B)⟩⟩, ⟨⟨row21974 h.agree (rest t A B), row22049 h.agree (rest t A B)⟩, ⟨row22050 h.agree (rest t A B), row22055 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22056 h.agree (rest t A B), row22146 h.agree (rest t A B)⟩, ⟨row22149 h.agree (rest t A B), row22150 h.agree (rest t A B)⟩⟩, ⟨⟨row22243 h.agree (rest t A B), row22244 h.agree (rest t A B)⟩, ⟨row22249 h.agree (rest t A B), row22254 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22264 h.agree (rest t A B), row22268 h.agree (rest t A B)⟩, ⟨row22371 h.agree (rest t A B), row22372 h.agree (rest t A B)⟩⟩, ⟨⟨row22439 h.agree (rest t A B), row22440 h.agree (rest t A B)⟩, ⟨row22442 h.agree (rest t A B), row22545 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22546 h.agree (rest t A B), row22547 h.agree (rest t A B)⟩, ⟨row22548 h.agree (rest t A B), row22625 h.agree (rest t A B)⟩⟩, ⟨⟨row22626 h.agree (rest t A B), row22632 h.agree (rest t A B)⟩, ⟨row22634 h.agree (rest t A B), row22644 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22646 h.agree (rest t A B), row22654 h.agree (rest t A B)⟩, ⟨row22723 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22724 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row22725 h.agree (rest t A B), row22729 h.agree (rest t A B)⟩, ⟨row22730 h.agree (rest t A B), row22797 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22798 h.agree (rest t A B), row22799 h.agree (rest t A B)⟩, ⟨row22800 h.agree (rest t A B), row22810 h.agree (rest t A B)⟩⟩, ⟨⟨row22877 h.agree (rest t A B), row22878 h.agree (rest t A B)⟩, ⟨row22880 h.agree (rest t A B), row22881 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22882 h.agree (rest t A B), row22883 h.agree (rest t A B)⟩, ⟨row22884 h.agree (rest t A B), row22887 h.agree (rest t A B)⟩⟩, ⟨⟨row22900 h.agree (rest t A B), row22975 h.agree (rest t A B)⟩, ⟨row22976 h.agree (rest t A B), row22979 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row22980 h.agree (rest t A B), row23077 h.agree (rest t A B)⟩, ⟨row23078 h.agree (rest t A B), row23168 h.agree (rest t A B)⟩⟩, ⟨⟨row23169 h.agree (rest t A B), row23170 h.agree (rest t A B)⟩, ⟨row23171 h.agree (rest t A B), row23172 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23176 h.agree (rest t A B), row23178 h.agree (rest t A B)⟩, ⟨row23256 h.agree (rest t A B), row23265 h.agree (rest t A B)⟩⟩, ⟨⟨row23266 h.agree (rest t A B), row23267 h.agree (rest t A B)⟩, ⟨row23268 h.agree (rest t A B), row23281 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23375 h.agree (rest t A B), row23376 h.agree (rest t A B)⟩, ⟨row23378 h.agree (rest t A B), row23389 h.agree (rest t A B)⟩⟩, ⟨⟨row23390 h.agree (rest t A B), row23495 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23496 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23497 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23498 h.agree (rest t A B), row23513 h.agree (rest t A B)⟩, ⟨row23514 h.agree (rest t A B), row23585 h.agree (rest t A B)⟩⟩, ⟨⟨row23586 h.agree (rest t A B), row23589 h.agree (rest t A B)⟩, ⟨row23597 h.agree (rest t A B), row23600 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row23603 h.agree (rest t A B), row23701 h.agree (rest t A B)⟩, ⟨row23702 h.agree (rest t A B), row23703 h.agree (rest t A B)⟩⟩, ⟨⟨row23704 h.agree (rest t A B), row23719 h.agree (rest t A B)⟩, ⟨row23720 h.agree (rest t A B), row23789 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23790 h.agree (rest t A B), row23791 h.agree (rest t A B)⟩, ⟨row23899 h.agree (rest t A B), row23900 h.agree (rest t A B)⟩⟩, ⟨⟨row23901 h.agree (rest t A B), row23905 h.agree (rest t A B)⟩, ⟨row23906 h.agree (rest t A B), row24017 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24018 h.agree (rest t A B), row24025 h.agree (rest t A B)⟩, ⟨row24027 h.agree (rest t A B), row24030 h.agree (rest t A B)⟩⟩, ⟨⟨row24033 h.agree (rest t A B), row24042 h.agree (rest t A B)⟩, ⟨row24145 h.agree (rest t A B), row24146 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24147 h.agree (rest t A B), row24150 h.agree (rest t A B)⟩, ⟨row24153 h.agree (rest t A B), row24154 h.agree (rest t A B)⟩⟩, ⟨⟨row24155 h.agree (rest t A B), row24235 h.agree (rest t A B)⟩, ⟨row24236 h.agree (rest t A B), row24257 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row24258 h.agree (rest t A B), row24353 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24354 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24365 h.agree (rest t A B)⟩⟩, ⟨⟨row24371 h.agree (rest t A B), row24372 h.agree (rest t A B)⟩, ⟨row24443 h.agree (rest t A B), row24444 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24447 h.agree (rest t A B), row24448 h.agree (rest t A B)⟩, ⟨row24537 h.agree (rest t A B), row24538 h.agree (rest t A B)⟩⟩, ⟨⟨row24540 h.agree (rest t A B), row24543 h.agree (rest t A B)⟩, ⟨row24544 h.agree (rest t A B), row24548 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24562 h.agree (rest t A B), row24657 h.agree (rest t A B)⟩, ⟨row24658 h.agree (rest t A B), row24661 h.agree (rest t A B)⟩⟩, ⟨⟨row24662 h.agree (rest t A B), row24773 h.agree (rest t A B)⟩, ⟨row24774 h.agree (rest t A B), row24841 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24842 h.agree (rest t A B), row24931 h.agree (rest t A B)⟩, ⟨row24932 h.agree (rest t A B), row24933 h.agree (rest t A B)⟩⟩, ⟨⟨row24938 h.agree (rest t A B), row24940 h.agree (rest t A B)⟩, ⟨row24944 h.agree (rest t A B), row25039 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25040 h.agree (rest t A B), row25053 h.agree (rest t A B)⟩, ⟨row25054 h.agree (rest t A B), row25143 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row25144 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25146 h.agree (rest t A B)⟩, ⟨row25150 h.agree (rest t A B), row25216 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25222 h.agree (rest t A B), row25310 h.agree (rest t A B)⟩, ⟨row25312 h.agree (rest t A B), row25394 h.agree (rest t A B)⟩⟩, ⟨⟨row25496 h.agree (rest t A B), row25566 h.agree (rest t A B)⟩, ⟨row25576 h.agree (rest t A B), row25676 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25782 h.agree (rest t A B), row25872 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c25873 h, c25874 h⟩⟩, ⟨⟨c25875, c25876⟩, ⟨c25877, c25880⟩⟩⟩, ⟨⟨⟨c25881, c25884⟩, ⟨c25886, c25888⟩⟩, ⟨⟨c25889 h, c25892⟩, ⟨c25893, c25896⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c25897, c25904 h⟩, ⟨c25905 h, c25906⟩⟩, ⟨⟨c25907, c25908⟩, ⟨c25909, c25911⟩⟩⟩, ⟨⟨⟨c25912, c25915⟩, ⟨c25917, c25919⟩⟩, ⟨⟨c25920 h, c25923⟩, ⟨c25924, c25927⟩⟩⟩⟩, ⟨⟨⟨⟨c25928, c25930⟩, ⟨c25932, c25934⟩⟩, ⟨⟨c25935 h, c25936 h⟩, ⟨c25937, c25938⟩⟩⟩, ⟨⟨⟨c25939, c25940⟩, ⟨c25942, c25946⟩⟩, ⟨⟨c25948, c25950⟩, ⟨c25951 h, c25952⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25953, c25955⟩, ⟨c25956, c25957⟩⟩, ⟨⟨c25958, c25959⟩, ⟨c25961, c25962 h⟩⟩⟩, ⟨⟨⟨c25963, c25964 h⟩, ⟨c25965, c25966 h⟩⟩, ⟨⟨c25967 h, c25969⟩, ⟨c25973, c25977⟩⟩⟩⟩, ⟨⟨⟨⟨c25978 h, c25979⟩, ⟨c25980 h, c25981⟩⟩, ⟨⟨c25982 h, c25983⟩, ⟨c25984, c25986⟩⟩⟩, ⟨⟨⟨c25988, c25990⟩, ⟨c25993 h, c25995 h⟩⟩, ⟨⟨c25996, c26005 h⟩, ⟨c26006 h, c26007⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c26009, c26010⟩, ⟨c26013, c26014⟩⟩, ⟨⟨c26017 h, c26019 h⟩, ⟨c26020, c26021 h⟩⟩⟩, ⟨⟨⟨c26023, c26024⟩, ⟨c26027, c26028⟩⟩, ⟨⟨c26031, c26033⟩, ⟨c26035, c26036 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26037 h, c26039⟩, ⟨c26040, c26041⟩⟩, ⟨⟨c26047, c26049⟩, ⟨c26051, c26052 h⟩⟩⟩, ⟨⟨⟨c26053, c26054⟩, ⟨c26058, c26067 h⟩⟩, ⟨⟨c26069 h, c26071 h⟩, ⟨c26072 h, c26073⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26074, c26075⟩, ⟨c26076, c26077⟩⟩, ⟨⟨c26078, c26079⟩, ⟨c26082, c26084⟩⟩⟩, ⟨⟨⟨c26086, c26087 h⟩, ⟨c26088, c26089⟩⟩, ⟨⟨c26093, c26094⟩, ⟨c26102 h, c26103 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26105, c26106⟩, ⟨c26107, c26109⟩⟩, ⟨⟨c26110, c26111⟩, ⟨c26113, c26115⟩⟩⟩, ⟨⟨⟨c26117, c26118 h⟩, ⟨c26119, c26120⟩⟩, ⟨⟨c26124, c26128⟩, ⟨c26130, c26132⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26133 h, c26134 h⟩, ⟨c26135 h, c26136 h⟩⟩, ⟨⟨c26137 h, c26140 h⟩, ⟨c26141, c26142⟩⟩⟩, ⟨⟨⟨c26145 h, c26147⟩, ⟨c26148 h, c26150⟩⟩, ⟨⟨c26151 h, c26155⟩, ⟨c26157, c26162⟩⟩⟩⟩, ⟨⟨⟨⟨c26164, c26168⟩, ⟨c26169, c26170⟩⟩, ⟨⟨c26172, c26174⟩, ⟨c26177, c26178⟩⟩⟩, ⟨⟨⟨c26180, c26182⟩, ⟨c26185 h, c26186 h⟩⟩, ⟨⟨c26187 h, c26188⟩, ⟨c26189, c26192 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26194, c26195 h⟩, ⟨c26197, c26198 h⟩⟩, ⟨⟨c26202, c26204⟩, ⟨c26209, c26211⟩⟩⟩, ⟨⟨⟨c26215, c26216⟩, ⟨c26217, c26219⟩⟩, ⟨⟨c26221, c26224⟩, ⟨c26225, c26227⟩⟩⟩⟩, ⟨⟨⟨⟨c26229, c26232 h⟩, ⟨c26233 h, c26234 h⟩⟩, ⟨⟨c26235, c26236⟩, ⟨c26237, c26239 h⟩⟩⟩, ⟨⟨⟨c26242 h, c26244⟩, ⟨c26251, c26258⟩⟩, ⟨⟨c26262, c26263⟩, ⟨c26264, c26266⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26268, c26271⟩, ⟨c26276, c26279 h⟩⟩, ⟨⟨c26280 h, c26281 h⟩, ⟨c26282, c26283⟩⟩⟩, ⟨⟨⟨c26285, c26286 h⟩, ⟨c26288, c26289 h⟩⟩, ⟨⟨c26291, c26292 h⟩, ⟨c26294, c26296⟩⟩⟩⟩, ⟨⟨⟨⟨c26298, c26301⟩, ⟨c26303, c26305⟩⟩, ⟨⟨c26309, c26310⟩, ⟨c26311, c26313⟩⟩⟩, ⟨⟨⟨c26315, c26319⟩, ⟨c26321, c26323⟩⟩, ⟨⟨c26326 h, c26327 h⟩, ⟨c26328 h, c26423 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26424 h, c26425 h⟩, ⟨c26426 h, c26427 h⟩⟩, ⟨⟨c26428 h, c26430⟩, ⟨c26434, c26438⟩⟩⟩, ⟨⟨⟨c26442, c26445⟩, ⟨c26475 h, c26523⟩⟩, ⟨⟨c26524, c26526⟩, ⟨c26528, c26529⟩⟩⟩⟩, ⟨⟨⟨⟨c26531 h, c26532 h⟩, ⟨c26533 h, c26534⟩⟩, ⟨⟨c26535, c26537⟩, ⟨c26539, c26542 h⟩⟩⟩, ⟨c26543 h, c26544 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104101
