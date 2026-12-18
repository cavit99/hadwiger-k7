import Section6Pilot.Attach104021
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch08
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104021
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104021 Attach104021 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 699 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,4,6,5⟩
  | 700 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 1
  | 701 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 4
  | 702 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,4⟩
  | 705 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,4,6,5⟩
  | 706 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 1
  | 707 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 4
  | 708 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,4⟩
  | 709 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,4⟩ 5
  | 710 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,4⟩ 6
  | 711 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,4⟩
  | 714 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,1,5⟩
  | 715 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,1,5⟩ 4
  | 716 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,1,5⟩ 6
  | 717 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,4⟩
  | 720 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,1,5⟩
  | 721 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,4,1,5⟩ 4
  | 722 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,4,1,5⟩ 6
  | 723 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,3⟩
  | 726 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,0,2⟩
  | 729 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,3⟩
  | 730 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 0
  | 731 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 2
  | 732 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,0,2⟩
  | 735 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,6,2⟩
  | 738 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,3⟩
  | 739 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,3⟩ 2
  | 740 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,3⟩ 6
  | 741 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,6,2⟩
  | 744 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,3⟩
  | 745 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,3⟩ 2
  | 746 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,3⟩ 6
  | 747 => endFull t A B {0,2,3} {1,4,5} 6 1
  | 748 => endC1 t B {0,2,3} {1,4,5} 6 1
  | 749 => endC2 t A B {0,2,3} {1,4,5} 6 1 0
  | 750 => endC2 t A B {0,2,3} {1,4,5} 6 1 2
  | 751 => endC2 t A B {0,2,3} {1,4,5} 6 1 3
  | 752 => False
  | 753 => endC3b t A B {0,2,3} {1,4,5} 6 1
  | 754 => ordFull t A {0,2,3} {1,4,5} 6 4
  | 755 => ordFull t A {0,2,3} {1,4,5} 6 5
  | 756 => endFull t B A {0,2,3} {1,4,5} 6 1
  | 757 => endC1 t A {0,2,3} {1,4,5} 6 1
  | 758 => endC2 t B A {0,2,3} {1,4,5} 6 1 0
  | 759 => endC2 t B A {0,2,3} {1,4,5} 6 1 2
  | 760 => endC2 t B A {0,2,3} {1,4,5} 6 1 3
  | 761 => False
  | 762 => endC3b t B A {0,2,3} {1,4,5} 6 1
  | 763 => ordFull t B {0,2,3} {1,4,5} 6 4
  | 764 => ordFull t B {0,2,3} {1,4,5} 6 5
  | 765 => endFull t A B {1,4,5} {0,2,3} 6 0
  | 766 => endC1 t B {1,4,5} {0,2,3} 6 0
  | 767 => endC2 t A B {1,4,5} {0,2,3} 6 0 1
  | 768 => endC2 t A B {1,4,5} {0,2,3} 6 0 4
  | 769 => endC2 t A B {1,4,5} {0,2,3} 6 0 5
  | 770 => False
  | 771 => endC3b t A B {1,4,5} {0,2,3} 6 0
  | 772 => ordFull t A {1,4,5} {0,2,3} 6 2
  | 773 => ordFull t A {1,4,5} {0,2,3} 6 3
  | 774 => endFull t B A {1,4,5} {0,2,3} 6 0
  | 775 => endC1 t A {1,4,5} {0,2,3} 6 0
  | 776 => endC2 t B A {1,4,5} {0,2,3} 6 0 1
  | 777 => endC2 t B A {1,4,5} {0,2,3} 6 0 4
  | 778 => endC2 t B A {1,4,5} {0,2,3} 6 0 5
  | 779 => False
  | 780 => endC3b t B A {1,4,5} {0,2,3} 6 0
  | 781 => ordFull t B {1,4,5} {0,2,3} 6 2
  | 782 => ordFull t B {1,4,5} {0,2,3} 6 3
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104021.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104021.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104021.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104021.val Selector.valuation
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
    v t A B 699 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,4,6,5⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 700 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 700 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 4 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,4⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,4,6,5⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 706 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 706 (by decide)]
  rfl

private theorem aux707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 707 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,4,6,5⟩ 4 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 707 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,4⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,4⟩ 5 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,4⟩ 6 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,4⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,1,5⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,1,5⟩ 4 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,1,5⟩ 6 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,4⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 720 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,1,5⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 720 (by decide)]
  rfl

private theorem aux721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 721 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,4,1,5⟩ 4 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 721 (by decide)]
  rfl

private theorem aux722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 722 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,4,1,5⟩ 6 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 722 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,3⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,0,2⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 729 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,3⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 729 (by decide)]
  rfl

private theorem aux730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 730 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 0 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 730 (by decide)]
  rfl

private theorem aux731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 731 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 2 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 731 (by decide)]
  rfl

private theorem aux732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 732 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,0,2⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 732 (by decide)]
  rfl

private theorem aux735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 735 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,6,2⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 735 (by decide)]
  rfl

private theorem aux738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 738 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,3⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 738 (by decide)]
  rfl

private theorem aux739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 739 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,3⟩ 2 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 739 (by decide)]
  rfl

private theorem aux740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 740 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,3⟩ 6 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 740 (by decide)]
  rfl

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,6,2⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,3⟩ := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,3⟩ 2 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,3⟩ 6 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ endFull t A B {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 748 ↔ endC1 t B {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 748 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ endC2 t A B {0,2,3} {1,4,5} 6 1 0 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ endC2 t A B {0,2,3} {1,4,5} 6 1 2 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ endC2 t A B {0,2,3} {1,4,5} 6 1 3 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ False := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ endC3b t A B {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ ordFull t A {0,2,3} {1,4,5} 6 4 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ ordFull t A {0,2,3} {1,4,5} 6 5 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ endFull t B A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ endC1 t A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 0 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 2 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 3 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ False := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ endC3b t B A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ ordFull t B {0,2,3} {1,4,5} 6 4 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ ordFull t B {0,2,3} {1,4,5} 6 5 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ endFull t A B {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

private theorem aux766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 766 ↔ endC1 t B {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 766 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ endC2 t A B {1,4,5} {0,2,3} 6 0 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 768 ↔ endC2 t A B {1,4,5} {0,2,3} 6 0 4 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 768 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ endC2 t A B {1,4,5} {0,2,3} 6 0 5 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ False := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ endC3b t A B {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ ordFull t A {1,4,5} {0,2,3} 6 2 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ ordFull t A {1,4,5} {0,2,3} 6 3 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ endFull t B A {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ endC1 t A {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ endC2 t B A {1,4,5} {0,2,3} 6 0 1 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ endC2 t B A {1,4,5} {0,2,3} 6 0 4 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ endC2 t B A {1,4,5} {0,2,3} 6 0 5 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ False := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ endC3b t B A {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ ordFull t B {1,4,5} {0,2,3} 6 2 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ ordFull t B {1,4,5} {0,2,3} 6 3 := by
  unfold v Attach104021.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem c25293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,5,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 1 → ¬ v t A B 699 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,4,6,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux699.mpr h3)

private theorem c25295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.paint ⟨1,4,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat false 54 [0, 1, 2, 2, 1, 3, 4] (TradeIndex.paint ⟨1,4,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨1,4,6,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat false 16 [0, 1, 0, 2, 1, 3, 4] (TradeIndex.paint ⟨1,4,6,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 2, 1, 3, 3] (TradeIndex.paint ⟨1,4,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 2, 0, 1, 3, 3] (TradeIndex.paint ⟨1,4,6,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux700.mp p).1)

private theorem c25306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 5 → False := by
  intro p deny
  exact deny ((litPat false 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux701.mp p).1)

private theorem c25308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 700 → ¬ v t A B 701 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux699.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux700.mpr hp)
  · exact n1 (aux701.mpr hq)

private theorem c25309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 6 → ¬ v t A B 702 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face ⟨6,5,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux702.mpr h3)

private theorem c25310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c25324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 103 → ¬ v t A B 110 → ¬ v t A B 104 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 103 → ¬ v t A B 110 → ¬ v t A B 102 → ¬ v t A B 705 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,4,6,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux705.mpr h3)

private theorem c25328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨1,4,6,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux706.mp p).1)

private theorem c25337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux707.mp p).1)

private theorem c25339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 706 → ¬ v t A B 707 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux705.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux706.mpr hp)
  · exact n1 (aux707.mpr hq)

private theorem c25340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 103 → ¬ v t A B 104 → ¬ v t A B 107 → ¬ v t A B 708 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face ⟨6,5,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux708.mpr h3)

private theorem c25342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 165 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 2, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 2, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 0, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 709 → ¬ v t A B 1 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 13 48) (fun q => TradeIndex.armTest ⟨6,5,1,4⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 6, 7] (by decide +kernel) (aux709.mp p).2

private theorem c25353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 710 → ¬ v t A B 4 → ¬ v t A B 6 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 13 80) (fun q => TradeIndex.armTest ⟨6,5,1,4⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [4, 6, 8] (by decide +kernel) (aux710.mp p).2

private theorem c25354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 709 → ¬ v t A B 710 → ¬ v t A B 6 → False := by
  intro p n0 n1 nb
  rcases (aux708.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux710.mpr hp)
  · exact n0 (aux709.mpr hq)

private theorem c25355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 4 → ¬ v t A B 8 → ¬ v t A B 5 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 4 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 711 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux711.mpr h3)

private theorem c25357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 5 → False := by
  intro p deny
  exact deny ((litPat false 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 2, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 4 → ¬ v t A B 5 → ¬ v t A B 6 → ¬ v t A B 714 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,1,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face ⟨6,4,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux714.mpr h3)

private theorem c25373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 2, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.paint ⟨6,4,1,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 2, 0, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.armFace ⟨6,4,1,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux715.mp p).1)

private theorem c25383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨6,4,1,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux716.mp p).1)

private theorem c25385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 715 → ¬ v t A B 716 → ¬ v t A B 107 → False := by
  intro p n0 n1 nb
  rcases (aux714.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux716.mpr hp)
  · exact n0 (aux715.mpr hq)

private theorem c25386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 105 → ¬ v t A B 109 → ¬ v t A B 106 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 105 → ¬ v t A B 109 → ¬ v t A B 102 → ¬ v t A B 717 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux717.mpr h3)

private theorem c25389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 2, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.paint ⟨1,5,6,4⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 105 → ¬ v t A B 106 → ¬ v t A B 107 → ¬ v t A B 720 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,1,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face ⟨6,4,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux720.mpr h3)

private theorem c25404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 2, 2, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 149 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 2, 0, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.armFace ⟨6,4,1,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux721.mp p).1)

private theorem c25414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 722 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨6,4,1,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux722.mp p).1)

private theorem c25416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 721 → ¬ v t A B 722 → ¬ v t A B 6 → False := by
  intro p n0 n1 nb
  rcases (aux720.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux722.mpr hp)
  · exact n0 (aux721.mpr hq)

private theorem c25417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 11 → ¬ v t A B 67 → ¬ v t A B 12 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,6⟩) h (by decide) (by decide)
    ((litPat false 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 66 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 11 → ¬ v t A B 67 → ¬ v t A B 1 → ¬ v t A B 723 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 66 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux723.mpr h3)

private theorem c25420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat false 25 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 11 → False := by
  intro p deny
  exact deny ((litPat false 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.paint ⟨0,2,6,3⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 11 → ¬ v t A B 12 → ¬ v t A B 51 → ¬ v t A B 726 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,0,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face ⟨6,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 50 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux726.mpr h3)

private theorem c25435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat false 94 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 112 → ¬ v t A B 168 → ¬ v t A B 113 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 66 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 112 → ¬ v t A B 168 → ¬ v t A B 102 → ¬ v t A B 729 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 66 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux729.mpr h3)

private theorem c25451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 1, 0, 2, 1, 3, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c25455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 730 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux730.mp p).1)

private theorem c25461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 731 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux731.mp p).1)

private theorem c25463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 730 → ¬ v t A B 731 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux729.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux730.mpr hp)
  · exact n1 (aux731.mpr hq)

private theorem c25464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 112 → ¬ v t A B 113 → ¬ v t A B 152 → ¬ v t A B 732 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,0,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face ⟨6,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 50 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux732.mpr h3)

private theorem c25466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 196 → False := by
  intro p deny
  exact deny ((litPat true 94 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.paint ⟨6,3,0,2⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 31 → ¬ v t A B 66 → ¬ v t A B 32 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,6⟩) h (by decide) (by decide)
    ((litPat false 30 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 65 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 31 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 31 → ¬ v t A B 66 → ¬ v t A B 1 → ¬ v t A B 735 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,6,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 65 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux735.mpr h3)

private theorem c25489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.paint ⟨0,3,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c25494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux735.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c25503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 31 → ¬ v t A B 32 → ¬ v t A B 51 → ¬ v t A B 738 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 31 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face ⟨6,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 50 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux738.mpr h3)

private theorem c25505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 2, 0, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux738.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c25513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.armFace ⟨6,2,0,3⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux739.mp p).1)

private theorem c25515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨6,2,0,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux740.mp p).1)

private theorem c25517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 739 → ¬ v t A B 740 → ¬ v t A B 152 → False := by
  intro p n0 n1 nb
  rcases (aux738.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 50 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux740.mpr hp)
  · exact n0 (aux739.mpr hq)

private theorem c25518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 132 → ¬ v t A B 167 → ¬ v t A B 133 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 30 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 65 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 31 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 132 → ¬ v t A B 167 → ¬ v t A B 102 → ¬ v t A B 741 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,6,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 65 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux741.mpr h3)

private theorem c25521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c25525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux741.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c25534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 132 → ¬ v t A B 133 → ¬ v t A B 152 → ¬ v t A B 744 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 31 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face ⟨6,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 50 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux744.mpr h3)

private theorem c25535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 167 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 195 → False := by
  intro p deny
  exact deny ((litPat true 93 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 30 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux744.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat true 66 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.armFace ⟨6,2,0,3⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux745.mp p).1)

private theorem c25546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨6,2,0,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux746.mp p).1)

private theorem c25548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 745 → ¬ v t A B 746 → ¬ v t A B 51 → False := by
  intro p n0 n1 nb
  rcases (aux744.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 50 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux746.mpr hp)
  · exact n0 (aux745.mpr hq)

private theorem c25557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 1 → ¬ v t A B 5 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 4 2 {0,2,3} {1,4,5} 6 1 4 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c25558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 102 → ¬ v t A B 106 → ¬ v t A B 104 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 4 2 {0,2,3} {1,4,5} 6 1 4 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c25559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 1 → ¬ v t A B 32 → ¬ v t A B 12 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 31 11 {1,4,5} {0,2,3} 6 0 2 3
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 1, 3] rfl (by decide +kernel))

private theorem c25560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 102 → ¬ v t A B 133 → ¬ v t A B 113 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 31 11 {1,4,5} {0,2,3} 6 0 2 3
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 1, 3] rfl (by decide +kernel))

private theorem c25565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux747.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 107 → False := by
  intro p deny
  have mem := aux748.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = {4,5,6} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 749 → ¬ v t A B 107 → ¬ v t A B 161 → False := by
  intro p
  have hw := (aux749.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 0 = Joint.decode 12 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 112 12 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 12 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [107, 161] (by decide +kernel) hw

private theorem c25572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 750 → ¬ v t A B 107 → ¬ v t A B 146 → False := by
  intro p
  have hw := (aux750.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 2 = Joint.decode 9 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 112 9 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [107, 146] (by decide +kernel) hw

private theorem c25574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := (aux751.mp p).2.1
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 12 → False := by
  intro p; exact (aux752.mp p).elim

private theorem c25588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux753.mp p).1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 748 → ¬ v t A B 749 → ¬ v t A B 750 → ¬ v t A B 751 → ¬ v t A B 752 → ¬ v t A B 753 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux747.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux748.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,3} : Finset V), d = 0 ∨ d = 2 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux749.mpr h2)
    · exact n2b (aux750.mpr h2)
    · exact n2c (aux751.mpr h2)
  · exact n3b (aux753.mpr h3)

private theorem c25594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux755.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 1 → ¬ v t A B 747 → ¬ v t A B 754 → ¬ v t A B 755 → ¬ v t A B 7 → False := by
  intro p na747 na754 na755 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth false 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na747 (aux747.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na754 (aux754.mpr hand)
    · exact na755 (aux755.mpr hand)

private theorem c25610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 1 → ¬ v t A B 747 → ¬ v t A B 754 → ¬ v t A B 755 → ¬ v t A B 5 → False := by
  intro p na747 na754 na755 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth false 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na747 (aux747.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na754 (aux754.mpr hand)
    · exact na755 (aux755.mpr hand)

private theorem c25612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := (aux756.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := aux757.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = {4,5,6} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 758 → ¬ v t A B 6 → ¬ v t A B 60 → False := by
  intro p
  have hw := (aux758.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 0 = Joint.decode 12 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 12 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 12 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [6, 60] (by decide +kernel) hw

private theorem c25619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 759 → ¬ v t A B 6 → ¬ v t A B 45 → False := by
  intro p
  have hw := (aux759.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 2 = Joint.decode 9 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 9 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [6, 45] (by decide +kernel) hw

private theorem c25621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := (aux760.mp p).2.1
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 113 → False := by
  intro p; exact (aux761.mp p).elim

private theorem c25635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux762.mp p).1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 757 → ¬ v t A B 758 → ¬ v t A B 759 → ¬ v t A B 760 → ¬ v t A B 761 → ¬ v t A B 762 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux756.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux757.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,3} : Finset V), d = 0 ∨ d = 2 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux758.mpr h2)
    · exact n2b (aux759.mpr h2)
    · exact n2c (aux760.mpr h2)
  · exact n3b (aux762.mpr h3)

private theorem c25640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux763.mp p).1
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := (aux764.mp p).1
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {0,2,3} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux764.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 102 → ¬ v t A B 756 → ¬ v t A B 763 → ¬ v t A B 764 → ¬ v t A B 108 → False := by
  intro p na756 na763 na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth true 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na756 (aux756.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na763 (aux763.mpr hand)
    · exact na764 (aux764.mpr hand)

private theorem c25657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 102 → ¬ v t A B 756 → ¬ v t A B 763 → ¬ v t A B 764 → ¬ v t A B 106 → False := by
  intro p na756 na763 na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth true 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na756 (aux756.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na763 (aux763.mpr hand)
    · exact na764 (aux764.mpr hand)

private theorem c25658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 102 → ¬ v t A B 756 → ¬ v t A B 763 → ¬ v t A B 764 → ¬ v t A B 104 → False := by
  intro p na756 na763 na764 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {0,2,3} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na756 (aux756.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na763 (aux763.mpr hand)
    · exact na764 (aux764.mpr hand)

private theorem c25659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 52 → False := by
  intro p deny
  have mem := (aux765.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 51 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 152 → False := by
  intro p deny
  have mem := aux766.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = {2,3,6} by decide] at mem
  exact deny ((litBoth true 50 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 767 → ¬ v t A B 152 → ¬ v t A B 160 → False := by
  intro p
  have hw := (aux767.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 1 = Joint.decode 48 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 76 48 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 48 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [152, 160] (by decide +kernel) hw

private theorem c25665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := (aux768.mp p).2.1
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 769 → ¬ v t A B 152 → ¬ v t A B 154 → False := by
  intro p
  have hw := (aux769.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 5 = Joint.decode 18 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 76 18 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 18 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [152, 154] (by decide +kernel) hw

private theorem c25673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 5 → False := by
  intro p; exact (aux770.mp p).elim

private theorem c25680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux771.mp p).1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 766 → ¬ v t A B 767 → ¬ v t A B 768 → ¬ v t A B 769 → ¬ v t A B 770 → ¬ v t A B 771 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux765.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux766.mpr h1)
  · have hcases : ∀ d ∈ ({1,4,5} : Finset V), d = 1 ∨ d = 4 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux767.mpr h2)
    · exact n2b (aux768.mpr h2)
    · exact n2c (aux769.mpr h2)
  · exact n3b (aux771.mpr h3)

private theorem c25690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux772.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux772.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := (aux773.mp p).1
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux773.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 1 → ¬ v t A B 765 → ¬ v t A B 772 → ¬ v t A B 773 → ¬ v t A B 52 → False := by
  intro p na765 na772 na773 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth false 51 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na765 (aux765.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na772 (aux772.mpr hand)
    · exact na773 (aux773.mpr hand)

private theorem c25705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 1 → ¬ v t A B 765 → ¬ v t A B 772 → ¬ v t A B 773 → ¬ v t A B 12 → False := by
  intro p na765 na772 na773 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na765 (aux765.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na772 (aux772.mpr hand)
    · exact na773 (aux773.mpr hand)

private theorem c25706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := (aux774.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := aux775.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = {2,3,6} by decide] at mem
  exact deny ((litBoth false 50 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := (aux776.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide,
      show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 60 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 776 → ¬ v t A B 51 → ¬ v t A B 59 → False := by
  intro p
  have hw := (aux776.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 1 = Joint.decode 48 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 76 48 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 48 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [51, 59] (by decide +kernel) hw

private theorem c25712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux777.mp p).2.1
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 777 → ¬ v t A B 51 → ¬ v t A B 56 → False := by
  intro p
  have hw := (aux777.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 4 = Joint.decode 34 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 76 34 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 34 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [51, 56] (by decide +kernel) hw

private theorem c25715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := (aux778.mp p).2.1
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 778 → ¬ v t A B 51 → ¬ v t A B 53 → False := by
  intro p
  have hw := (aux778.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 5 = Joint.decode 18 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 76 18 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 18 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [51, 53] (by decide +kernel) hw

private theorem c25720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 106 → False := by
  intro p; exact (aux779.mp p).elim

private theorem c25722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 104 → False := by
  intro p; exact (aux779.mp p).elim

private theorem c25727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux780.mp p).1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux780.mp p).1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 775 → ¬ v t A B 776 → ¬ v t A B 777 → ¬ v t A B 778 → ¬ v t A B 779 → ¬ v t A B 780 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux774.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux775.mpr h1)
  · have hcases : ∀ d ∈ ({1,4,5} : Finset V), d = 1 ∨ d = 4 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux776.mpr h2)
    · exact n2b (aux777.mpr h2)
    · exact n2c (aux778.mpr h2)
  · exact n3b (aux780.mpr h3)

private theorem c25737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux781.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux781.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := (aux782.mp p).1
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux782.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux782.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 102 → ¬ v t A B 774 → ¬ v t A B 781 → ¬ v t A B 782 → ¬ v t A B 153 → False := by
  intro p na774 na781 na782 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth true 51 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na774 (aux774.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na781 (aux781.mpr hand)
    · exact na782 (aux782.mpr hand)

private theorem c25752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 102 → ¬ v t A B 774 → ¬ v t A B 781 → ¬ v t A B 782 → ¬ v t A B 113 → False := by
  intro p na774 na781 na782 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na774 (aux774.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na781 (aux781.mpr hand)
    · exact na782 (aux782.mpr hand)

private theorem c25847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 6 → ¬ v t A B 60 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth false 59 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true) j hj)

private theorem c25848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 6 → ¬ v t A B 45 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth false 44 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true) j hj)

private theorem c25849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 6 → ¬ v t A B 25 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth false 24 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true) j hj)

private theorem c25850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 107 → ¬ v t A B 161 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth true 59 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true) j hj)

private theorem c25851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 107 → ¬ v t A B 146 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth true 44 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true) j hj)

private theorem c25852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 107 → ¬ v t A B 126 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth true 24 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 104021 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 104021 1 j = true) j hj)

private theorem c25947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 51 → ¬ v t A B 59 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth false 58 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true) j hj)

private theorem c25948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 51 → ¬ v t A B 56 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth false 55 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true) j hj)

private theorem c25949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 51 → ¬ v t A B 53 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 50 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth false 52 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true) j hj)

private theorem c25950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 152 → ¬ v t A B 160 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth true 58 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true) j hj)

private theorem c25951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 152 → ¬ v t A B 157 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth true 55 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true) j hj)

private theorem c25952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104021) : v t A B 152 → ¬ v t A B 154 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 50 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth true 52 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 104021 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104021 0 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104021 i j = true) : False := by
  have agree : Realizes G t 104021 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104021 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104021.unsat (v t A B) (show R104021.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 11 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 16 (by decide), no 19 (by decide)⟩, ⟨no 23 (by decide), no 24 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 25 (by decide), no 28 (by decide)⟩, ⟨no 30 (by decide), no 31 (by decide)⟩⟩, ⟨⟨no 32 (by decide), no 33 (by decide)⟩, ⟨no 34 (by decide), no 40 (by decide)⟩⟩⟩, ⟨⟨⟨no 41 (by decide), no 43 (by decide)⟩, ⟨no 44 (by decide), no 45 (by decide)⟩⟩, ⟨⟨no 47 (by decide), no 51 (by decide)⟩, ⟨no 52 (by decide), no 53 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 54 (by decide), no 55 (by decide)⟩, ⟨no 56 (by decide), no 57 (by decide)⟩⟩, ⟨⟨no 58 (by decide), no 59 (by decide)⟩, ⟨no 60 (by decide), no 62 (by decide)⟩⟩⟩, ⟨⟨⟨no 63 (by decide), no 65 (by decide)⟩, ⟨no 66 (by decide), no 78 (by decide)⟩⟩, ⟨⟨no 79 (by decide), no 80 (by decide)⟩, ⟨no 85 (by decide), no 93 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 94 (by decide), row471 h.agree (rest t A B)⟩, ⟨row472 h.agree (rest t A B), row473 h.agree (rest t A B)⟩⟩, ⟨⟨row474 h.agree (rest t A B), row475 h.agree (rest t A B)⟩, ⟨row476 h.agree (rest t A B), row478 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row483 h.agree (rest t A B), row485 h.agree (rest t A B)⟩, ⟨row486 h.agree (rest t A B), row513 h.agree (rest t A B)⟩⟩, ⟨⟨row561 h.agree (rest t A B), row562 h.agree (rest t A B)⟩, ⟨row563 h.agree (rest t A B), row564 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row567 h.agree (rest t A B), row568 h.agree (rest t A B)⟩, ⟨row569 h.agree (rest t A B), row570 h.agree (rest t A B)⟩⟩, ⟨⟨row571 h.agree (rest t A B), row572 h.agree (rest t A B)⟩, ⟨row575 h.agree (rest t A B), row576 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row579 h.agree (rest t A B), row580 h.agree (rest t A B)⟩, ⟨row582 h.agree (rest t A B), row585 h.agree (rest t A B)⟩⟩, ⟨⟨row591 h.agree (rest t A B), row593 h.agree (rest t A B)⟩, ⟨row598 h.agree (rest t A B), row611 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row725 h.agree (rest t A B), row726 h.agree (rest t A B)⟩, ⟨row727 h.agree (rest t A B), row728 h.agree (rest t A B)⟩⟩, ⟨⟨row733 h.agree (rest t A B), row734 h.agree (rest t A B)⟩, ⟨row752 h.agree (rest t A B), row783 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row784 h.agree (rest t A B), row827 h.agree (rest t A B)⟩, ⟨row828 h.agree (rest t A B), row829 h.agree (rest t A B)⟩⟩, ⟨⟨row830 h.agree (rest t A B), row835 h.agree (rest t A B)⟩, ⟨row836 h.agree (rest t A B), row857 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row858 h.agree (rest t A B), row937 h.agree (rest t A B)⟩, ⟨row938 h.agree (rest t A B), row939 h.agree (rest t A B)⟩⟩, ⟨⟨row940 h.agree (rest t A B), row945 h.agree (rest t A B)⟩, ⟨row946 h.agree (rest t A B), row963 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row964 h.agree (rest t A B), row996 h.agree (rest t A B)⟩, ⟨row1039 h.agree (rest t A B), row1040 h.agree (rest t A B)⟩⟩, ⟨⟨row1041 h.agree (rest t A B), row1042 h.agree (rest t A B)⟩, ⟨row1047 h.agree (rest t A B), row1048 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1063 h.agree (rest t A B), row1064 h.agree (rest t A B)⟩, ⟨row1070 h.agree (rest t A B), row1103 h.agree (rest t A B)⟩⟩, ⟨⟨row1104 h.agree (rest t A B), row1149 h.agree (rest t A B)⟩, ⟨row1150 h.agree (rest t A B), row1151 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1152 h.agree (rest t A B), row1153 h.agree (rest t A B)⟩, ⟨row1154 h.agree (rest t A B), row1155 h.agree (rest t A B)⟩⟩, ⟨⟨row1156 h.agree (rest t A B), row1159 h.agree (rest t A B)⟩, ⟨row1160 h.agree (rest t A B), row1163 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1165 h.agree (rest t A B), row1166 h.agree (rest t A B)⟩, ⟨row1247 h.agree (rest t A B), row1248 h.agree (rest t A B)⟩⟩, ⟨⟨row1249 h.agree (rest t A B), row1250 h.agree (rest t A B)⟩, ⟨row1260 h.agree (rest t A B), row1261 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1265 h.agree (rest t A B), row1266 h.agree (rest t A B)⟩, ⟨row1267 h.agree (rest t A B), row1268 h.agree (rest t A B)⟩⟩, ⟨⟨row1317 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1318 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1319 h.agree (rest t A B), row1342 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1413 h.agree (rest t A B), row1432 h.agree (rest t A B)⟩, ⟨row1515 h.agree (rest t A B), row1518 h.agree (rest t A B)⟩⟩, ⟨⟨row1616 h.agree (rest t A B), row1617 h.agree (rest t A B)⟩, ⟨row1713 h.agree (rest t A B), row1714 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1722 h.agree (rest t A B), row1821 h.agree (rest t A B)⟩, ⟨row1832 h.agree (rest t A B), row1844 h.agree (rest t A B)⟩⟩, ⟨⟨row1985 h.agree (rest t A B), row1986 h.agree (rest t A B)⟩, ⟨row2034 h.agree (rest t A B), row2101 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2102 h.agree (rest t A B), row2118 h.agree (rest t A B)⟩, ⟨row2199 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2200 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2201 h.agree (rest t A B), row2202 h.agree (rest t A B)⟩, ⟨row2205 h.agree (rest t A B), row2206 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2283 h.agree (rest t A B), row2284 h.agree (rest t A B)⟩, ⟨row2287 h.agree (rest t A B), row2289 h.agree (rest t A B)⟩⟩, ⟨⟨row2290 h.agree (rest t A B), row2313 h.agree (rest t A B)⟩, ⟨row2327 h.agree (rest t A B), row2387 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2389 h.agree (rest t A B), row2391 h.agree (rest t A B)⟩, ⟨row2393 h.agree (rest t A B), row2395 h.agree (rest t A B)⟩⟩, ⟨⟨row2396 h.agree (rest t A B), row2405 h.agree (rest t A B)⟩, ⟨row2409 h.agree (rest t A B), row2410 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2501 h.agree (rest t A B), row2502 h.agree (rest t A B)⟩, ⟨row2503 h.agree (rest t A B), row2509 h.agree (rest t A B)⟩⟩, ⟨⟨row2510 h.agree (rest t A B), row2511 h.agree (rest t A B)⟩, ⟨row2599 h.agree (rest t A B), row2601 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2603 h.agree (rest t A B), row2607 h.agree (rest t A B)⟩, ⟨row2608 h.agree (rest t A B), row2617 h.agree (rest t A B)⟩⟩, ⟨⟨row2623 h.agree (rest t A B), row2624 h.agree (rest t A B)⟩, ⟨row2713 h.agree (rest t A B), row2714 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2715 h.agree (rest t A B), row2719 h.agree (rest t A B)⟩, ⟨row2723 h.agree (rest t A B), row2729 h.agree (rest t A B)⟩⟩, ⟨⟨row2731 h.agree (rest t A B), row2737 h.agree (rest t A B)⟩, ⟨row2738 h.agree (rest t A B), row2749 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2772 h.agree (rest t A B), row2887 h.agree (rest t A B)⟩, ⟨row2888 h.agree (rest t A B), row2889 h.agree (rest t A B)⟩⟩, ⟨⟨row2890 h.agree (rest t A B), row2931 h.agree (rest t A B)⟩, ⟨row2995 h.agree (rest t A B), row2996 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2997 h.agree (rest t A B), row2998 h.agree (rest t A B)⟩, ⟨row3003 h.agree (rest t A B), row3004 h.agree (rest t A B)⟩⟩, ⟨⟨row3097 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3098 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4693 h.agree (rest t A B), row4694 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4696 h.agree (rest t A B), row4697 h.agree (rest t A B)⟩, ⟨row4698 h.agree (rest t A B), row4775 h.agree (rest t A B)⟩⟩, ⟨⟨row4776 h.agree (rest t A B), row4779 h.agree (rest t A B)⟩, ⟨row4780 h.agree (rest t A B), row4781 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4788 h.agree (rest t A B), row4879 h.agree (rest t A B)⟩, ⟨row4881 h.agree (rest t A B), row4882 h.agree (rest t A B)⟩⟩, ⟨⟨row4883 h.agree (rest t A B), row4886 h.agree (rest t A B)⟩, ⟨row4887 h.agree (rest t A B), row4888 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4897 h.agree (rest t A B), row4903 h.agree (rest t A B)⟩, ⟨row4904 h.agree (rest t A B), row4993 h.agree (rest t A B)⟩⟩, ⟨⟨row4994 h.agree (rest t A B), row4995 h.agree (rest t A B)⟩, ⟨row5002 h.agree (rest t A B), row5003 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5091 h.agree (rest t A B), row5093 h.agree (rest t A B)⟩, ⟨row5094 h.agree (rest t A B), row5095 h.agree (rest t A B)⟩⟩, ⟨⟨row5097 h.agree (rest t A B), row5100 h.agree (rest t A B)⟩, ⟨row5109 h.agree (rest t A B), row5116 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5205 h.agree (rest t A B), row5206 h.agree (rest t A B)⟩, ⟨row5207 h.agree (rest t A B), row5213 h.agree (rest t A B)⟩⟩, ⟨⟨row5215 h.agree (rest t A B), row5221 h.agree (rest t A B)⟩, ⟨row5224 h.agree (rest t A B), row5225 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5241 h.agree (rest t A B), row5243 h.agree (rest t A B)⟩, ⟨row5266 h.agree (rest t A B), row5379 h.agree (rest t A B)⟩⟩, ⟨⟨row5380 h.agree (rest t A B), row5381 h.agree (rest t A B)⟩, ⟨row5382 h.agree (rest t A B), row5402 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5417 h.agree (rest t A B), row5487 h.agree (rest t A B)⟩, ⟨row5488 h.agree (rest t A B), row5489 h.agree (rest t A B)⟩⟩, ⟨⟨row5495 h.agree (rest t A B), row5496 h.agree (rest t A B)⟩, ⟨row5507 h.agree (rest t A B), row5508 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5589 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5590 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5592 h.agree (rest t A B), row5593 h.agree (rest t A B)⟩⟩, ⟨⟨row5595 h.agree (rest t A B), row5596 h.agree (rest t A B)⟩, ⟨row5613 h.agree (rest t A B), row5614 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5621 h.agree (rest t A B), row5622 h.agree (rest t A B)⟩, ⟨row5685 h.agree (rest t A B), row5686 h.agree (rest t A B)⟩⟩, ⟨⟨row5701 h.agree (rest t A B), row5704 h.agree (rest t A B)⟩, ⟨row5783 h.agree (rest t A B), row5785 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5786 h.agree (rest t A B), row5789 h.agree (rest t A B)⟩, ⟨row5790 h.agree (rest t A B), row5887 h.agree (rest t A B)⟩⟩, ⟨⟨row5888 h.agree (rest t A B), row5889 h.agree (rest t A B)⟩, ⟨row5905 h.agree (rest t A B), row5981 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5983 h.agree (rest t A B), row5984 h.agree (rest t A B)⟩, ⟨row5986 h.agree (rest t A B), row5999 h.agree (rest t A B)⟩⟩, ⟨⟨row6000 h.agree (rest t A B), row6087 h.agree (rest t A B)⟩, ⟨row6091 h.agree (rest t A B), row6092 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6095 h.agree (rest t A B), row6100 h.agree (rest t A B)⟩, ⟨row6103 h.agree (rest t A B), row6104 h.agree (rest t A B)⟩⟩, ⟨⟨row6257 h.agree (rest t A B), row6258 h.agree (rest t A B)⟩, ⟨row6259 h.agree (rest t A B), row6260 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6367 h.agree (rest t A B), row6373 h.agree (rest t A B)⟩, ⟨row6374 h.agree (rest t A B), row6390 h.agree (rest t A B)⟩⟩, ⟨⟨row6395 h.agree (rest t A B), row6396 h.agree (rest t A B)⟩, ⟨row6471 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6472 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row8068 h.agree (rest t A B), row8070 h.agree (rest t A B)⟩, ⟨row8071 h.agree (rest t A B), row8072 h.agree (rest t A B)⟩⟩, ⟨⟨row8073 h.agree (rest t A B), row8074 h.agree (rest t A B)⟩, ⟨row8077 h.agree (rest t A B), row8157 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8158 h.agree (rest t A B), row8159 h.agree (rest t A B)⟩, ⟨row8160 h.agree (rest t A B), row8172 h.agree (rest t A B)⟩⟩, ⟨⟨row8174 h.agree (rest t A B), row8228 h.agree (rest t A B)⟩, ⟨row8229 h.agree (rest t A B), row8232 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8235 h.agree (rest t A B), row8236 h.agree (rest t A B)⟩, ⟨row8251 h.agree (rest t A B), row8252 h.agree (rest t A B)⟩⟩, ⟨⟨row8283 h.agree (rest t A B), row8284 h.agree (rest t A B)⟩, ⟨row8286 h.agree (rest t A B), row8330 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8337 h.agree (rest t A B), row8338 h.agree (rest t A B)⟩, ⟨row8353 h.agree (rest t A B), row8356 h.agree (rest t A B)⟩⟩, ⟨⟨row8440 h.agree (rest t A B), row8447 h.agree (rest t A B)⟩, ⟨row8448 h.agree (rest t A B), row8463 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8464 h.agree (rest t A B), row8542 h.agree (rest t A B)⟩, ⟨row8546 h.agree (rest t A B), row8549 h.agree (rest t A B)⟩⟩, ⟨⟨row8550 h.agree (rest t A B), row8566 h.agree (rest t A B)⟩, ⟨row8567 h.agree (rest t A B), row8568 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8651 h.agree (rest t A B), row8652 h.agree (rest t A B)⟩, ⟨row8656 h.agree (rest t A B), row8658 h.agree (rest t A B)⟩⟩, ⟨⟨row8663 h.agree (rest t A B), row8673 h.agree (rest t A B)⟩, ⟨row8674 h.agree (rest t A B), row8750 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8752 h.agree (rest t A B), row8753 h.agree (rest t A B)⟩, ⟨row8760 h.agree (rest t A B), row8764 h.agree (rest t A B)⟩⟩, ⟨⟨row8765 h.agree (rest t A B), row8767 h.agree (rest t A B)⟩, ⟨row8768 h.agree (rest t A B), row8770 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row8779 h.agree (rest t A B), row8913 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8914 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10510 h.agree (rest t A B)⟩⟩, ⟨⟨row10574 h.agree (rest t A B), row10650 h.agree (rest t A B)⟩, ⟨row10760 h.agree (rest t A B), row10856 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10948 h.agree (rest t A B), row11060 h.agree (rest t A B)⟩, ⟨row11214 h.agree (rest t A B), row11290 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12765 h.agree (rest t A B), row12766 h.agree (rest t A B)⟩, ⟨row12767 h.agree (rest t A B), row12771 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12773 h.agree (rest t A B), row12775 h.agree (rest t A B)⟩, ⟨row12776 h.agree (rest t A B), row12777 h.agree (rest t A B)⟩⟩, ⟨⟨row12873 h.agree (rest t A B), row12874 h.agree (rest t A B)⟩, ⟨row12877 h.agree (rest t A B), row12885 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12886 h.agree (rest t A B), row12887 h.agree (rest t A B)⟩, ⟨row12961 h.agree (rest t A B), row12962 h.agree (rest t A B)⟩⟩, ⟨⟨row12973 h.agree (rest t A B), row12974 h.agree (rest t A B)⟩, ⟨row12975 h.agree (rest t A B), row13049 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13050 h.agree (rest t A B), row13051 h.agree (rest t A B)⟩, ⟨row13052 h.agree (rest t A B), row13065 h.agree (rest t A B)⟩⟩, ⟨⟨row13067 h.agree (rest t A B), row13141 h.agree (rest t A B)⟩, ⟨row13142 h.agree (rest t A B), row13143 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13147 h.agree (rest t A B), row13149 h.agree (rest t A B)⟩, ⟨row13150 h.agree (rest t A B), row13159 h.agree (rest t A B)⟩⟩, ⟨⟨row13161 h.agree (rest t A B), row13165 h.agree (rest t A B)⟩, ⟨row13275 h.agree (rest t A B), row13276 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13279 h.agree (rest t A B), row13280 h.agree (rest t A B)⟩, ⟨row13293 h.agree (rest t A B), row13383 h.agree (rest t A B)⟩⟩, ⟨⟨row13387 h.agree (rest t A B), row13388 h.agree (rest t A B)⟩, ⟨row13391 h.agree (rest t A B), row13401 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13402 h.agree (rest t A B), row13407 h.agree (rest t A B)⟩, ⟨row13491 h.agree (rest t A B), row13493 h.agree (rest t A B)⟩⟩, ⟨⟨row13495 h.agree (rest t A B), row13496 h.agree (rest t A B)⟩, ⟨row13497 h.agree (rest t A B), row13498 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13499 h.agree (rest t A B), row13500 h.agree (rest t A B)⟩, ⟨row13569 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13570 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13573 h.agree (rest t A B), row13574 h.agree (rest t A B)⟩, ⟨row13583 h.agree (rest t A B), row13585 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13639 h.agree (rest t A B), row13643 h.agree (rest t A B)⟩, ⟨row13653 h.agree (rest t A B), row13654 h.agree (rest t A B)⟩⟩, ⟨⟨row13733 h.agree (rest t A B), row13734 h.agree (rest t A B)⟩, ⟨row13737 h.agree (rest t A B), row13747 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13827 h.agree (rest t A B), row13828 h.agree (rest t A B)⟩, ⟨row13829 h.agree (rest t A B), row13833 h.agree (rest t A B)⟩⟩, ⟨⟨row13949 h.agree (rest t A B), row13950 h.agree (rest t A B)⟩, ⟨row13951 h.agree (rest t A B), row13953 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14023 h.agree (rest t A B), row14024 h.agree (rest t A B)⟩, ⟨row14027 h.agree (rest t A B), row14041 h.agree (rest t A B)⟩⟩, ⟨⟨row14133 h.agree (rest t A B), row14134 h.agree (rest t A B)⟩, ⟨row14137 h.agree (rest t A B), row14138 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14243 h.agree (rest t A B), row14244 h.agree (rest t A B)⟩, ⟨row14245 h.agree (rest t A B), row14249 h.agree (rest t A B)⟩⟩, ⟨⟨row14351 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14352 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14355 h.agree (rest t A B), row14356 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14367 h.agree (rest t A B), row14368 h.agree (rest t A B)⟩, ⟨row14439 h.agree (rest t A B), row14440 h.agree (rest t A B)⟩⟩, ⟨⟨row14441 h.agree (rest t A B), row14442 h.agree (rest t A B)⟩, ⟨row14529 h.agree (rest t A B), row14535 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14538 h.agree (rest t A B), row14539 h.agree (rest t A B)⟩, ⟨row14540 h.agree (rest t A B), row14543 h.agree (rest t A B)⟩⟩, ⟨⟨row14550 h.agree (rest t A B), row14641 h.agree (rest t A B)⟩, ⟨row14653 h.agree (rest t A B), row14654 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14656 h.agree (rest t A B), row14739 h.agree (rest t A B)⟩, ⟨row14755 h.agree (rest t A B), row14756 h.agree (rest t A B)⟩⟩, ⟨⟨row14765 h.agree (rest t A B), row14766 h.agree (rest t A B)⟩, ⟨row14837 h.agree (rest t A B), row14839 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row14840 h.agree (rest t A B), row14843 h.agree (rest t A B)⟩, ⟨row14844 h.agree (rest t A B), row14845 h.agree (rest t A B)⟩⟩, ⟨⟨row14925 h.agree (rest t A B), row14926 h.agree (rest t A B)⟩, ⟨row14927 h.agree (rest t A B), row14940 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14954 h.agree (rest t A B), row15052 h.agree (rest t A B)⟩, ⟨row15053 h.agree (rest t A B), row15054 h.agree (rest t A B)⟩⟩, ⟨⟨row15067 h.agree (rest t A B), row15068 h.agree (rest t A B)⟩, ⟨row15110 h.agree (rest t A B), row15163 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row15164 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15169 h.agree (rest t A B)⟩, ⟨row15251 h.agree (rest t A B), row15365 h.agree (rest t A B)⟩⟩, ⟨⟨row15465 h.agree (rest t A B), row15567 h.agree (rest t A B)⟩, ⟨row15665 h.agree (rest t A B), row15775 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15879 h.agree (rest t A B), row15975 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15977 h.agree (rest t A B), row15978 h.agree (rest t A B)⟩⟩, ⟨⟨row15981 h.agree (rest t A B), row15982 h.agree (rest t A B)⟩, ⟨row16049 h.agree (rest t A B), row16050 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16051 h.agree (rest t A B), row16052 h.agree (rest t A B)⟩, ⟨row16143 h.agree (rest t A B), row16144 h.agree (rest t A B)⟩⟩, ⟨⟨row16153 h.agree (rest t A B), row16157 h.agree (rest t A B)⟩, ⟨row16160 h.agree (rest t A B), row16263 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16264 h.agree (rest t A B), row16265 h.agree (rest t A B)⟩, ⟨row16266 h.agree (rest t A B), row16361 h.agree (rest t A B)⟩⟩, ⟨⟨row16362 h.agree (rest t A B), row16363 h.agree (rest t A B)⟩, ⟨row16367 h.agree (rest t A B), row16451 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16452 h.agree (rest t A B), row16454 h.agree (rest t A B)⟩, ⟨row16456 h.agree (rest t A B), row16457 h.agree (rest t A B)⟩⟩, ⟨⟨row16458 h.agree (rest t A B), row16473 h.agree (rest t A B)⟩, ⟨row16553 h.agree (rest t A B), row16554 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16555 h.agree (rest t A B), row16570 h.agree (rest t A B)⟩, ⟨row16573 h.agree (rest t A B), row16690 h.agree (rest t A B)⟩⟩, ⟨⟨row16691 h.agree (rest t A B), row16692 h.agree (rest t A B)⟩, ⟨row16695 h.agree (rest t A B), row16696 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16785 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16786 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16789 h.agree (rest t A B), row16790 h.agree (rest t A B)⟩⟩, ⟨⟨row16792 h.agree (rest t A B), row16801 h.agree (rest t A B)⟩, ⟨row16860 h.agree (rest t A B), row16861 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16864 h.agree (rest t A B), row16866 h.agree (rest t A B)⟩, ⟨row16868 h.agree (rest t A B), row16871 h.agree (rest t A B)⟩⟩, ⟨⟨row16876 h.agree (rest t A B), row16879 h.agree (rest t A B)⟩, ⟨row16979 h.agree (rest t A B), row16983 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16984 h.agree (rest t A B), row16986 h.agree (rest t A B)⟩, ⟨row16993 h.agree (rest t A B), row17073 h.agree (rest t A B)⟩⟩, ⟨⟨row17074 h.agree (rest t A B), row17075 h.agree (rest t A B)⟩, ⟨row17076 h.agree (rest t A B), row17120 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17171 h.agree (rest t A B), row17172 h.agree (rest t A B)⟩, ⟨row17174 h.agree (rest t A B), row17261 h.agree (rest t A B)⟩⟩, ⟨⟨row17262 h.agree (rest t A B), row17263 h.agree (rest t A B)⟩, ⟨row17267 h.agree (rest t A B), row17268 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17269 h.agree (rest t A B), row17271 h.agree (rest t A B)⟩, ⟨row17272 h.agree (rest t A B), row17275 h.agree (rest t A B)⟩⟩, ⟨⟨row17277 h.agree (rest t A B), row17279 h.agree (rest t A B)⟩, ⟨row17281 h.agree (rest t A B), row17395 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17396 h.agree (rest t A B), row17398 h.agree (rest t A B)⟩, ⟨row17400 h.agree (rest t A B), row17402 h.agree (rest t A B)⟩⟩, ⟨⟨row17403 h.agree (rest t A B), row17406 h.agree (rest t A B)⟩, ⟨row17409 h.agree (rest t A B), row17499 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17500 h.agree (rest t A B), row17501 h.agree (rest t A B)⟩, ⟨row17505 h.agree (rest t A B), row17506 h.agree (rest t A B)⟩⟩, ⟨⟨row17521 h.agree (rest t A B), row17536 h.agree (rest t A B)⟩, ⟨row17595 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17596 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row18313 h.agree (rest t A B), row18314 h.agree (rest t A B)⟩, ⟨row18317 h.agree (rest t A B), row18318 h.agree (rest t A B)⟩⟩, ⟨⟨row18329 h.agree (rest t A B), row18385 h.agree (rest t A B)⟩, ⟨row18387 h.agree (rest t A B), row18388 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row18391 h.agree (rest t A B), row18400 h.agree (rest t A B)⟩, ⟨row18479 h.agree (rest t A B), row18486 h.agree (rest t A B)⟩⟩, ⟨⟨row18490 h.agree (rest t A B), row18491 h.agree (rest t A B)⟩, ⟨row18493 h.agree (rest t A B), row18599 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18600 h.agree (rest t A B), row18601 h.agree (rest t A B)⟩, ⟨row18613 h.agree (rest t A B), row18697 h.agree (rest t A B)⟩⟩, ⟨⟨row18698 h.agree (rest t A B), row18717 h.agree (rest t A B)⟩, ⟨row18718 h.agree (rest t A B), row18789 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18790 h.agree (rest t A B), row18794 h.agree (rest t A B)⟩, ⟨row18795 h.agree (rest t A B), row18799 h.agree (rest t A B)⟩⟩, ⟨⟨row18889 h.agree (rest t A B), row18890 h.agree (rest t A B)⟩, ⟨row18891 h.agree (rest t A B), row18900 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18903 h.agree (rest t A B), row18933 h.agree (rest t A B)⟩, ⟨row19027 h.agree (rest t A B), row19028 h.agree (rest t A B)⟩⟩, ⟨⟨row19031 h.agree (rest t A B), row19032 h.agree (rest t A B)⟩, ⟨row19051 h.agree (rest t A B), row19061 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19121 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19122 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19128 h.agree (rest t A B), row19196 h.agree (rest t A B)⟩⟩, ⟨⟨row19198 h.agree (rest t A B), row19206 h.agree (rest t A B)⟩, ⟨row19226 h.agree (rest t A B), row19316 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19320 h.agree (rest t A B), row19410 h.agree (rest t A B)⟩, ⟨row19412 h.agree (rest t A B), row19510 h.agree (rest t A B)⟩⟩, ⟨⟨row19604 h.agree (rest t A B), row19608 h.agree (rest t A B)⟩, ⟨row19610 h.agree (rest t A B), row19620 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19732 h.agree (rest t A B), row19738 h.agree (rest t A B)⟩, ⟨row19838 h.agree (rest t A B), row19842 h.agree (rest t A B)⟩⟩, ⟨⟨row19932 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19936 h.agree (rest t A B)⟩, ⟨row19947 h.agree (rest t A B), row19948 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20019 h.agree (rest t A B), row20020 h.agree (rest t A B)⟩, ⟨row20022 h.agree (rest t A B), row20109 h.agree (rest t A B)⟩⟩, ⟨⟨row20110 h.agree (rest t A B), row20112 h.agree (rest t A B)⟩, ⟨row20116 h.agree (rest t A B), row20122 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row20222 h.agree (rest t A B), row20233 h.agree (rest t A B)⟩, ⟨row20234 h.agree (rest t A B), row20235 h.agree (rest t A B)⟩⟩, ⟨⟨row20320 h.agree (rest t A B), row20335 h.agree (rest t A B)⟩, ⟨row20336 h.agree (rest t A B), row20346 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20418 h.agree (rest t A B), row20420 h.agree (rest t A B)⟩, ⟨row20423 h.agree (rest t A B), row20424 h.agree (rest t A B)⟩⟩, ⟨⟨row20426 h.agree (rest t A B), row20505 h.agree (rest t A B)⟩, ⟨row20506 h.agree (rest t A B), row20508 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20510 h.agree (rest t A B), row20512 h.agree (rest t A B)⟩, ⟨row20518 h.agree (rest t A B), row20526 h.agree (rest t A B)⟩⟩, ⟨⟨row20632 h.agree (rest t A B), row20633 h.agree (rest t A B)⟩, ⟨row20634 h.agree (rest t A B), row20647 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20648 h.agree (rest t A B), row20743 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20744 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20759 h.agree (rest t A B)⟩⟩, ⟨⟨row20760 h.agree (rest t A B), row20831 h.agree (rest t A B)⟩, ⟨row20832 h.agree (rest t A B), row20836 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20944 h.agree (rest t A B), row20946 h.agree (rest t A B)⟩, ⟨row20961 h.agree (rest t A B), row21033 h.agree (rest t A B)⟩⟩, ⟨⟨row21034 h.agree (rest t A B), row21048 h.agree (rest t A B)⟩, ⟨row21132 h.agree (rest t A B), row21149 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21150 h.agree (rest t A B), row21229 h.agree (rest t A B)⟩, ⟨row21230 h.agree (rest t A B), row21246 h.agree (rest t A B)⟩⟩, ⟨⟨row21351 h.agree (rest t A B), row21352 h.agree (rest t A B)⟩, ⟨row21358 h.agree (rest t A B), row21439 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21446 h.agree (rest t A B), row21502 h.agree (rest t A B)⟩, ⟨row21555 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21556 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row22273 h.agree (rest t A B), row22355 h.agree (rest t A B)⟩, ⟨row22449 h.agree (rest t A B), row22543 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22657 h.agree (rest t A B), row22743 h.agree (rest t A B)⟩, ⟨row22853 h.agree (rest t A B), row22959 h.agree (rest t A B)⟩⟩, ⟨⟨row23053 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23055 h.agree (rest t A B)⟩, ⟨row23057 h.agree (rest t A B), row23061 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row23063 h.agree (rest t A B), row23069 h.agree (rest t A B)⟩, ⟨row23073 h.agree (rest t A B), row23075 h.agree (rest t A B)⟩⟩, ⟨⟨row23163 h.agree (rest t A B), row23167 h.agree (rest t A B)⟩, ⟨row23175 h.agree (rest t A B), row23177 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23251 h.agree (rest t A B), row23263 h.agree (rest t A B)⟩, ⟨row23339 h.agree (rest t A B), row23341 h.agree (rest t A B)⟩⟩, ⟨⟨row23431 h.agree (rest t A B), row23433 h.agree (rest t A B)⟩, ⟨row23437 h.agree (rest t A B), row23439 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23443 h.agree (rest t A B), row23445 h.agree (rest t A B)⟩, ⟨row23565 h.agree (rest t A B), row23569 h.agree (rest t A B)⟩⟩, ⟨⟨row23583 h.agree (rest t A B), row23673 h.agree (rest t A B)⟩, ⟨row23677 h.agree (rest t A B), row23681 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23691 h.agree (rest t A B), row23693 h.agree (rest t A B)⟩, ⟨row23781 h.agree (rest t A B), row23783 h.agree (rest t A B)⟩⟩, ⟨⟨row23785 h.agree (rest t A B), row23787 h.agree (rest t A B)⟩, ⟨row23793 h.agree (rest t A B), row23859 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24582 h.agree (rest t A B), row24654 h.agree (rest t A B)⟩, ⟨row24760 h.agree (rest t A B), row24856 h.agree (rest t A B)⟩⟩, ⟨⟨row24946 h.agree (rest t A B), row25014 h.agree (rest t A B)⟩, ⟨row25114 h.agree (rest t A B), row25216 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25292 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c25293 h⟩, ⟨c25294 h, c25295⟩⟩, ⟨⟨c25296, c25297⟩, ⟨c25298, c25300⟩⟩⟩⟩, ⟨⟨⟨⟨c25301, c25304⟩, ⟨c25306, c25308⟩⟩, ⟨⟨c25309 h, c25310⟩, ⟨c25313, c25317⟩⟩⟩, ⟨⟨⟨c25324 h, c25325 h⟩, ⟨c25328, c25335⟩⟩, ⟨⟨c25337, c25339⟩, ⟨c25340 h, c25342⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c25346, c25347⟩, ⟨c25351 h, c25353 h⟩⟩, ⟨⟨c25354, c25355 h⟩, ⟨c25356 h, c25357⟩⟩⟩, ⟨⟨⟨c25358, c25360⟩, ⟨c25362, c25371 h⟩⟩, ⟨⟨c25373, c25374⟩, ⟨c25376, c25377⟩⟩⟩⟩, ⟨⟨⟨⟨c25378, c25381⟩, ⟨c25383, c25385⟩⟩, ⟨⟨c25386 h, c25387 h⟩, ⟨c25389, c25391⟩⟩⟩, ⟨⟨⟨c25392, c25393⟩, ⟨c25402 h, c25404⟩⟩, ⟨⟨c25405, c25408⟩, ⟨c25409, c25412⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25414, c25416⟩, ⟨c25417 h, c25418 h⟩⟩, ⟨⟨c25420, c25421⟩, ⟨c25423, c25424⟩⟩⟩, ⟨⟨⟨c25433 h, c25435⟩, ⟨c25439, c25448 h⟩⟩, ⟨⟨c25449 h, c25451⟩, ⟨c25452, c25453⟩⟩⟩⟩, ⟨⟨⟨⟨c25455, c25459⟩, ⟨c25461, c25463⟩⟩, ⟨⟨c25464 h, c25466⟩, ⟨c25469, c25470⟩⟩⟩, ⟨⟨⟨c25487 h, c25488 h⟩, ⟨c25489, c25490⟩⟩, ⟨⟨c25492, c25494⟩, ⟨c25496, c25503 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c25505, c25506⟩, ⟨c25509, c25510⟩⟩, ⟨⟨c25513, c25515⟩, ⟨c25517, c25518 h⟩⟩⟩, ⟨⟨⟨c25519 h, c25521⟩, ⟨c25523, c25525⟩⟩, ⟨⟨c25527, c25534 h⟩, ⟨c25535, c25536⟩⟩⟩⟩, ⟨⟨⟨⟨c25539, c25540⟩, ⟨c25544, c25546⟩⟩, ⟨⟨c25548, c25557 h⟩, ⟨c25558 h, c25559 h⟩⟩⟩, ⟨⟨⟨c25560 h, c25565⟩, ⟨c25566, c25569 h⟩⟩, ⟨⟨c25572 h, c25574⟩, ⟨c25581, c25588⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25592, c25594⟩, ⟨c25598, c25602⟩⟩, ⟨⟨c25606, c25609 h⟩, ⟨c25610 h, c25612⟩⟩⟩, ⟨⟨⟨c25613, c25616 h⟩, ⟨c25619 h, c25621⟩⟩, ⟨⟨c25628, c25635⟩, ⟨c25639, c25640⟩⟩⟩⟩, ⟨⟨⟨⟨c25641, c25643⟩, ⟨c25645, c25648⟩⟩, ⟨⟨c25649, c25651⟩, ⟨c25653, c25656 h⟩⟩⟩, ⟨⟨⟨c25657 h, c25658 h⟩, ⟨c25659, c25660⟩⟩, ⟨⟨c25663 h, c25665⟩, ⟨c25669 h, c25673⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c25680, c25686⟩, ⟨c25690, c25692⟩⟩, ⟨⟨c25695, c25698⟩, ⟨c25703 h, c25705 h⟩⟩⟩, ⟨⟨⟨c25706, c25707⟩, ⟨c25708, c25710 h⟩⟩, ⟨⟨c25712, c25713 h⟩, ⟨c25715, c25716 h⟩⟩⟩⟩, ⟨⟨⟨⟨c25720, c25722⟩, ⟨c25727, c25729⟩⟩, ⟨⟨c25733, c25737⟩, ⟨c25739, c25742⟩⟩⟩, ⟨⟨⟨c25745, c25747⟩, ⟨c25750 h, c25752 h⟩⟩, ⟨⟨c25847 h, c25848 h⟩, ⟨c25849 h, c25850 h⟩⟩⟩⟩⟩, ⟨⟨⟨c25851 h, c25852 h⟩, ⟨c25947 h, c25948 h⟩⟩, ⟨⟨c25949 h, c25950 h⟩, ⟨c25951 h, c25952 h⟩⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104021
