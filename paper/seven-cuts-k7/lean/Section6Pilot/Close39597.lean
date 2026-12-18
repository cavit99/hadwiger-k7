import Section6Pilot.Attach39597
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch11
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39597
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39597 Attach39597 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 706 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,1,3⟩
  | 709 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,5,6⟩
  | 710 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,6⟩ 1
  | 711 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,6⟩ 3
  | 715 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,5,4⟩
  | 716 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,5,4⟩ 0
  | 717 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,5,4⟩ 2
  | 718 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,0⟩
  | 719 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 4
  | 720 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 5
  | 721 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,5,4⟩
  | 722 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,5,4⟩ 0
  | 723 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,5,4⟩ 2
  | 724 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,0⟩
  | 725 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,0⟩ 4
  | 726 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,0⟩ 5
  | 727 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,5,3⟩
  | 730 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,1,6⟩
  | 731 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 3
  | 732 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 5
  | 733 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,6,5,3⟩
  | 736 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,3,1,6⟩
  | 737 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 3
  | 738 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 5
  | 739 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,2,4⟩
  | 742 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,0⟩
  | 743 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,0⟩ 2
  | 744 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,0⟩ 4
  | 745 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,2,4⟩
  | 746 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 0
  | 747 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 5
  | 748 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,0⟩
  | 749 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,0⟩ 2
  | 750 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,0⟩ 4
  | 751 => endFull t A B {0,2,4} {1,3,6} 5 1
  | 752 => endC1 t B {0,2,4} {1,3,6} 5 1
  | 753 => endC2 t A B {0,2,4} {1,3,6} 5 1 0
  | 754 => endC2 t A B {0,2,4} {1,3,6} 5 1 2
  | 755 => endC2 t A B {0,2,4} {1,3,6} 5 1 4
  | 756 => False
  | 757 => endC3b t A B {0,2,4} {1,3,6} 5 1
  | 758 => ordFull t A {0,2,4} {1,3,6} 5 3
  | 759 => ordFull t A {0,2,4} {1,3,6} 5 6
  | 760 => endFull t B A {0,2,4} {1,3,6} 5 1
  | 761 => endC1 t A {0,2,4} {1,3,6} 5 1
  | 762 => endC2 t B A {0,2,4} {1,3,6} 5 1 0
  | 763 => endC2 t B A {0,2,4} {1,3,6} 5 1 2
  | 764 => endC2 t B A {0,2,4} {1,3,6} 5 1 4
  | 765 => False
  | 766 => endC3b t B A {0,2,4} {1,3,6} 5 1
  | 767 => ordFull t B {0,2,4} {1,3,6} 5 3
  | 768 => ordFull t B {0,2,4} {1,3,6} 5 6
  | 769 => ordFull t A {1,3,6} {0,2,4} 5 0
  | 770 => endFull t A B {1,3,6} {0,2,4} 5 2
  | 771 => endC1 t B {1,3,6} {0,2,4} 5 2
  | 772 => endC2 t A B {1,3,6} {0,2,4} 5 2 1
  | 773 => endC2 t A B {1,3,6} {0,2,4} 5 2 3
  | 774 => endC2 t A B {1,3,6} {0,2,4} 5 2 6
  | 775 => False
  | 776 => endC3b t A B {1,3,6} {0,2,4} 5 2
  | 777 => ordFull t A {1,3,6} {0,2,4} 5 4
  | 778 => ordFull t B {1,3,6} {0,2,4} 5 0
  | 779 => endFull t B A {1,3,6} {0,2,4} 5 2
  | 780 => endC1 t A {1,3,6} {0,2,4} 5 2
  | 781 => endC2 t B A {1,3,6} {0,2,4} 5 2 1
  | 782 => endC2 t B A {1,3,6} {0,2,4} 5 2 3
  | 783 => endC2 t B A {1,3,6} {0,2,4} 5 2 6
  | 784 => False
  | 785 => endC3b t B A {1,3,6} {0,2,4} 5 2
  | 786 => ordFull t B {1,3,6} {0,2,4} 5 4
  | 805 => ordFull t A {0,4,5} {1,3,6} 2 6
  | 806 => ordFull t B {0,4,5} {1,3,6} 2 6
  | 816 => ordFull t B {1,3,6} {0,4,5} 2 0
  | 817 => ordFull t B {1,3,6} {0,4,5} 2 4
  | 818 => endFull t B A {1,3,6} {0,4,5} 2 5
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39597.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach39597.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach39597.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach39597.val Selector.valuation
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

private theorem aux706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 706 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,1,3⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 706 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,5,6⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,6⟩ 1 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,5,6⟩ 3 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,5,4⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,5,4⟩ 0 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,5,4⟩ 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 718 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,0⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 718 (by decide)]
  rfl

private theorem aux719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 719 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 4 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 719 (by decide)]
  rfl

private theorem aux720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 720 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,0⟩ 5 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 720 (by decide)]
  rfl

private theorem aux721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 721 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,5,4⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 721 (by decide)]
  rfl

private theorem aux722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 722 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,5,4⟩ 0 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 722 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,5,4⟩ 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 724 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,0⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 724 (by decide)]
  rfl

private theorem aux725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 725 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,0⟩ 4 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 725 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,0⟩ 5 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 727 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,6,5,3⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 727 (by decide)]
  rfl

private theorem aux730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 730 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,3,1,6⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 730 (by decide)]
  rfl

private theorem aux731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 731 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 3 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 731 (by decide)]
  rfl

private theorem aux732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 732 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,3,1,6⟩ 5 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 732 (by decide)]
  rfl

private theorem aux733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 733 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,6,5,3⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 733 (by decide)]
  rfl

private theorem aux736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 736 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,3,1,6⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 736 (by decide)]
  rfl

private theorem aux737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 737 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 3 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 737 (by decide)]
  rfl

private theorem aux738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 738 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,3,1,6⟩ 5 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 738 (by decide)]
  rfl

private theorem aux739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 739 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,2,4⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 739 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,0⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,0⟩ 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,0⟩ 4 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,2,4⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 0 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 5 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 748 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,0⟩ := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 748 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,0⟩ 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,0⟩ 4 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ endFull t A B {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ endC1 t B {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ endC2 t A B {0,2,4} {1,3,6} 5 1 0 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ endC2 t A B {0,2,4} {1,3,6} 5 1 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ endC2 t A B {0,2,4} {1,3,6} 5 1 4 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ False := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ endC3b t A B {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ ordFull t A {0,2,4} {1,3,6} 5 3 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ ordFull t A {0,2,4} {1,3,6} 5 6 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ endFull t B A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ endC1 t A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 0 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 4 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ False := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

private theorem aux766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 766 ↔ endC3b t B A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 766 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ ordFull t B {0,2,4} {1,3,6} 5 3 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 768 ↔ ordFull t B {0,2,4} {1,3,6} 5 6 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 768 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ ordFull t A {1,3,6} {0,2,4} 5 0 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ endFull t A B {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ endC1 t B {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ endC2 t A B {1,3,6} {0,2,4} 5 2 1 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ endC2 t A B {1,3,6} {0,2,4} 5 2 3 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ endC2 t A B {1,3,6} {0,2,4} 5 2 6 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ False := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ endC3b t A B {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ ordFull t A {1,3,6} {0,2,4} 5 4 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ ordFull t B {1,3,6} {0,2,4} 5 0 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ endFull t B A {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ endC1 t A {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ endC2 t B A {1,3,6} {0,2,4} 5 2 1 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ endC2 t B A {1,3,6} {0,2,4} 5 2 3 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ endC2 t B A {1,3,6} {0,2,4} 5 2 6 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

private theorem aux784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 784 ↔ False := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 784 (by decide)]
  rfl

private theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ endC3b t B A {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

private theorem aux786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 786 ↔ ordFull t B {1,3,6} {0,2,4} 5 4 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 786 (by decide)]
  rfl

private theorem aux805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 805 ↔ ordFull t A {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 805 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ ordFull t B {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 816 ↔ ordFull t B {1,3,6} {0,4,5} 2 0 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 816 (by decide)]
  rfl

private theorem aux817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 817 ↔ ordFull t B {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 817 (by decide)]
  rfl

private theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ endFull t B A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach39597.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

private theorem c417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 77 → ¬ v t A B 91 → ¬ v t A B 82 → ¬ v t A B 78 → ¬ v t A B 81 → ¬ v t A B 115 → ¬ v t A B 180 → False := by
  intro hp
  have hm : ps[76] ∈ family G t A := (Membership.left 76 (by decide)).mp hp
  have hsub : ∀ s ∈ ([20, 104] : List Nat), Joint.decode s ∈ ps[76] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[76] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([20, 104] : List Nat), s ∈ raw[76] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 76 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[76].card = raw[76].length := by
    have hok := matched.2 76 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([20, 104] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[76].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := ps.length) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [20, 104] hsub hbud [91, 82, 78, 81, 115, 180]
    (by decide +kernel) (by decide +kernel)

private theorem c418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 180 → ¬ v t A B 194 → ¬ v t A B 185 → ¬ v t A B 181 → ¬ v t A B 184 → ¬ v t A B 12 → ¬ v t A B 77 → False := by
  intro hp
  have hm : ps[76] ∈ family G t B := (Membership.right 76 (by decide)).mp hp
  have hsub : ∀ s ∈ ([20, 104] : List Nat), Joint.decode s ∈ ps[76] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[76] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([20, 104] : List Nat), s ∈ raw[76] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 76 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[76].card = raw[76].length := by
    have hok := matched.2 76 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([20, 104] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[76].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := ps.length) (offY := 0) h.agree checked matched h.crit
    h.flip.sep h.flip.cut h.flip.ha h.flip.hb outB outA (by decide) (by decide) hm [20, 104] hsub hbud [194, 185, 181, 184, 12, 77]
    (by decide +kernel) (by decide +kernel)

private theorem c25627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 2 → ¬ v t A B 16 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 12 → ¬ v t A B 706 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,1,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨5,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,6,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux706.mpr h3)

private theorem c25644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨5,6,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨5,6,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux706.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 105 → ¬ v t A B 119 → ¬ v t A B 106 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 105 → ¬ v t A B 119 → ¬ v t A B 104 → ¬ v t A B 709 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux709.mpr h3)

private theorem c25661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux709.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c25669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨1,3,5,6⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux710.mp p).1)

private theorem c25671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 117 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.armFace ⟨1,3,5,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux711.mp p).1)

private theorem c25673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 710 → ¬ v t A B 711 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux709.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux710.mpr hp)
  · exact n1 (aux711.mpr hq)

private theorem c25689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 4 → ¬ v t A B 49 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 48 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 4 → ¬ v t A B 49 → ¬ v t A B 1 → ¬ v t A B 715 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,5,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 48 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux715.mpr h3)

private theorem c25691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨2,0,5,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat false 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨2,0,5,4⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c25696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux715.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,0,5,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux716.mp p).1)

private theorem c25701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 716 → ¬ v t A B 104 → ¬ v t A B 134 → ¬ v t A B 137 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 74 17) (fun q => TradeIndex.armTest ⟨2,0,5,4⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [104, 134, 137] (by decide +kernel) (aux716.mp p).2

private theorem c25702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨2,0,5,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux717.mp p).1)

private theorem c25704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 716 → ¬ v t A B 717 → ¬ v t A B 104 → False := by
  intro p n0 n1 nb
  rcases (aux715.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux717.mpr hp)
  · exact n0 (aux716.mpr hq)

private theorem c25705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 31 → ¬ v t A B 718 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 30 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux718.mpr h3)

private theorem c25706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.paint ⟨5,4,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux718.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat false 95 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨5,4,2,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux718.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨5,4,2,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux718.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux718.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 3, 1] (TradeIndex.paint ⟨5,4,2,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux718.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c25716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 719 → ¬ v t A B 104 → ¬ v t A B 134 → ¬ v t A B 137 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 74 17) (fun q => TradeIndex.armTest ⟨5,4,2,0⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [104, 134, 137] (by decide +kernel) (aux719.mp p).2

private theorem c25718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 720 → ¬ v t A B 134 → ¬ v t A B 141 → ¬ v t A B 148 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 74 33) (fun q => TradeIndex.armTest ⟨5,4,2,0⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [134, 141, 148] (by decide +kernel) (aux720.mp p).2

private theorem c25719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 719 → ¬ v t A B 720 → ¬ v t A B 134 → False := by
  intro p n0 n1 nb
  rcases (aux718.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 30 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux720.mpr hp)
  · exact n0 (aux719.mpr hq)

private theorem c25720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 107 → ¬ v t A B 152 → ¬ v t A B 110 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 48 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 107 → ¬ v t A B 152 → ¬ v t A B 104 → ¬ v t A B 721 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,5,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 48 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux721.mpr h3)

private theorem c25722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨2,0,5,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux721.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux721.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux721.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 722 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 40 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,0,5,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux722.mp p).1)

private theorem c25732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 722 → ¬ v t A B 1 → ¬ v t A B 31 → ¬ v t A B 34 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 17) (fun q => TradeIndex.armTest ⟨2,0,5,4⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 31, 34] (by decide +kernel) (aux722.mp p).2

private theorem c25733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨2,0,5,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux723.mp p).1)

private theorem c25734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 723 → ¬ v t A B 1 → ¬ v t A B 38 → ¬ v t A B 41 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 20) (fun q => TradeIndex.armTest ⟨2,0,5,4⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 38, 41] (by decide +kernel) (aux723.mp p).2

private theorem c25735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 722 → ¬ v t A B 723 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux721.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux723.mpr hp)
  · exact n0 (aux722.mpr hq)

private theorem c25736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 107 → ¬ v t A B 110 → ¬ v t A B 134 → ¬ v t A B 724 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 30 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux724.mpr h3)

private theorem c25738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 199 → False := by
  intro p deny
  exact deny ((litPat true 95 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨5,4,2,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux724.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux724.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨5,4,2,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux725.mp p).1)

private theorem c25748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨5,4,2,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux726.mp p).1)

private theorem c25750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 725 → ¬ v t A B 726 → ¬ v t A B 31 → False := by
  intro p n0 n1 nb
  rcases (aux724.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 30 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux726.mpr hp)
  · exact n0 (aux725.mpr hq)

private theorem c25759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 11 → ¬ v t A B 13 → ¬ v t A B 14 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,3,5⟩) h (by decide) (by decide)
    ((litPat false 10 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 12 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 13 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 11 → ¬ v t A B 13 → ¬ v t A B 1 → ¬ v t A B 727 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,5,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 12 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,5,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux727.mpr h3)

private theorem c25761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 3, 2, 4, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat false 61 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux727.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 11 → ¬ v t A B 14 → ¬ v t A B 12 → ¬ v t A B 730 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,3,1,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 13 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux730.mpr h3)

private theorem c25777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 730 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat false 77 [0, 1, 2, 3, 2, 3, 4] (TradeIndex.paint ⟨5,3,1,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux730.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 730 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨5,3,1,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux730.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 731 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨5,3,1,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux731.mp p).1)

private theorem c25787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 15 → False := by
  intro p deny
  exact deny ((litPat false 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨5,3,1,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux732.mp p).1)

private theorem c25789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 730 → ¬ v t A B 731 → ¬ v t A B 732 → ¬ v t A B 115 → False := by
  intro p n0 n1 nb
  rcases (aux730.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 11 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux732.mpr hp)
  · exact n0 (aux731.mpr hq)

private theorem c25790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 114 → ¬ v t A B 116 → ¬ v t A B 117 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 10 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 12 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 13 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 114 → ¬ v t A B 116 → ¬ v t A B 104 → ¬ v t A B 733 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,6,5,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 12 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.face ⟨1,6,5,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,6,5,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux733.mpr h3)

private theorem c25792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 733 → ¬ v t A B 117 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.paint ⟨1,6,5,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux733.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 114 → ¬ v t A B 117 → ¬ v t A B 115 → ¬ v t A B 736 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,3,1,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 0, 2, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 13 [0, 1, 0, 2, 0, 3, 1] (TradeIndex.face ⟨5,3,1,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux736.mpr h3)

private theorem c25808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 181 → False := by
  intro p deny
  exact deny ((litPat true 77 [0, 1, 2, 3, 2, 3, 4] (TradeIndex.paint ⟨5,3,1,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux736.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 178 → False := by
  intro p deny
  exact deny ((litPat true 74 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨5,3,1,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux736.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨5,3,1,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux737.mp p).1)

private theorem c25818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨5,3,1,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux738.mp p).1)

private theorem c25820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 737 → ¬ v t A B 738 → ¬ v t A B 12 → False := by
  intro p n0 n1 nb
  rcases (aux736.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 11 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨5,3,1,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux738.mpr hp)
  · exact n0 (aux737.mpr hq)

private theorem c25821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 32 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((litPat false 31 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 135 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((litPat true 31 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 38 → ¬ v t A B 41 → ¬ v t A B 45 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,2,4⟩) h (by decide) (by decide)
    ((litPat false 37 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 40 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 44 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 38 → ¬ v t A B 41 → ¬ v t A B 31 → ¬ v t A B 739 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,2,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 37 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 40 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 30 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux739.mpr h3)

private theorem c25827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat false 85 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat false 83 [0, 1, 2, 3, 4, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 3, 2, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 739 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat false 70 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux739.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c25841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 38 → ¬ v t A B 45 → ¬ v t A B 1 → ¬ v t A B 742 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 37 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 44 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux742.mpr h3)

private theorem c25842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.paint ⟨2,4,5,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat false 80 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat false 78 [0, 1, 2, 3, 2, 4, 1] (TradeIndex.paint ⟨2,4,5,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c25846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.paint ⟨2,4,5,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 3, 2, 0, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat false 70 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨2,4,5,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c25849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 2, 1, 2, 0, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux742.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c25851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨2,4,5,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux743.mp p).1)

private theorem c25853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,4,5,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux744.mp p).1)

private theorem c25855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 743 → ¬ v t A B 744 → ¬ v t A B 104 → False := by
  intro p n0 n1 nb
  rcases (aux742.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux743.mpr hp)
  · exact n1 (aux744.mpr hq)

private theorem c25856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 141 → ¬ v t A B 144 → ¬ v t A B 148 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,2,4⟩) h.flip (by decide) (by decide)
    ((litPat true 37 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 40 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 44 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 141 → ¬ v t A B 144 → ¬ v t A B 134 → ¬ v t A B 745 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,2,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 37 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 40 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 30 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux745.mpr h3)

private theorem c25859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 189 → False := by
  intro p deny
  exact deny ((litPat true 85 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux745.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 176 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 2, 3, 2, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux745.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 746 → ¬ v t A B 1 → ¬ v t A B 31 → ¬ v t A B 34 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 17) (fun q => TradeIndex.armTest ⟨5,0,2,4⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 31, 34] (by decide +kernel) (aux746.mp p).2

private theorem c25870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 747 → ¬ v t A B 4 → ¬ v t A B 31 → ¬ v t A B 49 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 48) (fun q => TradeIndex.armTest ⟨5,0,2,4⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [4, 31, 49] (by decide +kernel) (aux747.mp p).2

private theorem c25871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 746 → ¬ v t A B 747 → ¬ v t A B 31 → False := by
  intro p n0 n1 nb
  rcases (aux745.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 30 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux747.mpr hp)
  · exact n0 (aux746.mpr hq)

private theorem c25872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 141 → ¬ v t A B 148 → ¬ v t A B 104 → ¬ v t A B 748 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 37 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 44 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux748.mpr h3)

private theorem c25874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 80 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux748.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 182 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 3, 2, 4, 1] (TradeIndex.paint ⟨2,4,5,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux748.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c25876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux748.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c25878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 176 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 2, 3, 2, 0, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux748.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 174 → False := by
  intro p deny
  exact deny ((litPat true 70 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨2,4,5,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux748.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c25880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 2, 1, 2, 0, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux748.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c25882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨2,4,5,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux749.mp p).1)

private theorem c25883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 749 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 7 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 5) (fun q => TradeIndex.armTest ⟨2,4,5,0⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 4, 7] (by decide +kernel) (aux749.mp p).2

private theorem c25884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,4,5,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux750.mp p).1)

private theorem c25885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 750 → ¬ v t A B 1 → ¬ v t A B 31 → ¬ v t A B 34 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 74 17) (fun q => TradeIndex.armTest ⟨2,4,5,0⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 31, 34] (by decide +kernel) (aux750.mp p).2

private theorem c25886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 749 → ¬ v t A B 750 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux748.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux749.mpr hp)
  · exact n1 (aux750.mpr hq)

private theorem c25895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 1 → ¬ v t A B 14 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 13 2 {0,2,4} {1,3,6} 5 1 3 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c25896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 104 → ¬ v t A B 117 → ¬ v t A B 106 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 13 2 {0,2,4} {1,3,6} 5 1 3 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c25897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 1 → ¬ v t A B 41 → ¬ v t A B 7 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 40 6 {1,3,6} {0,2,4} 5 2 0 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c25898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 104 → ¬ v t A B 144 → ¬ v t A B 110 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 40 6 {1,3,6} {0,2,4} 5 2 0 4
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c25903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := (aux751.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := aux752.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 753 → ¬ v t A B 115 → ¬ v t A B 180 → False := by
  intro p
  have hw := (aux753.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [115, 180] (by decide +kernel) hw

private theorem c25910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 754 → ¬ v t A B 115 → ¬ v t A B 167 → False := by
  intro p
  have hw := (aux754.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 2 = Joint.decode 17 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 17 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [115, 167] (by decide +kernel) hw

private theorem c25912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux755.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 756 → ¬ v t A B 7 → False := by
  intro p; exact (aux756.mp p).elim

private theorem c25926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 757 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux757.mp p).1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 752 → ¬ v t A B 753 → ¬ v t A B 754 → ¬ v t A B 755 → ¬ v t A B 756 → ¬ v t A B 757 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux751.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux752.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux753.mpr h2)
    · exact n2b (aux754.mpr h2)
    · exact n2c (aux755.mpr h2)
  · exact n3b (aux757.mpr h3)

private theorem c25932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux758.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux758.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux758.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux759.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux759.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux759.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 1 → ¬ v t A B 751 → ¬ v t A B 758 → ¬ v t A B 759 → ¬ v t A B 15 → False := by
  intro p na751 na758 na759 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth false 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na751 (aux751.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na758 (aux758.mpr hand)
    · exact na759 (aux759.mpr hand)

private theorem c25948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 1 → ¬ v t A B 751 → ¬ v t A B 758 → ¬ v t A B 759 → ¬ v t A B 14 → False := by
  intro p na751 na758 na759 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {0,2,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na751 (aux751.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na758 (aux758.mpr hand)
    · exact na759 (aux759.mpr hand)

private theorem c25949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 1 → ¬ v t A B 751 → ¬ v t A B 758 → ¬ v t A B 759 → ¬ v t A B 3 → False := by
  intro p na751 na758 na759 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na751 (aux751.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na758 (aux758.mpr hand)
    · exact na759 (aux759.mpr hand)

private theorem c25950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := (aux760.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := aux761.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 762 → ¬ v t A B 12 → ¬ v t A B 77 → False := by
  intro p
  have hw := (aux762.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [12, 77] (by decide +kernel) hw

private theorem c25957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 763 → ¬ v t A B 12 → ¬ v t A B 64 → False := by
  intro p
  have hw := (aux763.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 2 = Joint.decode 17 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 17 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [12, 64] (by decide +kernel) hw

private theorem c25959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := (aux764.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 765 → ¬ v t A B 110 → False := by
  intro p; exact (aux765.mp p).elim

private theorem c25973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 766 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux766.mp p).1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 761 → ¬ v t A B 762 → ¬ v t A B 763 → ¬ v t A B 764 → ¬ v t A B 765 → ¬ v t A B 766 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux760.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux761.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux762.mpr h2)
    · exact n2b (aux763.mpr h2)
    · exact n2c (aux764.mpr h2)
  · exact n3b (aux766.mpr h3)

private theorem c25979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := ((aux767.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 40 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux767.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 144 → False := by
  intro p deny
  have mem := ((aux768.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 40 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux768.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 104 → ¬ v t A B 760 → ¬ v t A B 767 → ¬ v t A B 768 → ¬ v t A B 118 → False := by
  intro p na760 na767 na768 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth true 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na760 (aux760.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na767 (aux767.mpr hand)
    · exact na768 (aux768.mpr hand)

private theorem c25996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 104 → ¬ v t A B 760 → ¬ v t A B 767 → ¬ v t A B 768 → ¬ v t A B 106 → False := by
  intro p na760 na767 na768 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na760 (aux760.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na767 (aux767.mpr hand)
    · exact na768 (aux768.mpr hand)

private theorem c25998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux769.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := ((aux769.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux770.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := aux771.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = {0,4,5} by decide] at mem
  exact deny ((litBoth true 30 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := (aux772.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 773 → ¬ v t A B 134 → ¬ v t A B 161 → False := by
  intro p
  have hw := (aux773.mp p).2.2
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 49 66 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [134, 161] (by decide +kernel) hw

private theorem c26015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 774 → ¬ v t A B 134 → ¬ v t A B 135 → ¬ v t A B 136 → False := by
  intro p
  have hw := (aux774.mp p).2.2
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 6 = Joint.decode 10 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 49 10 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [134, 135, 136] (by decide +kernel) hw

private theorem c26017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 15 → False := by
  intro p; exact (aux775.mp p).elim

private theorem c26024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux776.mp p).1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 770 → ¬ v t A B 771 → ¬ v t A B 772 → ¬ v t A B 773 → ¬ v t A B 774 → ¬ v t A B 775 → ¬ v t A B 776 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux770.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux771.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux772.mpr h2)
    · exact n2b (aux773.mpr h2)
    · exact n2c (aux774.mpr h2)
  · exact n3b (aux776.mpr h3)

private theorem c26034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux777.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := ((aux777.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 3, 1] rfl {1,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 1 → ¬ v t A B 769 → ¬ v t A B 770 → ¬ v t A B 777 → ¬ v t A B 34 → False := by
  intro p na769 na770 na777 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na770 (aux770.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na769 (aux769.mpr hand)
    · exact na777 (aux777.mpr hand)

private theorem c26045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux778.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux778.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 137 → False := by
  intro p deny
  have mem := (aux779.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 31 → False := by
  intro p deny
  have mem := aux780.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = {0,4,5} by decide] at mem
  exact deny ((litBoth false 30 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 781 → ¬ v t A B 31 → ¬ v t A B 60 → False := by
  intro p
  have hw := (aux781.mp p).2.2
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 1 = Joint.decode 72 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 72 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [31, 60] (by decide +kernel) hw

private theorem c26059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 782 → ¬ v t A B 31 → ¬ v t A B 58 → False := by
  intro p
  have hw := (aux782.mp p).2.2
  rw [show insert (5 : V) (({0,2,4} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 66 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [31, 58] (by decide +kernel) hw

private theorem c26061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux783.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 106 → False := by
  intro p; exact (aux784.mp p).elim

private theorem c26075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 785 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux785.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 780 → ¬ v t A B 781 → ¬ v t A B 782 → ¬ v t A B 783 → ¬ v t A B 784 → ¬ v t A B 785 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux779.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux780.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux781.mpr h2)
    · exact n2b (aux782.mpr h2)
    · exact n2c (aux783.mpr h2)
  · exact n3b (aux785.mpr h3)

private theorem c26080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := (aux786.mp p).1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux786.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 14 (by decide) [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux786.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 104 → ¬ v t A B 778 → ¬ v t A B 779 → ¬ v t A B 786 → ¬ v t A B 144 → False := by
  intro p na778 na779 na786 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 40 (by decide) [0, 1, 2, 1, 2, 3, 1] rfl {1,3,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na779 (aux779.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na778 (aux778.mpr hand)
    · exact na786 (aux786.mpr hand)

private theorem c26089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 104 → ¬ v t A B 778 → ¬ v t A B 779 → ¬ v t A B 786 → ¬ v t A B 137 → False := by
  intro p na778 na779 na786 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na779 (aux779.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na778 (aux778.mpr hand)
    · exact na786 (aux786.mpr hand)

private theorem c26090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 104 → ¬ v t A B 778 → ¬ v t A B 779 → ¬ v t A B 786 → ¬ v t A B 110 → False := by
  intro p na778 na779 na786 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 6 (by decide) [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na779 (aux779.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na778 (aux778.mpr hand)
    · exact na786 (aux786.mpr hand)

private theorem c26185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 12 → ¬ v t A B 77 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 76 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true) j hj)

private theorem c26186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 12 → ¬ v t A B 64 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 63 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true) j hj)

private theorem c26187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 12 → ¬ v t A B 19 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true) j hj)

private theorem c26188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 115 → ¬ v t A B 180 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 76 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true) j hj)

private theorem c26189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 115 → ¬ v t A B 167 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 63 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true) j hj)

private theorem c26190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 115 → ¬ v t A B 122 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39597 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39597 1 j = true) j hj)

private theorem c26191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux805.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 32 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 49 → False := by
  intro p deny
  have mem := ((aux805.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 48 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := ((aux805.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux805.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 31 → ¬ v t A B 805 → ¬ v t A B 60 → False := by
  intro p na805 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 30 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth false 59 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na805 (aux805.mpr hand)

private theorem c26200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 31 → ¬ v t A B 805 → ¬ v t A B 58 → False := by
  intro p na805 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 30 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth false 57 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na805 (aux805.mpr hand)

private theorem c26201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 31 → ¬ v t A B 805 → ¬ v t A B 33 → False := by
  intro p na805 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 30 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth false 32 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na805 (aux805.mpr hand)

private theorem c26202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 136 → False := by
  intro p deny
  have mem := (aux806.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 32 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 152 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 48 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 137 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 134 → ¬ v t A B 806 → ¬ v t A B 163 → False := by
  intro p na806 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 30 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth true 59 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na806 (aux806.mpr hand)

private theorem c26211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 134 → ¬ v t A B 806 → ¬ v t A B 161 → False := by
  intro p na806 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 30 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth true 57 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na806 (aux806.mpr hand)

private theorem c26212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 134 → ¬ v t A B 806 → ¬ v t A B 136 → False := by
  intro p na806 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 30 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth true 32 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39597 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39597 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na806 (aux806.mpr hand)

private theorem c26261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 816 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux816.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 59 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux817.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 59 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 137 → False := by
  intro p deny
  have mem := (aux818.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c26306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39597) : v t A B 134 → ¬ v t A B 816 → ¬ v t A B 817 → ¬ v t A B 818 → ¬ v t A B 137 → False := by
  intro p na816 na817 na818 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 30 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39597 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39597 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na818 (aux818.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39597 2 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na816 (aux816.mpr hand)
    · exact na817 (aux817.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39597 i j = true) : False := by
  have agree : Realizes G t 39597 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39597 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39597.unsat (v t A B) (show R39597.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 6 (by decide), no 9 (by decide)⟩, ⟨no 10 (by decide), no 11 (by decide)⟩⟩⟩, ⟨⟨⟨no 12 (by decide), no 13 (by decide)⟩, ⟨no 14 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 18 (by decide), no 21 (by decide)⟩, ⟨no 22 (by decide), no 26 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 30 (by decide), no 32 (by decide)⟩, ⟨no 33 (by decide), no 35 (by decide)⟩⟩, ⟨⟨no 37 (by decide), no 39 (by decide)⟩, ⟨no 40 (by decide), no 42 (by decide)⟩⟩⟩, ⟨⟨⟨no 43 (by decide), no 44 (by decide)⟩, ⟨no 48 (by decide), no 57 (by decide)⟩⟩, ⟨⟨no 59 (by decide), no 61 (by decide)⟩, ⟨no 63 (by decide), no 65 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 68 (by decide), no 70 (by decide)⟩, ⟨no 72 (by decide), no 74 (by decide)⟩⟩, ⟨⟨no 75 (by decide), no 76 (by decide)⟩, ⟨no 77 (by decide), no 78 (by decide)⟩⟩⟩, ⟨⟨⟨no 80 (by decide), no 81 (by decide)⟩, ⟨no 83 (by decide), no 85 (by decide)⟩⟩, ⟨⟨no 90 (by decide), no 93 (by decide)⟩, ⟨no 95 (by decide), c417 h⟩⟩⟩⟩, ⟨⟨⟨⟨c418 h, row495 h.agree (rest t A B)⟩, ⟨row496 h.agree (rest t A B), row500 h.agree (rest t A B)⟩⟩, ⟨⟨row567 h.agree (rest t A B), row568 h.agree (rest t A B)⟩, ⟨row571 h.agree (rest t A B), row584 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row593 h.agree (rest t A B), row614 h.agree (rest t A B)⟩, ⟨row663 h.agree (rest t A B), row664 h.agree (rest t A B)⟩⟩, ⟨⟨row673 h.agree (rest t A B), row674 h.agree (rest t A B)⟩, ⟨row693 h.agree (rest t A B), row694 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row775 h.agree (rest t A B), row776 h.agree (rest t A B)⟩, ⟨row783 h.agree (rest t A B), row784 h.agree (rest t A B)⟩⟩, ⟨⟨row869 h.agree (rest t A B), row875 h.agree (rest t A B)⟩, ⟨row876 h.agree (rest t A B), row877 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row881 h.agree (rest t A B), row882 h.agree (rest t A B)⟩, ⟨row898 h.agree (rest t A B), row983 h.agree (rest t A B)⟩⟩, ⟨⟨row984 h.agree (rest t A B), row987 h.agree (rest t A B)⟩, ⟨row1000 h.agree (rest t A B), row1001 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1027 h.agree (rest t A B), row1028 h.agree (rest t A B)⟩, ⟨row1042 h.agree (rest t A B), row1165 h.agree (rest t A B)⟩⟩, ⟨⟨row1166 h.agree (rest t A B), row1193 h.agree (rest t A B)⟩, ⟨row1257 h.agree (rest t A B), row1258 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1262 h.agree (rest t A B), row1269 h.agree (rest t A B)⟩, ⟨row1270 h.agree (rest t A B), row1367 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1368 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1369 h.agree (rest t A B)⟩, ⟨row1371 h.agree (rest t A B), row1372 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1375 h.agree (rest t A B), row1376 h.agree (rest t A B)⟩, ⟨row1377 h.agree (rest t A B), row1378 h.agree (rest t A B)⟩⟩, ⟨⟨row1381 h.agree (rest t A B), row1382 h.agree (rest t A B)⟩, ⟨row1385 h.agree (rest t A B), row1386 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1410 h.agree (rest t A B), row1457 h.agree (rest t A B)⟩, ⟨row1458 h.agree (rest t A B), row1461 h.agree (rest t A B)⟩⟩, ⟨⟨row1462 h.agree (rest t A B), row1463 h.agree (rest t A B)⟩, ⟨row1464 h.agree (rest t A B), row1465 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1466 h.agree (rest t A B), row1471 h.agree (rest t A B)⟩, ⟨row1472 h.agree (rest t A B), row1473 h.agree (rest t A B)⟩⟩, ⟨⟨row1477 h.agree (rest t A B), row1478 h.agree (rest t A B)⟩, ⟨row1479 h.agree (rest t A B), row1480 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1483 h.agree (rest t A B), row1495 h.agree (rest t A B)⟩, ⟨row1500 h.agree (rest t A B), row1501 h.agree (rest t A B)⟩⟩, ⟨⟨row1502 h.agree (rest t A B), row1623 h.agree (rest t A B)⟩, ⟨row1624 h.agree (rest t A B), row1625 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1626 h.agree (rest t A B), row1646 h.agree (rest t A B)⟩, ⟨row1648 h.agree (rest t A B), row1705 h.agree (rest t A B)⟩⟩, ⟨⟨row1706 h.agree (rest t A B), row1709 h.agree (rest t A B)⟩, ⟨row1710 h.agree (rest t A B), row1716 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1717 h.agree (rest t A B), row1718 h.agree (rest t A B)⟩, ⟨row1811 h.agree (rest t A B), row1812 h.agree (rest t A B)⟩⟩, ⟨⟨row1823 h.agree (rest t A B), row1824 h.agree (rest t A B)⟩, ⟨row1827 h.agree (rest t A B), row1828 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1860 h.agree (rest t A B), row1862 h.agree (rest t A B)⟩, ⟨row1923 h.agree (rest t A B), row1924 h.agree (rest t A B)⟩⟩, ⟨⟨row1929 h.agree (rest t A B), row1930 h.agree (rest t A B)⟩, ⟨row1935 h.agree (rest t A B), row1936 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1943 h.agree (rest t A B), row1944 h.agree (rest t A B)⟩, ⟨row1967 h.agree (rest t A B), row2049 h.agree (rest t A B)⟩⟩, ⟨⟨row2050 h.agree (rest t A B), row2057 h.agree (rest t A B)⟩, ⟨row2058 h.agree (rest t A B), row2071 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2072 h.agree (rest t A B), row2073 h.agree (rest t A B)⟩, ⟨row2074 h.agree (rest t A B), row2159 h.agree (rest t A B)⟩⟩, ⟨⟨row2160 h.agree (rest t A B), row2163 h.agree (rest t A B)⟩, ⟨row2164 h.agree (rest t A B), row2173 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2174 h.agree (rest t A B), row2241 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2242 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2247 h.agree (rest t A B)⟩⟩, ⟨⟨row2248 h.agree (rest t A B), row2319 h.agree (rest t A B)⟩, ⟨row2320 h.agree (rest t A B), row2327 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2328 h.agree (rest t A B), row2407 h.agree (rest t A B)⟩, ⟨row2409 h.agree (rest t A B), row2410 h.agree (rest t A B)⟩⟩, ⟨⟨row2413 h.agree (rest t A B), row2414 h.agree (rest t A B)⟩, ⟨row2416 h.agree (rest t A B), row2422 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2503 h.agree (rest t A B), row2507 h.agree (rest t A B)⟩, ⟨row2508 h.agree (rest t A B), row2509 h.agree (rest t A B)⟩⟩, ⟨⟨row2510 h.agree (rest t A B), row2524 h.agree (rest t A B)⟩, ⟨row2527 h.agree (rest t A B), row2528 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2677 h.agree (rest t A B), row2678 h.agree (rest t A B)⟩, ⟨row2687 h.agree (rest t A B), row2688 h.agree (rest t A B)⟩⟩, ⟨⟨row2707 h.agree (rest t A B), row2799 h.agree (rest t A B)⟩, ⟨row2800 h.agree (rest t A B), row2805 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2806 h.agree (rest t A B), row2901 h.agree (rest t A B)⟩, ⟨row2902 h.agree (rest t A B), row3007 h.agree (rest t A B)⟩⟩, ⟨⟨row3008 h.agree (rest t A B), row3125 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3126 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3127 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3128 h.agree (rest t A B), row3211 h.agree (rest t A B)⟩, ⟨row3212 h.agree (rest t A B), row3289 h.agree (rest t A B)⟩⟩, ⟨⟨row3297 h.agree (rest t A B), row3302 h.agree (rest t A B)⟩, ⟨row3311 h.agree (rest t A B), row3315 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3455 h.agree (rest t A B), row3458 h.agree (rest t A B)⟩, ⟨row3565 h.agree (rest t A B), row3566 h.agree (rest t A B)⟩⟩, ⟨⟨row3649 h.agree (rest t A B), row3650 h.agree (rest t A B)⟩, ⟨row3657 h.agree (rest t A B), row3658 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3672 h.agree (rest t A B), row3673 h.agree (rest t A B)⟩, ⟨row3674 h.agree (rest t A B), row3759 h.agree (rest t A B)⟩⟩, ⟨⟨row3760 h.agree (rest t A B), row3765 h.agree (rest t A B)⟩, ⟨row3771 h.agree (rest t A B), row3883 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3884 h.agree (rest t A B), row3963 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3964 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3969 h.agree (rest t A B)⟩⟩, ⟨⟨row3971 h.agree (rest t A B), row3972 h.agree (rest t A B)⟩, ⟨row4043 h.agree (rest t A B), row4059 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4060 h.agree (rest t A B), row4161 h.agree (rest t A B)⟩, ⟨row4163 h.agree (rest t A B), row4178 h.agree (rest t A B)⟩⟩, ⟨⟨row4209 h.agree (rest t A B), row4265 h.agree (rest t A B)⟩, ⟨row4266 h.agree (rest t A B), row4285 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4289 h.agree (rest t A B), row4359 h.agree (rest t A B)⟩, ⟨row4362 h.agree (rest t A B), row4371 h.agree (rest t A B)⟩⟩, ⟨⟨row4485 h.agree (rest t A B), row4487 h.agree (rest t A B)⟩, ⟨row4492 h.agree (rest t A B), row4521 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row4657 h.agree (rest t A B), row4661 h.agree (rest t A B)⟩, ⟨row4662 h.agree (rest t A B), row4681 h.agree (rest t A B)⟩⟩, ⟨⟨row4761 h.agree (rest t A B), row4762 h.agree (rest t A B)⟩, ⟨row4769 h.agree (rest t A B), row4781 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4853 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4854 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4855 h.agree (rest t A B), row4856 h.agree (rest t A B)⟩⟩, ⟨⟨row4863 h.agree (rest t A B), row4864 h.agree (rest t A B)⟩, ⟨row4879 h.agree (rest t A B), row4880 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4945 h.agree (rest t A B), row4946 h.agree (rest t A B)⟩, ⟨row4953 h.agree (rest t A B), row4954 h.agree (rest t A B)⟩⟩, ⟨⟨row4967 h.agree (rest t A B), row5049 h.agree (rest t A B)⟩, ⟨row5050 h.agree (rest t A B), row5059 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5060 h.agree (rest t A B), row5082 h.agree (rest t A B)⟩, ⟨row5139 h.agree (rest t A B), row5140 h.agree (rest t A B)⟩⟩, ⟨⟨row5142 h.agree (rest t A B), row5153 h.agree (rest t A B)⟩, ⟨row5159 h.agree (rest t A B), row5160 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5165 h.agree (rest t A B), row5301 h.agree (rest t A B)⟩, ⟨row5302 h.agree (rest t A B), row5303 h.agree (rest t A B)⟩⟩, ⟨⟨row5304 h.agree (rest t A B), row5311 h.agree (rest t A B)⟩, ⟨row5333 h.agree (rest t A B), row5389 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5390 h.agree (rest t A B), row5391 h.agree (rest t A B)⟩, ⟨row5431 h.agree (rest t A B), row5432 h.agree (rest t A B)⟩⟩, ⟨⟨row5469 h.agree (rest t A B), row5470 h.agree (rest t A B)⟩, ⟨row5475 h.agree (rest t A B), row5476 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5477 h.agree (rest t A B), row5478 h.agree (rest t A B)⟩, ⟨row5481 h.agree (rest t A B), row5482 h.agree (rest t A B)⟩⟩, ⟨⟨row5575 h.agree (rest t A B), row5576 h.agree (rest t A B)⟩, ⟨row5579 h.agree (rest t A B), row5580 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5585 h.agree (rest t A B), row5586 h.agree (rest t A B)⟩, ⟨row5587 h.agree (rest t A B), row5588 h.agree (rest t A B)⟩⟩, ⟨⟨row5595 h.agree (rest t A B), row5607 h.agree (rest t A B)⟩, ⟨row5713 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5714 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5715 h.agree (rest t A B), row5716 h.agree (rest t A B)⟩, ⟨row5718 h.agree (rest t A B), row5801 h.agree (rest t A B)⟩⟩, ⟨⟨row5802 h.agree (rest t A B), row5811 h.agree (rest t A B)⟩, ⟨row5828 h.agree (rest t A B), row5909 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5912 h.agree (rest t A B), row5913 h.agree (rest t A B)⟩, ⟨row5924 h.agree (rest t A B), row6033 h.agree (rest t A B)⟩⟩, ⟨⟨row6034 h.agree (rest t A B), row6041 h.agree (rest t A B)⟩, ⟨row6142 h.agree (rest t A B), row6149 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6150 h.agree (rest t A B), row6225 h.agree (rest t A B)⟩, ⟨row6226 h.agree (rest t A B), row6227 h.agree (rest t A B)⟩⟩, ⟨⟨row6309 h.agree (rest t A B), row6330 h.agree (rest t A B)⟩, ⟨row6339 h.agree (rest t A B), row6342 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6457 h.agree (rest t A B), row6458 h.agree (rest t A B)⟩, ⟨row6553 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6554 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6557 h.agree (rest t A B), row6558 h.agree (rest t A B)⟩, ⟨row6561 h.agree (rest t A B), row6562 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6575 h.agree (rest t A B), row6576 h.agree (rest t A B)⟩, ⟨row6579 h.agree (rest t A B), row6580 h.agree (rest t A B)⟩⟩, ⟨⟨row6583 h.agree (rest t A B), row6584 h.agree (rest t A B)⟩, ⟨row6639 h.agree (rest t A B), row6640 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6641 h.agree (rest t A B), row6642 h.agree (rest t A B)⟩, ⟨row6648 h.agree (rest t A B), row6651 h.agree (rest t A B)⟩⟩, ⟨⟨row6652 h.agree (rest t A B), row6653 h.agree (rest t A B)⟩, ⟨row6654 h.agree (rest t A B), row6655 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6656 h.agree (rest t A B), row6659 h.agree (rest t A B)⟩, ⟨row6660 h.agree (rest t A B), row6663 h.agree (rest t A B)⟩⟩, ⟨⟨row6665 h.agree (rest t A B), row6777 h.agree (rest t A B)⟩, ⟨row6778 h.agree (rest t A B), row6783 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6784 h.agree (rest t A B), row6795 h.agree (rest t A B)⟩, ⟨row6796 h.agree (rest t A B), row6875 h.agree (rest t A B)⟩⟩, ⟨⟨row6876 h.agree (rest t A B), row6879 h.agree (rest t A B)⟩, ⟨row6880 h.agree (rest t A B), row6889 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6890 h.agree (rest t A B), row6891 h.agree (rest t A B)⟩, ⟨row6981 h.agree (rest t A B), row6983 h.agree (rest t A B)⟩⟩, ⟨⟨row6984 h.agree (rest t A B), row6987 h.agree (rest t A B)⟩, ⟨row6988 h.agree (rest t A B), row6989 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6990 h.agree (rest t A B), row6993 h.agree (rest t A B)⟩, ⟨row6994 h.agree (rest t A B), row7065 h.agree (rest t A B)⟩⟩, ⟨⟨row7066 h.agree (rest t A B), row7067 h.agree (rest t A B)⟩, ⟨row7069 h.agree (rest t A B), row7070 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7071 h.agree (rest t A B), row7072 h.agree (rest t A B)⟩, ⟨row7075 h.agree (rest t A B), row7076 h.agree (rest t A B)⟩⟩, ⟨⟨row7077 h.agree (rest t A B), row7081 h.agree (rest t A B)⟩, ⟨row7082 h.agree (rest t A B), row7085 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7093 h.agree (rest t A B), row7187 h.agree (rest t A B)⟩, ⟨row7188 h.agree (rest t A B), row7201 h.agree (rest t A B)⟩⟩, ⟨⟨row7202 h.agree (rest t A B), row7203 h.agree (rest t A B)⟩, ⟨row7247 h.agree (rest t A B), row7301 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7302 h.agree (rest t A B), row7307 h.agree (rest t A B)⟩, ⟨row7308 h.agree (rest t A B), row7309 h.agree (rest t A B)⟩⟩, ⟨⟨row7351 h.agree (rest t A B), row7397 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7398 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7399 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7400 h.agree (rest t A B), row7401 h.agree (rest t A B)⟩, ⟨row7402 h.agree (rest t A B), row7411 h.agree (rest t A B)⟩⟩, ⟨⟨row7509 h.agree (rest t A B), row7510 h.agree (rest t A B)⟩, ⟨row7513 h.agree (rest t A B), row7514 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7607 h.agree (rest t A B), row7608 h.agree (rest t A B)⟩, ⟨row7610 h.agree (rest t A B), row7703 h.agree (rest t A B)⟩⟩, ⟨⟨row7704 h.agree (rest t A B), row7709 h.agree (rest t A B)⟩, ⟨row7710 h.agree (rest t A B), row7805 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7806 h.agree (rest t A B), row7810 h.agree (rest t A B)⟩, ⟨row7812 h.agree (rest t A B), row7816 h.agree (rest t A B)⟩⟩, ⟨⟨row7817 h.agree (rest t A B), row7818 h.agree (rest t A B)⟩, ⟨row7821 h.agree (rest t A B), row7935 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7936 h.agree (rest t A B), row7937 h.agree (rest t A B)⟩, ⟨row7938 h.agree (rest t A B), row8019 h.agree (rest t A B)⟩⟩, ⟨⟨row8020 h.agree (rest t A B), row8029 h.agree (rest t A B)⟩, ⟨row8030 h.agree (rest t A B), row8036 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8135 h.agree (rest t A B), row8136 h.agree (rest t A B)⟩, ⟨row8137 h.agree (rest t A B), row8197 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row8198 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8199 h.agree (rest t A B)⟩, ⟨row8200 h.agree (rest t A B), row8206 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8284 h.agree (rest t A B), row8285 h.agree (rest t A B)⟩, ⟨row8286 h.agree (rest t A B), row8298 h.agree (rest t A B)⟩⟩, ⟨⟨row8308 h.agree (rest t A B), row8411 h.agree (rest t A B)⟩, ⟨row8412 h.agree (rest t A B), row8418 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8430 h.agree (rest t A B), row8519 h.agree (rest t A B)⟩, ⟨row8520 h.agree (rest t A B), row8522 h.agree (rest t A B)⟩⟩, ⟨⟨row8612 h.agree (rest t A B), row8629 h.agree (rest t A B)⟩, ⟨row8630 h.agree (rest t A B), row8675 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8676 h.agree (rest t A B), row8696 h.agree (rest t A B)⟩, ⟨row8704 h.agree (rest t A B), row8814 h.agree (rest t A B)⟩⟩, ⟨⟨row8815 h.agree (rest t A B), row8816 h.agree (rest t A B)⟩, ⟨row8898 h.agree (rest t A B), row8903 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8999 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9000 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9011 h.agree (rest t A B), row9012 h.agree (rest t A B)⟩⟩, ⟨⟨row9091 h.agree (rest t A B), row9097 h.agree (rest t A B)⟩, ⟨row9098 h.agree (rest t A B), row9175 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9176 h.agree (rest t A B), row9183 h.agree (rest t A B)⟩, ⟨row9187 h.agree (rest t A B), row9191 h.agree (rest t A B)⟩⟩, ⟨⟨row9321 h.agree (rest t A B), row9322 h.agree (rest t A B)⟩, ⟨row9413 h.agree (rest t A B), row9414 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9519 h.agree (rest t A B), row9521 h.agree (rest t A B)⟩, ⟨row9523 h.agree (rest t A B), row9524 h.agree (rest t A B)⟩⟩, ⟨⟨row9621 h.agree (rest t A B), row9624 h.agree (rest t A B)⟩, ⟨row9629 h.agree (rest t A B), row9633 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row9775 h.agree (rest t A B), row9776 h.agree (rest t A B)⟩, ⟨row9867 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9868 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row9870 h.agree (rest t A B), row9872 h.agree (rest t A B)⟩, ⟨row9942 h.agree (rest t A B), row9964 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10044 h.agree (rest t A B), row10046 h.agree (rest t A B)⟩, ⟨row10140 h.agree (rest t A B), row10142 h.agree (rest t A B)⟩⟩, ⟨⟨row10242 h.agree (rest t A B), row10318 h.agree (rest t A B)⟩, ⟨row10324 h.agree (rest t A B), row10334 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10456 h.agree (rest t A B), row10468 h.agree (rest t A B)⟩, ⟨row10558 h.agree (rest t A B), row10570 h.agree (rest t A B)⟩⟩, ⟨⟨row10664 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10665 h.agree (rest t A B)⟩, ⟨row10666 h.agree (rest t A B), row10671 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10672 h.agree (rest t A B), row10673 h.agree (rest t A B)⟩, ⟨row10674 h.agree (rest t A B), row10675 h.agree (rest t A B)⟩⟩, ⟨⟨row10676 h.agree (rest t A B), row10749 h.agree (rest t A B)⟩, ⟨row10750 h.agree (rest t A B), row10763 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10764 h.agree (rest t A B), row10765 h.agree (rest t A B)⟩, ⟨row10766 h.agree (rest t A B), row10767 h.agree (rest t A B)⟩⟩, ⟨⟨row10768 h.agree (rest t A B), row10867 h.agree (rest t A B)⟩, ⟨row10868 h.agree (rest t A B), row10869 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10870 h.agree (rest t A B), row10871 h.agree (rest t A B)⟩, ⟨row10872 h.agree (rest t A B), row10891 h.agree (rest t A B)⟩⟩, ⟨⟨row10892 h.agree (rest t A B), row10965 h.agree (rest t A B)⟩, ⟨row10966 h.agree (rest t A B), row10969 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10970 h.agree (rest t A B), row10985 h.agree (rest t A B)⟩, ⟨row10986 h.agree (rest t A B), row10991 h.agree (rest t A B)⟩⟩, ⟨⟨row10992 h.agree (rest t A B), row11065 h.agree (rest t A B)⟩, ⟨row11066 h.agree (rest t A B), row11067 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11068 h.agree (rest t A B), row11069 h.agree (rest t A B)⟩, ⟨row11071 h.agree (rest t A B), row11072 h.agree (rest t A B)⟩⟩, ⟨⟨row11075 h.agree (rest t A B), row11076 h.agree (rest t A B)⟩, ⟨row11086 h.agree (rest t A B), row11107 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row11108 h.agree (rest t A B), row11173 h.agree (rest t A B)⟩, ⟨row11174 h.agree (rest t A B), row11177 h.agree (rest t A B)⟩⟩, ⟨⟨row11178 h.agree (rest t A B), row11180 h.agree (rest t A B)⟩, ⟨row11181 h.agree (rest t A B), row11182 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11189 h.agree (rest t A B), row11193 h.agree (rest t A B)⟩, ⟨row11194 h.agree (rest t A B), row11197 h.agree (rest t A B)⟩⟩, ⟨⟨row11201 h.agree (rest t A B), row11202 h.agree (rest t A B)⟩, ⟨row11213 h.agree (rest t A B), row11217 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11331 h.agree (rest t A B), row11332 h.agree (rest t A B)⟩, ⟨row11339 h.agree (rest t A B), row11340 h.agree (rest t A B)⟩⟩, ⟨⟨row11341 h.agree (rest t A B), row11342 h.agree (rest t A B)⟩, ⟨row11378 h.agree (rest t A B), row11395 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11396 h.agree (rest t A B), row11439 h.agree (rest t A B)⟩, ⟨row11440 h.agree (rest t A B), row11445 h.agree (rest t A B)⟩⟩, ⟨⟨row11446 h.agree (rest t A B), row11453 h.agree (rest t A B)⟩, ⟨row11539 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11540 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11543 h.agree (rest t A B), row11546 h.agree (rest t A B)⟩, ⟨row11642 h.agree (rest t A B), row11645 h.agree (rest t A B)⟩⟩, ⟨⟨row11705 h.agree (rest t A B), row11706 h.agree (rest t A B)⟩, ⟨row11797 h.agree (rest t A B), row11798 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11921 h.agree (rest t A B), row11922 h.agree (rest t A B)⟩, ⟨row12023 h.agree (rest t A B), row12024 h.agree (rest t A B)⟩⟩, ⟨⟨row12125 h.agree (rest t A B), row12134 h.agree (rest t A B)⟩, ⟨row12222 h.agree (rest t A B), row12230 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12261 h.agree (rest t A B), row12379 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12380 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12381 h.agree (rest t A B)⟩⟩, ⟨⟨row12382 h.agree (rest t A B), row12447 h.agree (rest t A B)⟩, ⟨row12451 h.agree (rest t A B), row12452 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12539 h.agree (rest t A B), row12540 h.agree (rest t A B)⟩, ⟨row12641 h.agree (rest t A B), row12642 h.agree (rest t A B)⟩⟩, ⟨⟨row12737 h.agree (rest t A B), row12738 h.agree (rest t A B)⟩, ⟨row12835 h.agree (rest t A B), row12836 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row12946 h.agree (rest t A B), row12953 h.agree (rest t A B)⟩, ⟨row12977 h.agree (rest t A B), row13079 h.agree (rest t A B)⟩⟩, ⟨⟨row13081 h.agree (rest t A B), row13082 h.agree (rest t A B)⟩, ⟨row13163 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13164 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row13165 h.agree (rest t A B), row13166 h.agree (rest t A B)⟩, ⟨row13168 h.agree (rest t A B), row13255 h.agree (rest t A B)⟩⟩, ⟨⟨row13257 h.agree (rest t A B), row13263 h.agree (rest t A B)⟩, ⟨row13264 h.agree (rest t A B), row13268 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13275 h.agree (rest t A B), row13283 h.agree (rest t A B)⟩, ⟨row13407 h.agree (rest t A B), row13409 h.agree (rest t A B)⟩⟩, ⟨⟨row13410 h.agree (rest t A B), row13455 h.agree (rest t A B)⟩, ⟨row13503 h.agree (rest t A B), row13504 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13507 h.agree (rest t A B), row13613 h.agree (rest t A B)⟩, ⟨row13614 h.agree (rest t A B), row13699 h.agree (rest t A B)⟩⟩, ⟨⟨row13729 h.agree (rest t A B), row13730 h.agree (rest t A B)⟩, ⟨row13835 h.agree (rest t A B), row13841 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13842 h.agree (rest t A B), row13845 h.agree (rest t A B)⟩, ⟨row13846 h.agree (rest t A B), row13853 h.agree (rest t A B)⟩⟩, ⟨⟨row13854 h.agree (rest t A B), row13927 h.agree (rest t A B)⟩, ⟨row13928 h.agree (rest t A B), row13929 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13995 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13996 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14004 h.agree (rest t A B), row14080 h.agree (rest t A B)⟩⟩, ⟨⟨row14082 h.agree (rest t A B), row14158 h.agree (rest t A B)⟩, ⟨row14252 h.agree (rest t A B), row14358 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14362 h.agree (rest t A B), row14452 h.agree (rest t A B)⟩, ⟨row14454 h.agree (rest t A B), row14466 h.agree (rest t A B)⟩⟩, ⟨⟨row14598 h.agree (rest t A B), row14712 h.agree (rest t A B)⟩, ⟨row14810 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14829 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14830 h.agree (rest t A B), row14913 h.agree (rest t A B)⟩, ⟨row14914 h.agree (rest t A B), row14977 h.agree (rest t A B)⟩⟩, ⟨⟨row14978 h.agree (rest t A B), row15073 h.agree (rest t A B)⟩, ⟨row15074 h.agree (rest t A B), row15076 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15077 h.agree (rest t A B), row15167 h.agree (rest t A B)⟩, ⟨row15170 h.agree (rest t A B), row15181 h.agree (rest t A B)⟩⟩, ⟨⟨row15182 h.agree (rest t A B), row15199 h.agree (rest t A B)⟩, ⟨row15201 h.agree (rest t A B), row15301 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15302 h.agree (rest t A B), row15311 h.agree (rest t A B)⟩, ⟨row15313 h.agree (rest t A B), row15397 h.agree (rest t A B)⟩⟩, ⟨⟨row15398 h.agree (rest t A B), row15407 h.agree (rest t A B)⟩, ⟨row15413 h.agree (rest t A B), row15414 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15525 h.agree (rest t A B), row15526 h.agree (rest t A B)⟩, ⟨row15601 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15602 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row15603 h.agree (rest t A B), row15604 h.agree (rest t A B)⟩, ⟨row15617 h.agree (rest t A B), row15618 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15690 h.agree (rest t A B), row15695 h.agree (rest t A B)⟩, ⟨row15696 h.agree (rest t A B), row15783 h.agree (rest t A B)⟩⟩, ⟨⟨row15784 h.agree (rest t A B), row15789 h.agree (rest t A B)⟩, ⟨row15794 h.agree (rest t A B), row15884 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15885 h.agree (rest t A B), row15891 h.agree (rest t A B)⟩, ⟨row15892 h.agree (rest t A B), row15911 h.agree (rest t A B)⟩⟩, ⟨⟨row15922 h.agree (rest t A B), row16025 h.agree (rest t A B)⟩, ⟨row16026 h.agree (rest t A B), row16032 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16035 h.agree (rest t A B), row16040 h.agree (rest t A B)⟩, ⟨row16113 h.agree (rest t A B), row16114 h.agree (rest t A B)⟩⟩, ⟨⟨row16116 h.agree (rest t A B), row16218 h.agree (rest t A B)⟩, ⟨row16229 h.agree (rest t A B), row16230 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16331 h.agree (rest t A B), row16332 h.agree (rest t A B)⟩, ⟨row16352 h.agree (rest t A B), row16355 h.agree (rest t A B)⟩⟩, ⟨⟨row16356 h.agree (rest t A B), row16455 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16456 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18021 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18022 h.agree (rest t A B), row18081 h.agree (rest t A B)⟩, ⟨row18082 h.agree (rest t A B), row18102 h.agree (rest t A B)⟩⟩, ⟨⟨row18105 h.agree (rest t A B), row18106 h.agree (rest t A B)⟩, ⟨row18203 h.agree (rest t A B), row18204 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row18213 h.agree (rest t A B), row18283 h.agree (rest t A B)⟩, ⟨row18284 h.agree (rest t A B), row18383 h.agree (rest t A B)⟩⟩, ⟨⟨row18384 h.agree (rest t A B), row18466 h.agree (rest t A B)⟩, ⟨row18473 h.agree (rest t A B), row18485 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18486 h.agree (rest t A B), row18490 h.agree (rest t A B)⟩, ⟨row18503 h.agree (rest t A B), row18609 h.agree (rest t A B)⟩⟩, ⟨⟨row18610 h.agree (rest t A B), row18703 h.agree (rest t A B)⟩, ⟨row18704 h.agree (rest t A B), row18710 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18715 h.agree (rest t A B), row18783 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18784 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18785 h.agree (rest t A B)⟩⟩, ⟨⟨row18786 h.agree (rest t A B), row18787 h.agree (rest t A B)⟩, ⟨row18788 h.agree (rest t A B), row18861 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18862 h.agree (rest t A B), row18865 h.agree (rest t A B)⟩, ⟨row18866 h.agree (rest t A B), row18881 h.agree (rest t A B)⟩⟩, ⟨⟨row18882 h.agree (rest t A B), row18959 h.agree (rest t A B)⟩, ⟨row18960 h.agree (rest t A B), row18965 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18968 h.agree (rest t A B), row19047 h.agree (rest t A B)⟩, ⟨row19048 h.agree (rest t A B), row19058 h.agree (rest t A B)⟩⟩, ⟨⟨row19059 h.agree (rest t A B), row19151 h.agree (rest t A B)⟩, ⟨row19152 h.agree (rest t A B), row19157 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19175 h.agree (rest t A B), row19176 h.agree (rest t A B)⟩, ⟨row19202 h.agree (rest t A B), row19253 h.agree (rest t A B)⟩⟩, ⟨⟨row19255 h.agree (rest t A B), row19256 h.agree (rest t A B)⟩, ⟨row19264 h.agree (rest t A B), row19276 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19386 h.agree (rest t A B), row19387 h.agree (rest t A B)⟩, ⟨row19392 h.agree (rest t A B), row19393 h.agree (rest t A B)⟩⟩, ⟨⟨row19395 h.agree (rest t A B), row19396 h.agree (rest t A B)⟩, ⟨row19432 h.agree (rest t A B), row19483 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19484 h.agree (rest t A B), row19486 h.agree (rest t A B)⟩, ⟨row19487 h.agree (rest t A B), row19494 h.agree (rest t A B)⟩⟩, ⟨⟨row19514 h.agree (rest t A B), row19581 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19582 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19589 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row19590 h.agree (rest t A B), row19591 h.agree (rest t A B)⟩, ⟨row19592 h.agree (rest t A B), row19663 h.agree (rest t A B)⟩⟩, ⟨⟨row19664 h.agree (rest t A B), row19667 h.agree (rest t A B)⟩, ⟨row19668 h.agree (rest t A B), row19669 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19751 h.agree (rest t A B), row19762 h.agree (rest t A B)⟩, ⟨row19765 h.agree (rest t A B), row19766 h.agree (rest t A B)⟩⟩, ⟨⟨row19853 h.agree (rest t A B), row19855 h.agree (rest t A B)⟩, ⟨row19856 h.agree (rest t A B), row19939 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19940 h.agree (rest t A B), row19942 h.agree (rest t A B)⟩, ⟨row19943 h.agree (rest t A B), row19959 h.agree (rest t A B)⟩⟩, ⟨⟨row20053 h.agree (rest t A B), row20054 h.agree (rest t A B)⟩, ⟨row20059 h.agree (rest t A B), row20063 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20159 h.agree (rest t A B), row20169 h.agree (rest t A B)⟩, ⟨row20170 h.agree (rest t A B), row20187 h.agree (rest t A B)⟩⟩, ⟨⟨row20188 h.agree (rest t A B), row20189 h.agree (rest t A B)⟩, ⟨row20275 h.agree (rest t A B), row20279 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20280 h.agree (rest t A B), row20359 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20360 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21887 h.agree (rest t A B)⟩⟩, ⟨⟨row21888 h.agree (rest t A B), row21965 h.agree (rest t A B)⟩, ⟨row21966 h.agree (rest t A B), row22051 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22052 h.agree (rest t A B), row22130 h.agree (rest t A B)⟩, ⟨row22133 h.agree (rest t A B), row22249 h.agree (rest t A B)⟩⟩, ⟨⟨row22252 h.agree (rest t A B), row22337 h.agree (rest t A B)⟩, ⟨row22350 h.agree (rest t A B), row22450 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22457 h.agree (rest t A B), row22541 h.agree (rest t A B)⟩, ⟨row22550 h.agree (rest t A B), row22631 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row22632 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22640 h.agree (rest t A B)⟩, ⟨row22712 h.agree (rest t A B), row22808 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22878 h.agree (rest t A B), row22964 h.agree (rest t A B)⟩, ⟨row23096 h.agree (rest t A B), row23098 h.agree (rest t A B)⟩⟩, ⟨⟨row23188 h.agree (rest t A B), row23276 h.agree (rest t A B)⟩, ⟨row23370 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23371 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row23372 h.agree (rest t A B), row23377 h.agree (rest t A B)⟩, ⟨row23378 h.agree (rest t A B), row23441 h.agree (rest t A B)⟩⟩, ⟨⟨row23442 h.agree (rest t A B), row23444 h.agree (rest t A B)⟩, ⟨row23445 h.agree (rest t A B), row23446 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23447 h.agree (rest t A B), row23448 h.agree (rest t A B)⟩, ⟨row23451 h.agree (rest t A B), row23452 h.agree (rest t A B)⟩⟩, ⟨⟨row23455 h.agree (rest t A B), row23461 h.agree (rest t A B)⟩, ⟨row23465 h.agree (rest t A B), row23535 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23536 h.agree (rest t A B), row23547 h.agree (rest t A B)⟩, ⟨row23552 h.agree (rest t A B), row23629 h.agree (rest t A B)⟩⟩, ⟨⟨row23630 h.agree (rest t A B), row23631 h.agree (rest t A B)⟩, ⟨row23632 h.agree (rest t A B), row23637 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23641 h.agree (rest t A B), row23645 h.agree (rest t A B)⟩, ⟨row23646 h.agree (rest t A B), row23753 h.agree (rest t A B)⟩⟩, ⟨⟨row23754 h.agree (rest t A B), row23757 h.agree (rest t A B)⟩, ⟨row23758 h.agree (rest t A B), row23772 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row23773 h.agree (rest t A B), row23843 h.agree (rest t A B)⟩, ⟨row23844 h.agree (rest t A B), row23859 h.agree (rest t A B)⟩⟩, ⟨⟨row23860 h.agree (rest t A B), row23956 h.agree (rest t A B)⟩, ⟨row23957 h.agree (rest t A B), row23958 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23959 h.agree (rest t A B), row23961 h.agree (rest t A B)⟩, ⟨row23962 h.agree (rest t A B), row23965 h.agree (rest t A B)⟩⟩, ⟨⟨row23966 h.agree (rest t A B), row24041 h.agree (rest t A B)⟩, ⟨row24042 h.agree (rest t A B), row24053 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24054 h.agree (rest t A B), row24058 h.agree (rest t A B)⟩, ⟨row24151 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24152 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row24160 h.agree (rest t A B), row24161 h.agree (rest t A B)⟩, ⟨row24162 h.agree (rest t A B), row24231 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24232 h.agree (rest t A B), row24233 h.agree (rest t A B)⟩, ⟨row24234 h.agree (rest t A B), row24317 h.agree (rest t A B)⟩⟩, ⟨⟨row24334 h.agree (rest t A B), row24337 h.agree (rest t A B)⟩, ⟨row24338 h.agree (rest t A B), row24423 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row24424 h.agree (rest t A B), row24428 h.agree (rest t A B)⟩, ⟨row24434 h.agree (rest t A B), row24520 h.agree (rest t A B)⟩⟩, ⟨⟨row24521 h.agree (rest t A B), row24522 h.agree (rest t A B)⟩, ⟨row24531 h.agree (rest t A B), row24540 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24542 h.agree (rest t A B), row24611 h.agree (rest t A B)⟩, ⟨row24612 h.agree (rest t A B), row24613 h.agree (rest t A B)⟩⟩, ⟨⟨row24614 h.agree (rest t A B), row24699 h.agree (rest t A B)⟩, ⟨row24700 h.agree (rest t A B), row24701 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24704 h.agree (rest t A B), row24709 h.agree (rest t A B)⟩, ⟨row24710 h.agree (rest t A B), row24713 h.agree (rest t A B)⟩⟩, ⟨⟨row24714 h.agree (rest t A B), row24724 h.agree (rest t A B)⟩, ⟨row24800 h.agree (rest t A B), row24809 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24810 h.agree (rest t A B), row24815 h.agree (rest t A B)⟩, ⟨row24816 h.agree (rest t A B), row24897 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row24898 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c25627 h⟩, ⟨c25643 h, c25644⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25646, c25650⟩, ⟨c25658 h, c25659 h⟩⟩, ⟨⟨c25661, c25663⟩, ⟨c25669, c25671⟩⟩⟩, ⟨⟨⟨c25673, c25689 h⟩, ⟨c25690 h, c25691⟩⟩, ⟨⟨c25692, c25694⟩, ⟨c25696, c25700⟩⟩⟩⟩, ⟨⟨⟨⟨c25701 h, c25702⟩, ⟨c25704, c25705 h⟩⟩, ⟨⟨c25706, c25707⟩, ⟨c25708, c25711⟩⟩⟩, ⟨⟨⟨c25712, c25716 h⟩, ⟨c25718 h, c25719⟩⟩, ⟨⟨c25720 h, c25721 h⟩, ⟨c25722, c25723⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c25727, c25731⟩, ⟨c25732 h, c25733⟩⟩, ⟨⟨c25734 h, c25735⟩, ⟨c25736 h, c25738⟩⟩⟩, ⟨⟨⟨c25742, c25746⟩, ⟨c25748, c25750⟩⟩, ⟨⟨c25759 h, c25760 h⟩, ⟨c25761, c25762⟩⟩⟩⟩, ⟨⟨⟨⟨c25763, c25766⟩, ⟨c25767, c25775 h⟩⟩, ⟨⟨c25777, c25781⟩, ⟨c25785, c25787⟩⟩⟩, ⟨⟨⟨c25789, c25790 h⟩, ⟨c25791 h, c25792⟩⟩, ⟨⟨c25806 h, c25808⟩, ⟨c25812, c25816⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25818, c25820⟩, ⟨c25821 h, c25823 h⟩⟩, ⟨⟨c25825 h, c25826 h⟩, ⟨c25827, c25828⟩⟩⟩, ⟨⟨⟨c25829, c25832⟩, ⟨c25833, c25841 h⟩⟩, ⟨⟨c25842, c25843⟩, ⟨c25844, c25845⟩⟩⟩⟩, ⟨⟨⟨⟨c25846, c25847⟩, ⟨c25848, c25849⟩⟩, ⟨⟨c25851, c25853⟩, ⟨c25855, c25856 h⟩⟩⟩, ⟨⟨⟨c25857 h, c25859⟩, ⟨c25863, c25868 h⟩⟩, ⟨⟨c25870 h, c25871⟩, ⟨c25872 h, c25874⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c25875, c25876⟩, ⟨c25878, c25879⟩⟩, ⟨⟨c25880, c25882⟩, ⟨c25883 h, c25884⟩⟩⟩, ⟨⟨⟨c25885 h, c25886⟩, ⟨c25895 h, c25896 h⟩⟩, ⟨⟨c25897 h, c25898 h⟩, ⟨c25903, c25904⟩⟩⟩⟩, ⟨⟨⟨⟨c25907 h, c25910 h⟩, ⟨c25912, c25919⟩⟩, ⟨⟨c25926, c25930⟩, ⟨c25932, c25934⟩⟩⟩, ⟨⟨⟨c25936, c25940⟩, ⟨c25942, c25944⟩⟩, ⟨⟨c25947 h, c25948 h⟩, ⟨c25949 h, c25950⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25951, c25954 h⟩, ⟨c25957 h, c25959⟩⟩, ⟨⟨c25966, c25973⟩, ⟨c25977, c25979⟩⟩⟩, ⟨⟨⟨c25983, c25987⟩, ⟨c25991, c25994 h⟩⟩, ⟨⟨c25996 h, c25998⟩, ⟨c26000, c26005⟩⟩⟩⟩, ⟨⟨⟨⟨c26006, c26008⟩, ⟨c26012 h, c26015 h⟩⟩, ⟨⟨c26017, c26024⟩, ⟨c26032, c26034⟩⟩⟩, ⟨⟨⟨c26036, c26042 h⟩, ⟨c26045, c26049⟩⟩, ⟨⟨c26052, c26053⟩, ⟨c26056 h, c26059 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26061, c26068⟩, ⟨c26075, c26079⟩⟩, ⟨⟨c26080, c26081⟩, ⟨c26085, c26088 h⟩⟩⟩, ⟨⟨⟨c26089 h, c26090 h⟩, ⟨c26185 h, c26186 h⟩⟩, ⟨⟨c26187 h, c26188 h⟩, ⟨c26189 h, c26190 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26191, c26192⟩, ⟨c26194, c26196⟩⟩, ⟨⟨c26199 h, c26200 h⟩, ⟨c26201 h, c26202⟩⟩⟩, ⟨⟨⟨c26203, c26205⟩, ⟨c26207, c26210 h⟩⟩, ⟨⟨c26211 h, c26212 h⟩, ⟨c26261, c26269⟩⟩⟩⟩⟩, ⟨c26276, c26306 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39597
