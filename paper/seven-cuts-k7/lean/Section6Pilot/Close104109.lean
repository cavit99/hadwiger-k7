import Section6Pilot.Attach104109
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch12
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104109
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104109 Attach104109 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 669 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩
  | 672 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩
  | 675 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩
  | 676 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1
  | 677 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3
  | 678 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩
  | 679 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 5
  | 680 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 6
  | 681 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,4⟩
  | 682 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,4⟩ 0
  | 683 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,4⟩ 2
  | 684 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,0,2⟩
  | 685 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 4
  | 686 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 6
  | 687 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩
  | 690 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,0,2⟩
  | 693 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩
  | 694 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1
  | 695 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5
  | 696 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩
  | 697 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 3
  | 698 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 6
  | 699 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩
  | 700 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1
  | 701 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5
  | 702 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩
  | 705 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩
  | 708 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,4⟩
  | 711 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,4,6,2⟩
  | 712 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 0
  | 713 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 4
  | 714 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩
  | 717 => endFull t A B {0,2,4} {1,3,5} 6 1
  | 718 => endC1 t B {0,2,4} {1,3,5} 6 1
  | 719 => endC2 t A B {0,2,4} {1,3,5} 6 1 0
  | 720 => endC2 t A B {0,2,4} {1,3,5} 6 1 2
  | 721 => endC2 t A B {0,2,4} {1,3,5} 6 1 4
  | 722 => False
  | 723 => endC3b t A B {0,2,4} {1,3,5} 6 1
  | 724 => ordFull t A {0,2,4} {1,3,5} 6 3
  | 725 => ordFull t A {0,2,4} {1,3,5} 6 5
  | 726 => endFull t B A {0,2,4} {1,3,5} 6 1
  | 733 => ordFull t B {0,2,4} {1,3,5} 6 3
  | 734 => ordFull t B {0,2,4} {1,3,5} 6 5
  | 735 => endFull t A B {1,3,5} {0,2,4} 6 0
  | 742 => ordFull t A {1,3,5} {0,2,4} 6 2
  | 743 => ordFull t A {1,3,5} {0,2,4} 6 4
  | 744 => endFull t B A {1,3,5} {0,2,4} 6 0
  | 745 => endC1 t A {1,3,5} {0,2,4} 6 0
  | 746 => endC2 t B A {1,3,5} {0,2,4} 6 0 1
  | 747 => endC2 t B A {1,3,5} {0,2,4} 6 0 3
  | 748 => endC2 t B A {1,3,5} {0,2,4} 6 0 5
  | 749 => False
  | 750 => endC3b t B A {1,3,5} {0,2,4} 6 0
  | 751 => ordFull t B {1,3,5} {0,2,4} 6 2
  | 752 => ordFull t B {1,3,5} {0,2,4} 6 4
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104109.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104109.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104109.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104109.val Selector.valuation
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

private theorem aux669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 669 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,6,5⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 669 (by decide)]
  rfl

private theorem aux672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 672 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,3⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 672 (by decide)]
  rfl

private theorem aux675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 675 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,3,6,5⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 675 (by decide)]
  rfl

private theorem aux676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 676 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 1 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 676 (by decide)]
  rfl

private theorem aux677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 677 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,3,6,5⟩ 3 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 677 (by decide)]
  rfl

private theorem aux678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 678 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,3⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 678 (by decide)]
  rfl

private theorem aux679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 679 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 5 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 679 (by decide)]
  rfl

private theorem aux680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 680 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,5,1,3⟩ 6 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 680 (by decide)]
  rfl

private theorem aux681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 681 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,4⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 681 (by decide)]
  rfl

private theorem aux682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 682 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,4⟩ 0 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 682 (by decide)]
  rfl

private theorem aux683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 683 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,4⟩ 2 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 683 (by decide)]
  rfl

private theorem aux684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 684 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,0,2⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 684 (by decide)]
  rfl

private theorem aux685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 685 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 4 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 685 (by decide)]
  rfl

private theorem aux686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 686 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,0,2⟩ 6 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 686 (by decide)]
  rfl

private theorem aux687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 687 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,4⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 687 (by decide)]
  rfl

private theorem aux690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 690 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,0,2⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 690 (by decide)]
  rfl

private theorem aux693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 693 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,3⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 693 (by decide)]
  rfl

private theorem aux694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 694 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 694 (by decide)]
  rfl

private theorem aux695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 695 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 695 (by decide)]
  rfl

private theorem aux696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 696 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,1,5⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 696 (by decide)]
  rfl

private theorem aux697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 697 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 3 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 697 (by decide)]
  rfl

private theorem aux698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 698 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,3,1,5⟩ 6 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 698 (by decide)]
  rfl

private theorem aux699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 699 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,3⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 700 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 1 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 700 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,3⟩ 5 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,1,5⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,4,6,2⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,4⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,4,6,2⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 712 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 0 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 712 (by decide)]
  rfl

private theorem aux713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 713 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,4,6,2⟩ 4 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 713 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,4⟩ := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ endFull t A B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 718 ↔ endC1 t B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 718 (by decide)]
  rfl

private theorem aux719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 719 ↔ endC2 t A B {0,2,4} {1,3,5} 6 1 0 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 719 (by decide)]
  rfl

private theorem aux720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 720 ↔ endC2 t A B {0,2,4} {1,3,5} 6 1 2 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 720 (by decide)]
  rfl

private theorem aux721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 721 ↔ endC2 t A B {0,2,4} {1,3,5} 6 1 4 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 721 (by decide)]
  rfl

private theorem aux722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 722 ↔ False := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 722 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ endC3b t A B {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 724 ↔ ordFull t A {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 724 (by decide)]
  rfl

private theorem aux725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 725 ↔ ordFull t A {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 725 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ endFull t B A {0,2,4} {1,3,5} 6 1 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 733 ↔ ordFull t B {0,2,4} {1,3,5} 6 3 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 733 (by decide)]
  rfl

private theorem aux734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 734 ↔ ordFull t B {0,2,4} {1,3,5} 6 5 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 734 (by decide)]
  rfl

private theorem aux735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 735 ↔ endFull t A B {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 735 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ ordFull t A {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ ordFull t A {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ endFull t B A {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ endC1 t A {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ endC2 t B A {1,3,5} {0,2,4} 6 0 1 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ endC2 t B A {1,3,5} {0,2,4} 6 0 3 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 748 ↔ endC2 t B A {1,3,5} {0,2,4} 6 0 5 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 748 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ False := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ endC3b t B A {1,3,5} {0,2,4} 6 0 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ ordFull t B {1,3,5} {0,2,4} 6 2 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ ordFull t B {1,3,5} {0,2,4} 6 4 := by
  unfold v Attach104109.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem c341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 147 → ¬ v t A B 153 → ¬ v t A B 159 → ¬ v t A B 149 → ¬ v t A B 157 → ¬ v t A B 36 → ¬ v t A B 61 → False := by
  intro hp
  have hm : ps[60] ∈ family G t B := (Membership.right 60 (by decide)).mp hp
  have hsub : ∀ s ∈ ([34, 84] : List Nat), Joint.decode s ∈ ps[60] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[60] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([34, 84] : List Nat), s ∈ raw[60] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 60 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[60].card = raw[60].length := by
    have hok := matched.2 60 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([34, 84] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[60].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := ps.length) (offY := 0) h.agree checked matched h.crit
    h.flip.sep h.flip.cut h.flip.ha h.flip.hb outB outA (by decide) (by decide) hm [34, 84] hsub hbud [153, 159, 149, 157, 36, 61]
    (by decide +kernel) (by decide +kernel)

private theorem c21686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 2 → ¬ v t A B 16 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 2 → ¬ v t A B 16 → ¬ v t A B 1 → ¬ v t A B 669 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux669.mpr h3)

private theorem c21688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat false 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c21693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c21702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 13 → ¬ v t A B 672 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux672.mpr h3)

private theorem c21704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 2, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c21717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 88 → ¬ v t A B 102 → ¬ v t A B 89 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 88 → ¬ v t A B 102 → ¬ v t A B 87 → ¬ v t A B 675 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,6,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux675.mpr h3)

private theorem c21719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.paint ⟨1,3,6,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat true 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨1,3,6,5⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c21724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨1,3,6,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c21728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux676.mp p).1)

private theorem c21729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 676 → ¬ v t A B 1 → ¬ v t A B 11 → ¬ v t A B 12 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 34) (fun q => TradeIndex.armTest ⟨1,3,6,5⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 11, 12] (by decide +kernel) (aux676.mp p).2

private theorem c21730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.armFace ⟨1,3,6,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux677.mp p).1)

private theorem c21731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 677 → ¬ v t A B 1 → ¬ v t A B 13 → ¬ v t A B 14 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 40) (fun q => TradeIndex.armTest ⟨1,3,6,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 13, 14] (by decide +kernel) (aux677.mp p).2

private theorem c21732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 676 → ¬ v t A B 677 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux675.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,3,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux676.mpr hp)
  · exact n1 (aux677.mpr hq)

private theorem c21733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 88 → ¬ v t A B 89 → ¬ v t A B 99 → ¬ v t A B 678 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face ⟨6,5,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux678.mpr h3)

private theorem c21734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 3, 2, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 1, 0, 3, 3] (TradeIndex.paint ⟨6,5,1,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c21743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 679 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.armFace ⟨6,5,1,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux679.mp p).1)

private theorem c21744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 679 → ¬ v t A B 1 → ¬ v t A B 13 → ¬ v t A B 14 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 40) (fun q => TradeIndex.armTest ⟨6,5,1,3⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 13, 14] (by decide +kernel) (aux679.mp p).2

private theorem c21745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 680 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨6,5,1,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux680.mp p).1)

private theorem c21746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 680 → ¬ v t A B 11 → ¬ v t A B 13 → ¬ v t A B 15 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 21 72) (fun q => TradeIndex.armTest ⟨6,5,1,3⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [11, 13, 15] (by decide +kernel) (aux680.mp p).2

private theorem c21747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 679 → ¬ v t A B 680 → ¬ v t A B 13 → False := by
  intro p n0 n1 nb
  rcases (aux678.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,5,1,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux680.mpr hp)
  · exact n0 (aux679.mpr hq)

private theorem c21748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 4 → ¬ v t A B 42 → ¬ v t A B 5 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 41 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 4 → ¬ v t A B 42 → ¬ v t A B 1 → ¬ v t A B 681 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 41 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux681.mpr h3)

private theorem c21750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 5 → False := by
  intro p deny
  exact deny ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨0,2,6,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat false 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c21755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨0,2,6,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux682.mp p).1)

private theorem c21761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 683 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.armFace ⟨0,2,6,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux683.mp p).1)

private theorem c21763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 682 → ¬ v t A B 683 → ¬ v t A B 87 → False := by
  intro p n0 n1 nb
  rcases (aux681.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux682.mpr hp)
  · exact n1 (aux683.mpr hq)

private theorem c21764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 4 → ¬ v t A B 5 → ¬ v t A B 36 → ¬ v t A B 684 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,0,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face ⟨6,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 35 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux684.mpr h3)

private theorem c21766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 3, 4, 3, 4] (TradeIndex.paint ⟨6,4,0,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 3, 4, 1, 4] (TradeIndex.paint ⟨6,4,0,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 685 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.armFace ⟨6,4,0,2⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux685.mp p).1)

private theorem c21776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨6,4,0,2⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux686.mp p).1)

private theorem c21778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 685 → ¬ v t A B 686 → ¬ v t A B 122 → False := by
  intro p n0 n1 nb
  rcases (aux684.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 35 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux686.mpr hp)
  · exact n0 (aux685.mpr hq)

private theorem c21779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 90 → ¬ v t A B 128 → ¬ v t A B 91 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 41 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 90 → ¬ v t A B 128 → ¬ v t A B 87 → ¬ v t A B 687 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 41 [0, 1, 2, 1, 3, 1, 3] (TradeIndex.face ⟨0,2,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,2,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux687.mpr h3)

private theorem c21783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat true 9 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨0,2,6,4⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c21795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 90 → ¬ v t A B 91 → ¬ v t A B 122 → ¬ v t A B 690 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,0,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.face ⟨6,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 35 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,4,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux690.mpr h3)

private theorem c21797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 163 → False := by
  intro p deny
  exact deny ((litPat true 76 [0, 1, 2, 3, 4, 3, 4] (TradeIndex.paint ⟨6,4,0,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 2, 3, 4, 1, 4] (TradeIndex.paint ⟨6,4,0,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,0,2⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c21818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 11 → ¬ v t A B 15 → ¬ v t A B 12 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 11 → ¬ v t A B 15 → ¬ v t A B 1 → ¬ v t A B 693 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux693.mpr h3)

private theorem c21820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 3, 2, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 2, 3, 0, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c21824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 11 → False := by
  intro p deny
  exact deny ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.paint ⟨1,5,6,3⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c21825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat false 61 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c21827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat false 17 [0, 1, 0, 2, 3, 1, 2] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c21829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 694 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux694.mp p).1)

private theorem c21831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux695.mp p).1)

private theorem c21833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 694 → ¬ v t A B 695 → ¬ v t A B 87 → False := by
  intro p n0 n1 nb
  rcases (aux693.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux694.mpr hp)
  · exact n1 (aux695.mpr hq)

private theorem c21834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 11 → ¬ v t A B 12 → ¬ v t A B 13 → ¬ v t A B 696 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux696.mpr h3)

private theorem c21836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat false 61 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c21844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 697 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux697.mp p).1)

private theorem c21846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 698 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨6,3,1,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux698.mp p).1)

private theorem c21848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 697 → ¬ v t A B 698 → ¬ v t A B 99 → False := by
  intro p n0 n1 nb
  rcases (aux696.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux698.mpr hp)
  · exact n0 (aux697.mpr hq)

private theorem c21849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 97 → ¬ v t A B 101 → ¬ v t A B 98 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 97 → ¬ v t A B 101 → ¬ v t A B 87 → ¬ v t A B 699 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux699.mpr h3)

private theorem c21851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 149 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 2, 3, 2, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 2, 3, 0, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c21856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨1,5,6,3⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 17 [0, 1, 0, 2, 3, 1, 2] (TradeIndex.paint ⟨1,5,6,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c21860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux700.mp p).1)

private theorem c21862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.armFace ⟨1,5,6,3⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux701.mp p).1)

private theorem c21864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 700 → ¬ v t A B 701 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux699.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨1,5,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux700.mpr hp)
  · exact n1 (aux701.mpr hq)

private theorem c21865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 97 → ¬ v t A B 98 → ¬ v t A B 99 → ¬ v t A B 702 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,1,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 0, 1, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 11 [0, 1, 0, 2, 0, 1, 3] (TradeIndex.face ⟨6,3,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 1, 0, 2, 0, 2, 2] (TradeIndex.face ⟨6,3,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux702.mpr h3)

private theorem c21866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 14 [0, 1, 0, 2, 0, 3, 2] (TradeIndex.paint ⟨6,3,1,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 154 → False := by
  intro p deny
  exact deny ((litPat true 67 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 2, 3, 2, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 3, 0, 1, 3] (TradeIndex.paint ⟨6,3,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c21880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 31 → ¬ v t A B 41 → ¬ v t A B 32 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide)
    ((litPat false 30 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 40 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 31 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 31 → ¬ v t A B 41 → ¬ v t A B 1 → ¬ v t A B 705 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,4,6,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 40 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux705.mpr h3)

private theorem c21882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.paint ⟨0,4,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 2, 3, 0, 1, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 31 → ¬ v t A B 32 → ¬ v t A B 36 → ¬ v t A B 708 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 31 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face ⟨6,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 35 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux708.mpr h3)

private theorem c21898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat false 70 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 2, 3, 0, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c21904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c21911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 117 → ¬ v t A B 127 → ¬ v t A B 118 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 30 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 40 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 31 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 117 → ¬ v t A B 127 → ¬ v t A B 87 → ¬ v t A B 711 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,4,6,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 40 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux711.mpr h3)

private theorem c21913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.paint ⟨0,4,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 3, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 2, 3, 0, 1, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨0,4,6,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c21918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨0,4,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨0,4,6,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c21922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 2, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,4,6,2⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux712.mp p).1)

private theorem c21924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat true 4 [0, 1, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨0,4,6,2⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux713.mp p).1)

private theorem c21926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 712 → ¬ v t A B 713 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux711.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux712.mpr hp)
  · exact n1 (aux713.mpr hq)

private theorem c21927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 117 → ¬ v t A B 118 → ¬ v t A B 122 → ¬ v t A B 714 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 31 [0, 1, 2, 1, 0, 1, 3] (TradeIndex.face ⟨6,2,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 35 [0, 1, 2, 1, 2, 1, 2] (TradeIndex.face ⟨6,2,0,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux714.mpr h3)

private theorem c21928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 40 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 161 → False := by
  intro p deny
  exact deny ((litPat true 74 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 70 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 117 → False := by
  intro p deny
  exact deny ((litPat true 30 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c21933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 2, 3, 0, 1, 2] (TradeIndex.paint ⟨6,2,0,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c21942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 1 → ¬ v t A B 12 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 11 2 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c21943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 87 → ¬ v t A B 98 → ¬ v t A B 89 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 11 2 {0,2,4} {1,3,5} 6 1 3 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 3] rfl (by decide +kernel))

private theorem c21944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 1 → ¬ v t A B 32 → ¬ v t A B 5 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 31 4 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c21945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 87 → ¬ v t A B 118 → ¬ v t A B 91 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 31 4 {1,3,5} {0,2,4} 6 0 2 4
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c21950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := (aux717.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 99 → False := by
  intro p deny
  have mem := aux718.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 719 → ¬ v t A B 99 → ¬ v t A B 151 → False := by
  intro p
  have hw := (aux719.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [99, 151] (by decide +kernel) hw

private theorem c21957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 720 → ¬ v t A B 99 → ¬ v t A B 141 → False := by
  intro p
  have hw := (aux720.mp p).2.2
  rw [show insert (6 : V) (({1,3,5} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 2 = Joint.decode 17 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 104 17 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [99, 141] (by decide +kernel) hw

private theorem c21959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := (aux721.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 722 → ¬ v t A B 5 → False := by
  intro p; exact (aux722.mp p).elim

private theorem c21973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux723.mp p).1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 718 → ¬ v t A B 719 → ¬ v t A B 720 → ¬ v t A B 721 → ¬ v t A B 722 → ¬ v t A B 723 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux717.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux718.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux719.mpr h2)
    · exact n2b (aux720.mpr h2)
    · exact n2c (aux721.mpr h2)
  · exact n3b (aux723.mpr h3)

private theorem c21978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := (aux724.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := ((aux724.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux724.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux725.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 37 → False := by
  intro p deny
  have mem := ((aux725.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 36 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := ((aux725.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux725.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c21994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 1 → ¬ v t A B 717 → ¬ v t A B 724 → ¬ v t A B 725 → ¬ v t A B 14 → False := by
  intro p na717 na724 na725 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth false 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na717 (aux717.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na724 (aux724.mpr hand)
    · exact na725 (aux725.mpr hand)

private theorem c21995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 1 → ¬ v t A B 717 → ¬ v t A B 724 → ¬ v t A B 725 → ¬ v t A B 12 → False := by
  intro p na717 na724 na725 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {0,2,4} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na717 (aux717.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na724 (aux724.mpr hand)
    · exact na725 (aux725.mpr hand)

private theorem c21996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 1 → ¬ v t A B 717 → ¬ v t A B 724 → ¬ v t A B 725 → ¬ v t A B 3 → False := by
  intro p na717 na724 na725 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na717 (aux717.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na724 (aux724.mpr hand)
    · exact na725 (aux725.mpr hand)

private theorem c21997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 100 → False := by
  intro p deny
  have mem := (aux726.mp p).1
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 733 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux733.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 733 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux733.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 733 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux733.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 734 → ¬ v t A B 89 → False := by
  intro p deny
  have mem := (aux734.mp p).1
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 734 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux734.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 734 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux734.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth true 31 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {0,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 734 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux734.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {0,2} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 87 → ¬ v t A B 726 → ¬ v t A B 733 → ¬ v t A B 734 → ¬ v t A B 100 → False := by
  intro p na726 na733 na734 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {0,2,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na726 (aux726.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na733 (aux733.mpr hand)
    · exact na734 (aux734.mpr hand)

private theorem c22043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 87 → ¬ v t A B 726 → ¬ v t A B 733 → ¬ v t A B 734 → ¬ v t A B 89 → False := by
  intro p na726 na733 na734 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {0,2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {0,2,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na726 (aux726.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 6 j ≠ true → j = 3 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na733 (aux733.mpr hand)
    · exact na734 (aux734.mpr hand)

private theorem c22044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 37 → False := by
  intro p deny
  have mem := (aux735.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth false 36 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := (aux742.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth false 31 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux742.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux742.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux743.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux743.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 1 → ¬ v t A B 735 → ¬ v t A B 742 → ¬ v t A B 743 → ¬ v t A B 37 → False := by
  intro p na735 na742 na743 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 36 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na735 (aux735.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na742 (aux742.mpr hand)
    · exact na743 (aux743.mpr hand)

private theorem c22089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 1 → ¬ v t A B 735 → ¬ v t A B 742 → ¬ v t A B 743 → ¬ v t A B 32 → False := by
  intro p na735 na742 na743 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 31 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na735 (aux735.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na742 (aux742.mpr hand)
    · exact na743 (aux743.mpr hand)

private theorem c22090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 1 → ¬ v t A B 735 → ¬ v t A B 742 → ¬ v t A B 743 → ¬ v t A B 5 → False := by
  intro p na735 na742 na743 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 4 (by decide) [0, 1, 0, 1, 2, 1, 3] rfl {1,3,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na735 (aux735.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na742 (aux742.mpr hand)
    · exact na743 (aux743.mpr hand)

private theorem c22091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := (aux744.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := aux745.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = {2,4,6} by decide] at mem
  exact deny ((litBoth false 35 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 746 → ¬ v t A B 36 → ¬ v t A B 64 → False := by
  intro p
  have hw := (aux746.mp p).2.2
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = Joint.decode 84 by decide,
      show ({1,3,5} : Finset V).erase 1 = Joint.decode 40 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 84 40 1)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [36, 64] (by decide +kernel) hw

private theorem c22097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := (aux747.mp p).2.1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 748 → ¬ v t A B 36 → ¬ v t A B 38 → False := by
  intro p
  have hw := (aux748.mp p).2.2
  rw [show insert (6 : V) (({0,2,4} : Finset V).erase 0) = Joint.decode 84 by decide,
      show ({1,3,5} : Finset V).erase 5 = Joint.decode 10 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 84 10 1)
    (fun q => Joint.decode 84 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 84).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [36, 38] (by decide +kernel) hw

private theorem c22105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 98 → False := by
  intro p; exact (aux749.mp p).elim

private theorem c22112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux750.mp p).1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 745 → ¬ v t A B 746 → ¬ v t A B 747 → ¬ v t A B 748 → ¬ v t A B 749 → ¬ v t A B 750 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux744.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux745.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,5} : Finset V), d = 1 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux746.mpr h2)
    · exact n2b (aux747.mpr h2)
    · exact n2c (aux748.mpr h2)
  · exact n3b (aux750.mpr h3)

private theorem c22120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 100 → False := by
  intro p deny
  have mem := ((aux751.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux751.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 89 → False := by
  intro p deny
  have mem := ((aux751.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 100 → False := by
  intro p deny
  have mem := ((aux752.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 1, 0, 2, 0, 2, 3] rfl {3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux752.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 0, 1, 3] rfl {1,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 89 → False := by
  intro p deny
  have mem := ((aux752.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 1, 0, 2, 3] rfl {1,3} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 87 → ¬ v t A B 744 → ¬ v t A B 751 → ¬ v t A B 752 → ¬ v t A B 123 → False := by
  intro p na744 na751 na752 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 36 (by decide) [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na744 (aux744.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na751 (aux751.mpr hand)
    · exact na752 (aux752.mpr hand)

private theorem c22136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 87 → ¬ v t A B 744 → ¬ v t A B 751 → ¬ v t A B 752 → ¬ v t A B 118 → False := by
  intro p na744 na751 na752 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {0,2,4} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 1, 0, 1, 2] rfl {1,3,5} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 31 (by decide) [0, 1, 2, 1, 0, 1, 3] rfl {1,3,5} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na744 (aux744.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 6 j ≠ true → j = 2 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na751 (aux751.mpr hand)
    · exact na752 (aux752.mpr hand)

private theorem c22232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 13 → ¬ v t A B 65 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth false 64 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true) j hj)

private theorem c22233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 13 → ¬ v t A B 55 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth false 54 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true) j hj)

private theorem c22234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 13 → ¬ v t A B 21 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true) j hj)

private theorem c22235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 99 → ¬ v t A B 151 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth true 64 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true) j hj)

private theorem c22236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 99 → ¬ v t A B 141 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth true 54 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true) j hj)

private theorem c22237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 99 → ¬ v t A B 107 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 12 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 104109 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 104109 1 j = true) j hj)

private theorem c22332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 36 → ¬ v t A B 64 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 35 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth false 63 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true) j hj)

private theorem c22333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 36 → ¬ v t A B 61 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 35 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth false 60 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true) j hj)

private theorem c22334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 36 → ¬ v t A B 38 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 35 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth false 37 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true) j hj)

private theorem c22335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 122 → ¬ v t A B 150 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 35 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
    exact deny ((litBoth true 63 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true) j hj)

private theorem c22336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 122 → ¬ v t A B 147 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 35 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth true 60 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true) j hj)

private theorem c22337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104109) : v t A B 122 → ¬ v t A B 124 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 35 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
    exact deny ((litBoth true 37 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104109 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104109 0 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104109 i j = true) : False := by
  have agree : Realizes G t 104109 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104109 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104109.unsat (v t A B) (show R104109.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 9 (by decide)⟩, ⟨no 10 (by decide), no 11 (by decide)⟩⟩⟩, ⟨⟨⟨no 12 (by decide), no 13 (by decide)⟩, ⟨no 14 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 17 (by decide), no 18 (by decide)⟩, ⟨no 19 (by decide), no 20 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 21 (by decide), no 22 (by decide)⟩, ⟨no 30 (by decide), no 31 (by decide)⟩⟩, ⟨⟨no 32 (by decide), no 33 (by decide)⟩, ⟨no 34 (by decide), no 35 (by decide)⟩⟩⟩, ⟨⟨⟨no 36 (by decide), no 37 (by decide)⟩, ⟨no 38 (by decide), no 39 (by decide)⟩⟩, ⟨⟨no 40 (by decide), no 41 (by decide)⟩, ⟨no 50 (by decide), no 51 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 52 (by decide), no 53 (by decide)⟩, ⟨no 54 (by decide), no 55 (by decide)⟩⟩, ⟨⟨no 57 (by decide), no 58 (by decide)⟩, ⟨no 60 (by decide), no 61 (by decide)⟩⟩⟩, ⟨⟨⟨no 62 (by decide), no 63 (by decide)⟩, ⟨no 64 (by decide), no 66 (by decide)⟩⟩, ⟨⟨no 67 (by decide), no 68 (by decide)⟩, ⟨no 70 (by decide), no 72 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 74 (by decide), no 76 (by decide)⟩, ⟨c341 h, row414 h.agree (rest t A B)⟩⟩, ⟨⟨row415 h.agree (rest t A B), row420 h.agree (rest t A B)⟩, ⟨row421 h.agree (rest t A B), row431 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row476 h.agree (rest t A B), row477 h.agree (rest t A B)⟩, ⟨row484 h.agree (rest t A B), row486 h.agree (rest t A B)⟩⟩, ⟨⟨row487 h.agree (rest t A B), row509 h.agree (rest t A B)⟩, ⟨row562 h.agree (rest t A B), row563 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row566 h.agree (rest t A B), row568 h.agree (rest t A B)⟩, ⟨row569 h.agree (rest t A B), row574 h.agree (rest t A B)⟩⟩, ⟨⟨row575 h.agree (rest t A B), row580 h.agree (rest t A B)⟩, ⟨row612 h.agree (rest t A B), row656 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row657 h.agree (rest t A B), row658 h.agree (rest t A B)⟩, ⟨row659 h.agree (rest t A B), row672 h.agree (rest t A B)⟩⟩, ⟨⟨row673 h.agree (rest t A B), row676 h.agree (rest t A B)⟩, ⟨row677 h.agree (rest t A B), row740 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row741 h.agree (rest t A B), row744 h.agree (rest t A B)⟩, ⟨row745 h.agree (rest t A B), row746 h.agree (rest t A B)⟩⟩, ⟨⟨row751 h.agree (rest t A B), row752 h.agree (rest t A B)⟩, ⟨row753 h.agree (rest t A B), row763 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row836 h.agree (rest t A B), row837 h.agree (rest t A B)⟩, ⟨row843 h.agree (rest t A B), row848 h.agree (rest t A B)⟩⟩, ⟨⟨row849 h.agree (rest t A B), row850 h.agree (rest t A B)⟩, ⟨row852 h.agree (rest t A B), row854 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row866 h.agree (rest t A B), row867 h.agree (rest t A B)⟩, ⟨row881 h.agree (rest t A B), row994 h.agree (rest t A B)⟩⟩, ⟨⟨row995 h.agree (rest t A B), row996 h.agree (rest t A B)⟩, ⟨row997 h.agree (rest t A B), row1008 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1013 h.agree (rest t A B), row1030 h.agree (rest t A B)⟩, ⟨row1031 h.agree (rest t A B), row1076 h.agree (rest t A B)⟩⟩, ⟨⟨row1077 h.agree (rest t A B), row1085 h.agree (rest t A B)⟩, ⟨row1086 h.agree (rest t A B), row1087 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1106 h.agree (rest t A B), row1107 h.agree (rest t A B)⟩, ⟨row1126 h.agree (rest t A B), row1162 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1163 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1164 h.agree (rest t A B)⟩, ⟨row1165 h.agree (rest t A B), row1166 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1167 h.agree (rest t A B), row1168 h.agree (rest t A B)⟩, ⟨row1169 h.agree (rest t A B), row1244 h.agree (rest t A B)⟩⟩, ⟨⟨row1245 h.agree (rest t A B), row1248 h.agree (rest t A B)⟩, ⟨row1249 h.agree (rest t A B), row1256 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1257 h.agree (rest t A B), row1260 h.agree (rest t A B)⟩, ⟨row1388 h.agree (rest t A B), row1389 h.agree (rest t A B)⟩⟩, ⟨⟨row1394 h.agree (rest t A B), row1422 h.agree (rest t A B)⟩, ⟨row1462 h.agree (rest t A B), row1463 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1472 h.agree (rest t A B), row1512 h.agree (rest t A B)⟩, ⟨row1552 h.agree (rest t A B), row1553 h.agree (rest t A B)⟩⟩, ⟨⟨row1568 h.agree (rest t A B), row1602 h.agree (rest t A B)⟩, ⟨row1642 h.agree (rest t A B), row1643 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1658 h.agree (rest t A B), row1690 h.agree (rest t A B)⟩, ⟨row1740 h.agree (rest t A B), row1741 h.agree (rest t A B)⟩⟩, ⟨⟨row1746 h.agree (rest t A B), row1758 h.agree (rest t A B)⟩, ⟨row1759 h.agree (rest t A B), row1820 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1822 h.agree (rest t A B), row1823 h.agree (rest t A B)⟩, ⟨row1836 h.agree (rest t A B), row1839 h.agree (rest t A B)⟩⟩, ⟨⟨row1878 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1879 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1882 h.agree (rest t A B), row1883 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1884 h.agree (rest t A B), row1885 h.agree (rest t A B)⟩, ⟨row1948 h.agree (rest t A B), row1949 h.agree (rest t A B)⟩⟩, ⟨⟨row1953 h.agree (rest t A B), row1954 h.agree (rest t A B)⟩, ⟨row1955 h.agree (rest t A B), row1968 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1969 h.agree (rest t A B), row2034 h.agree (rest t A B)⟩, ⟨row2035 h.agree (rest t A B), row2037 h.agree (rest t A B)⟩⟩, ⟨⟨row2045 h.agree (rest t A B), row2046 h.agree (rest t A B)⟩, ⟨row2047 h.agree (rest t A B), row2052 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2053 h.agree (rest t A B), row2122 h.agree (rest t A B)⟩, ⟨row2123 h.agree (rest t A B), row2127 h.agree (rest t A B)⟩⟩, ⟨⟨row2129 h.agree (rest t A B), row2137 h.agree (rest t A B)⟩, ⟨row2145 h.agree (rest t A B), row2152 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2153 h.agree (rest t A B), row2160 h.agree (rest t A B)⟩, ⟨row2274 h.agree (rest t A B), row2275 h.agree (rest t A B)⟩⟩, ⟨⟨row2279 h.agree (rest t A B), row2280 h.agree (rest t A B)⟩, ⟨row2281 h.agree (rest t A B), row2286 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2376 h.agree (rest t A B), row2377 h.agree (rest t A B)⟩, ⟨row2378 h.agree (rest t A B), row2379 h.agree (rest t A B)⟩⟩, ⟨⟨row2399 h.agree (rest t A B), row2400 h.agree (rest t A B)⟩, ⟨row2401 h.agree (rest t A B), row2458 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2459 h.agree (rest t A B), row2462 h.agree (rest t A B)⟩, ⟨row2463 h.agree (rest t A B), row2478 h.agree (rest t A B)⟩⟩, ⟨⟨row2479 h.agree (rest t A B), row2490 h.agree (rest t A B)⟩, ⟨row2493 h.agree (rest t A B), row2548 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2549 h.agree (rest t A B), row2556 h.agree (rest t A B)⟩, ⟨row2562 h.agree (rest t A B), row2563 h.agree (rest t A B)⟩⟩, ⟨⟨row2640 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2641 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2642 h.agree (rest t A B), row2722 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2838 h.agree (rest t A B), row2956 h.agree (rest t A B)⟩, ⟨row3050 h.agree (rest t A B), row3128 h.agree (rest t A B)⟩⟩, ⟨⟨row3212 h.agree (rest t A B), row3292 h.agree (rest t A B)⟩, ⟨row3352 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3354 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3355 h.agree (rest t A B), row3410 h.agree (rest t A B)⟩, ⟨row3411 h.agree (rest t A B), row3418 h.agree (rest t A B)⟩⟩, ⟨⟨row3500 h.agree (rest t A B), row3502 h.agree (rest t A B)⟩, ⟨row3513 h.agree (rest t A B), row3574 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3575 h.agree (rest t A B), row3591 h.agree (rest t A B)⟩, ⟨row3660 h.agree (rest t A B), row3661 h.agree (rest t A B)⟩⟩, ⟨⟨row3697 h.agree (rest t A B), row3748 h.agree (rest t A B)⟩, ⟨row3754 h.agree (rest t A B), row3757 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3890 h.agree (rest t A B), row3891 h.agree (rest t A B)⟩, ⟨row3980 h.agree (rest t A B), row3983 h.agree (rest t A B)⟩⟩, ⟨⟨row4050 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4051 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4054 h.agree (rest t A B), row4055 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4056 h.agree (rest t A B), row4057 h.agree (rest t A B)⟩, ⟨row4120 h.agree (rest t A B), row4121 h.agree (rest t A B)⟩⟩, ⟨⟨row4128 h.agree (rest t A B), row4129 h.agree (rest t A B)⟩, ⟨row4130 h.agree (rest t A B), row4131 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row4212 h.agree (rest t A B), row4213 h.agree (rest t A B)⟩, ⟨row4214 h.agree (rest t A B), row4215 h.agree (rest t A B)⟩⟩, ⟨⟨row4218 h.agree (rest t A B), row4219 h.agree (rest t A B)⟩, ⟨row4300 h.agree (rest t A B), row4301 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4303 h.agree (rest t A B), row4320 h.agree (rest t A B)⟩, ⟨row4321 h.agree (rest t A B), row4326 h.agree (rest t A B)⟩⟩, ⟨⟨row4382 h.agree (rest t A B), row4383 h.agree (rest t A B)⟩, ⟨row4386 h.agree (rest t A B), row4387 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4393 h.agree (rest t A B), row4407 h.agree (rest t A B)⟩, ⟨row4483 h.agree (rest t A B), row4484 h.agree (rest t A B)⟩⟩, ⟨⟨row4485 h.agree (rest t A B), row4486 h.agree (rest t A B)⟩, ⟨row4491 h.agree (rest t A B), row4494 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4495 h.agree (rest t A B), row4496 h.agree (rest t A B)⟩, ⟨row4497 h.agree (rest t A B), row4500 h.agree (rest t A B)⟩⟩, ⟨⟨row4506 h.agree (rest t A B), row4513 h.agree (rest t A B)⟩, ⟨row4636 h.agree (rest t A B), row4637 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4640 h.agree (rest t A B), row4641 h.agree (rest t A B)⟩, ⟨row4656 h.agree (rest t A B), row4657 h.agree (rest t A B)⟩⟩, ⟨⟨row4668 h.agree (rest t A B), row4669 h.agree (rest t A B)⟩, ⟨row4672 h.agree (rest t A B), row4726 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4727 h.agree (rest t A B), row4730 h.agree (rest t A B)⟩, ⟨row4731 h.agree (rest t A B), row4732 h.agree (rest t A B)⟩⟩, ⟨⟨row4733 h.agree (rest t A B), row4744 h.agree (rest t A B)⟩, ⟨row4745 h.agree (rest t A B), row4812 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row4813 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4814 h.agree (rest t A B)⟩, ⟨row4815 h.agree (rest t A B), row4817 h.agree (rest t A B)⟩⟩, ⟨⟨row4818 h.agree (rest t A B), row4819 h.agree (rest t A B)⟩, ⟨row4820 h.agree (rest t A B), row4821 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4892 h.agree (rest t A B), row4893 h.agree (rest t A B)⟩, ⟨row4895 h.agree (rest t A B), row4905 h.agree (rest t A B)⟩⟩, ⟨⟨row4906 h.agree (rest t A B), row4950 h.agree (rest t A B)⟩, ⟨row4951 h.agree (rest t A B), row4956 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4957 h.agree (rest t A B), row4983 h.agree (rest t A B)⟩, ⟨row5022 h.agree (rest t A B), row5023 h.agree (rest t A B)⟩⟩, ⟨⟨row5033 h.agree (rest t A B), row5034 h.agree (rest t A B)⟩, ⟨row5035 h.agree (rest t A B), row5043 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5122 h.agree (rest t A B), row5123 h.agree (rest t A B)⟩, ⟨row5134 h.agree (rest t A B), row5135 h.agree (rest t A B)⟩⟩, ⟨⟨row5145 h.agree (rest t A B), row5212 h.agree (rest t A B)⟩, ⟨row5213 h.agree (rest t A B), row5220 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5221 h.agree (rest t A B), row5222 h.agree (rest t A B)⟩, ⟨row5223 h.agree (rest t A B), row5302 h.agree (rest t A B)⟩⟩, ⟨⟨row5303 h.agree (rest t A B), row5305 h.agree (rest t A B)⟩, ⟨row5307 h.agree (rest t A B), row5313 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5315 h.agree (rest t A B), row5324 h.agree (rest t A B)⟩, ⟨row5325 h.agree (rest t A B), row5382 h.agree (rest t A B)⟩⟩, ⟨⟨row5383 h.agree (rest t A B), row5385 h.agree (rest t A B)⟩, ⟨row5398 h.agree (rest t A B), row5399 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5400 h.agree (rest t A B), row5401 h.agree (rest t A B)⟩, ⟨row5407 h.agree (rest t A B), row5415 h.agree (rest t A B)⟩⟩, ⟨⟨row5528 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5529 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5531 h.agree (rest t A B), row5599 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5659 h.agree (rest t A B), row5751 h.agree (rest t A B)⟩, ⟨row5837 h.agree (rest t A B), row5925 h.agree (rest t A B)⟩⟩, ⟨⟨row6059 h.agree (rest t A B), row6159 h.agree (rest t A B)⟩, ⟨row6227 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6228 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6229 h.agree (rest t A B), row6320 h.agree (rest t A B)⟩, ⟨row6338 h.agree (rest t A B), row6339 h.agree (rest t A B)⟩⟩, ⟨⟨row6456 h.agree (rest t A B), row6457 h.agree (rest t A B)⟩, ⟨row6540 h.agree (rest t A B), row6543 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6634 h.agree (rest t A B), row6635 h.agree (rest t A B)⟩, ⟨row6710 h.agree (rest t A B), row6712 h.agree (rest t A B)⟩⟩, ⟨⟨row6713 h.agree (rest t A B), row6800 h.agree (rest t A B)⟩, ⟨row6801 h.agree (rest t A B), row6808 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6878 h.agree (rest t A B), row6879 h.agree (rest t A B)⟩, ⟨row6938 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6939 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6944 h.agree (rest t A B), row6945 h.agree (rest t A B)⟩, ⟨row6946 h.agree (rest t A B), row7004 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7016 h.agree (rest t A B), row7017 h.agree (rest t A B)⟩, ⟨row7101 h.agree (rest t A B), row7102 h.agree (rest t A B)⟩⟩, ⟨⟨row7105 h.agree (rest t A B), row7106 h.agree (rest t A B)⟩, ⟨row7107 h.agree (rest t A B), row7182 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7183 h.agree (rest t A B), row7184 h.agree (rest t A B)⟩, ⟨row7185 h.agree (rest t A B), row7262 h.agree (rest t A B)⟩⟩, ⟨⟨row7265 h.agree (rest t A B), row7272 h.agree (rest t A B)⟩, ⟨row7273 h.agree (rest t A B), row7351 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7356 h.agree (rest t A B), row7361 h.agree (rest t A B)⟩, ⟨row7362 h.agree (rest t A B), row7374 h.agree (rest t A B)⟩⟩, ⟨⟨row7375 h.agree (rest t A B), row7484 h.agree (rest t A B)⟩, ⟨row7485 h.agree (rest t A B), row7488 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7594 h.agree (rest t A B), row7595 h.agree (rest t A B)⟩, ⟨row7604 h.agree (rest t A B), row7610 h.agree (rest t A B)⟩⟩, ⟨⟨row7690 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7691 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7692 h.agree (rest t A B), row7780 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7850 h.agree (rest t A B), row7928 h.agree (rest t A B)⟩, ⟨row8010 h.agree (rest t A B), row8138 h.agree (rest t A B)⟩⟩, ⟨⟨row8242 h.agree (rest t A B), row8326 h.agree (rest t A B)⟩, ⟨row8390 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8394 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8395 h.agree (rest t A B), row8446 h.agree (rest t A B)⟩, ⟨row8447 h.agree (rest t A B), row8540 h.agree (rest t A B)⟩⟩, ⟨⟨row8541 h.agree (rest t A B), row8627 h.agree (rest t A B)⟩, ⟨row8634 h.agree (rest t A B), row8650 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8651 h.agree (rest t A B), row8756 h.agree (rest t A B)⟩, ⟨row8757 h.agree (rest t A B), row8762 h.agree (rest t A B)⟩⟩, ⟨⟨row8818 h.agree (rest t A B), row8819 h.agree (rest t A B)⟩, ⟨row8896 h.agree (rest t A B), row8897 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9006 h.agree (rest t A B), row9007 h.agree (rest t A B)⟩, ⟨row9072 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9073 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row9756 h.agree (rest t A B), row9757 h.agree (rest t A B)⟩, ⟨row9844 h.agree (rest t A B), row9845 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9914 h.agree (rest t A B), row9920 h.agree (rest t A B)⟩, ⟨row9931 h.agree (rest t A B), row9945 h.agree (rest t A B)⟩⟩, ⟨⟨row9947 h.agree (rest t A B), row10052 h.agree (rest t A B)⟩, ⟨row10054 h.agree (rest t A B), row10057 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10138 h.agree (rest t A B), row10139 h.agree (rest t A B)⟩, ⟨row10214 h.agree (rest t A B), row10216 h.agree (rest t A B)⟩⟩, ⟨⟨row10227 h.agree (rest t A B), row10302 h.agree (rest t A B)⟩, ⟨row10303 h.agree (rest t A B), row10390 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10391 h.agree (rest t A B), row10454 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10455 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11066 h.agree (rest t A B)⟩⟩, ⟨⟨row11072 h.agree (rest t A B), row11073 h.agree (rest t A B)⟩, ⟨row11140 h.agree (rest t A B), row11141 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11144 h.agree (rest t A B), row11226 h.agree (rest t A B)⟩, ⟨row11230 h.agree (rest t A B), row11236 h.agree (rest t A B)⟩⟩, ⟨⟨row11237 h.agree (rest t A B), row11338 h.agree (rest t A B)⟩, ⟨row11340 h.agree (rest t A B), row11341 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11414 h.agree (rest t A B), row11415 h.agree (rest t A B)⟩, ⟨row11432 h.agree (rest t A B), row11480 h.agree (rest t A B)⟩⟩, ⟨⟨row11486 h.agree (rest t A B), row11487 h.agree (rest t A B)⟩, ⟨row11488 h.agree (rest t A B), row11564 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11566 h.agree (rest t A B), row11567 h.agree (rest t A B)⟩, ⟨row11684 h.agree (rest t A B), row11690 h.agree (rest t A B)⟩⟩, ⟨⟨row11727 h.agree (rest t A B), row11772 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11773 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11774 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11775 h.agree (rest t A B), row11780 h.agree (rest t A B)⟩, ⟨row11781 h.agree (rest t A B), row11849 h.agree (rest t A B)⟩⟩, ⟨⟨row11850 h.agree (rest t A B), row11852 h.agree (rest t A B)⟩, ⟨row11855 h.agree (rest t A B), row11877 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row11879 h.agree (rest t A B), row11956 h.agree (rest t A B)⟩, ⟨row11957 h.agree (rest t A B), row11960 h.agree (rest t A B)⟩⟩, ⟨⟨row11961 h.agree (rest t A B), row12046 h.agree (rest t A B)⟩, ⟨row12047 h.agree (rest t A B), row12048 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12049 h.agree (rest t A B), row12122 h.agree (rest t A B)⟩, ⟨row12128 h.agree (rest t A B), row12129 h.agree (rest t A B)⟩⟩, ⟨⟨row12188 h.agree (rest t A B), row12189 h.agree (rest t A B)⟩, ⟨row12195 h.agree (rest t A B), row12198 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12209 h.agree (rest t A B), row12306 h.agree (rest t A B)⟩, ⟨row12307 h.agree (rest t A B), row12309 h.agree (rest t A B)⟩⟩, ⟨⟨row12311 h.agree (rest t A B), row12314 h.agree (rest t A B)⟩, ⟨row12317 h.agree (rest t A B), row12391 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12392 h.agree (rest t A B), row12393 h.agree (rest t A B)⟩, ⟨row12398 h.agree (rest t A B), row12399 h.agree (rest t A B)⟩⟩, ⟨⟨row12480 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12481 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12482 h.agree (rest t A B), row12483 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12489 h.agree (rest t A B), row12492 h.agree (rest t A B)⟩, ⟨row12493 h.agree (rest t A B), row12497 h.agree (rest t A B)⟩⟩, ⟨⟨row12502 h.agree (rest t A B), row12503 h.agree (rest t A B)⟩, ⟨row12584 h.agree (rest t A B), row12585 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12586 h.agree (rest t A B), row12587 h.agree (rest t A B)⟩, ⟨row12642 h.agree (rest t A B), row12643 h.agree (rest t A B)⟩⟩, ⟨⟨row12645 h.agree (rest t A B), row12647 h.agree (rest t A B)⟩, ⟨row12716 h.agree (rest t A B), row12717 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12720 h.agree (rest t A B), row12721 h.agree (rest t A B)⟩, ⟨row12788 h.agree (rest t A B), row12789 h.agree (rest t A B)⟩⟩, ⟨⟨row12790 h.agree (rest t A B), row12791 h.agree (rest t A B)⟩, ⟨row12795 h.agree (rest t A B), row12803 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12812 h.agree (rest t A B), row12813 h.agree (rest t A B)⟩, ⟨row12900 h.agree (rest t A B), row12901 h.agree (rest t A B)⟩⟩, ⟨⟨row12906 h.agree (rest t A B), row12907 h.agree (rest t A B)⟩, ⟨row12908 h.agree (rest t A B), row12990 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12991 h.agree (rest t A B), row13000 h.agree (rest t A B)⟩, ⟨row13001 h.agree (rest t A B), row13080 h.agree (rest t A B)⟩⟩, ⟨⟨row13081 h.agree (rest t A B), row13083 h.agree (rest t A B)⟩, ⟨row13086 h.agree (rest t A B), row13087 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13088 h.agree (rest t A B), row13091 h.agree (rest t A B)⟩, ⟨row13146 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13147 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13148 h.agree (rest t A B), row13149 h.agree (rest t A B)⟩, ⟨row13150 h.agree (rest t A B), row13151 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13212 h.agree (rest t A B), row13213 h.agree (rest t A B)⟩, ⟨row13218 h.agree (rest t A B), row13253 h.agree (rest t A B)⟩⟩, ⟨⟨row13288 h.agree (rest t A B), row13289 h.agree (rest t A B)⟩, ⟨row13294 h.agree (rest t A B), row13295 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13371 h.agree (rest t A B), row13372 h.agree (rest t A B)⟩, ⟨row13376 h.agree (rest t A B), row13377 h.agree (rest t A B)⟩⟩, ⟨⟨row13378 h.agree (rest t A B), row13394 h.agree (rest t A B)⟩, ⟨row13395 h.agree (rest t A B), row13470 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13472 h.agree (rest t A B), row13473 h.agree (rest t A B)⟩, ⟨row13474 h.agree (rest t A B), row13479 h.agree (rest t A B)⟩⟩, ⟨⟨row13534 h.agree (rest t A B), row13535 h.agree (rest t A B)⟩, ⟨row13540 h.agree (rest t A B), row13543 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13620 h.agree (rest t A B), row13621 h.agree (rest t A B)⟩, ⟨row13632 h.agree (rest t A B), row13633 h.agree (rest t A B)⟩⟩, ⟨⟨row13708 h.agree (rest t A B), row13709 h.agree (rest t A B)⟩, ⟨row13710 h.agree (rest t A B), row13728 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13729 h.agree (rest t A B), row13806 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13807 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13808 h.agree (rest t A B)⟩⟩, ⟨⟨row13809 h.agree (rest t A B), row13810 h.agree (rest t A B)⟩, ⟨row13811 h.agree (rest t A B), row13872 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13873 h.agree (rest t A B), row13875 h.agree (rest t A B)⟩, ⟨row13876 h.agree (rest t A B), row13877 h.agree (rest t A B)⟩⟩, ⟨⟨row13879 h.agree (rest t A B), row13882 h.agree (rest t A B)⟩, ⟨row13964 h.agree (rest t A B), row13965 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row13970 h.agree (rest t A B), row13971 h.agree (rest t A B)⟩, ⟨row13988 h.agree (rest t A B), row14054 h.agree (rest t A B)⟩⟩, ⟨⟨row14055 h.agree (rest t A B), row14056 h.agree (rest t A B)⟩, ⟨row14132 h.agree (rest t A B), row14133 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14135 h.agree (rest t A B), row14136 h.agree (rest t A B)⟩, ⟨row14200 h.agree (rest t A B), row14201 h.agree (rest t A B)⟩⟩, ⟨⟨row14202 h.agree (rest t A B), row14203 h.agree (rest t A B)⟩, ⟨row14209 h.agree (rest t A B), row14226 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14314 h.agree (rest t A B), row14315 h.agree (rest t A B)⟩, ⟨row14317 h.agree (rest t A B), row14320 h.agree (rest t A B)⟩⟩, ⟨⟨row14325 h.agree (rest t A B), row14396 h.agree (rest t A B)⟩, ⟨row14397 h.agree (rest t A B), row14400 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14401 h.agree (rest t A B), row14404 h.agree (rest t A B)⟩, ⟨row14405 h.agree (rest t A B), row14484 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14485 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14486 h.agree (rest t A B)⟩, ⟨row14487 h.agree (rest t A B), row14492 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14493 h.agree (rest t A B), row14503 h.agree (rest t A B)⟩, ⟨row14554 h.agree (rest t A B), row14555 h.agree (rest t A B)⟩⟩, ⟨⟨row14558 h.agree (rest t A B), row14559 h.agree (rest t A B)⟩, ⟨row14629 h.agree (rest t A B), row14630 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14631 h.agree (rest t A B), row14632 h.agree (rest t A B)⟩, ⟨row14633 h.agree (rest t A B), row14643 h.agree (rest t A B)⟩⟩, ⟨⟨row14738 h.agree (rest t A B), row14739 h.agree (rest t A B)⟩, ⟨row14741 h.agree (rest t A B), row14814 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14815 h.agree (rest t A B), row14816 h.agree (rest t A B)⟩, ⟨row14817 h.agree (rest t A B), row14819 h.agree (rest t A B)⟩⟩, ⟨⟨row14890 h.agree (rest t A B), row14891 h.agree (rest t A B)⟩, ⟨row14893 h.agree (rest t A B), row14898 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14899 h.agree (rest t A B), row14970 h.agree (rest t A B)⟩, ⟨row14971 h.agree (rest t A B), row14973 h.agree (rest t A B)⟩⟩, ⟨⟨row14977 h.agree (rest t A B), row14980 h.agree (rest t A B)⟩, ⟨row14981 h.agree (rest t A B), row14985 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15080 h.agree (rest t A B), row15081 h.agree (rest t A B)⟩, ⟨row15085 h.agree (rest t A B), row15088 h.agree (rest t A B)⟩⟩, ⟨⟨row15089 h.agree (rest t A B), row15168 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15169 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15172 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15173 h.agree (rest t A B), row15234 h.agree (rest t A B)⟩, ⟨row15237 h.agree (rest t A B), row15326 h.agree (rest t A B)⟩⟩, ⟨⟨row15327 h.agree (rest t A B), row15333 h.agree (rest t A B)⟩, ⟨row15416 h.agree (rest t A B), row15417 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15492 h.agree (rest t A B), row15493 h.agree (rest t A B)⟩, ⟨row15546 h.agree (rest t A B), row15549 h.agree (rest t A B)⟩⟩, ⟨⟨row15660 h.agree (rest t A B), row15661 h.agree (rest t A B)⟩, ⟨row15662 h.agree (rest t A B), row15663 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15730 h.agree (rest t A B), row15731 h.agree (rest t A B)⟩, ⟨row15806 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15807 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row15809 h.agree (rest t A B), row15814 h.agree (rest t A B)⟩, ⟨row15815 h.agree (rest t A B), row15876 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15877 h.agree (rest t A B), row15880 h.agree (rest t A B)⟩, ⟨row15881 h.agree (rest t A B), row15893 h.agree (rest t A B)⟩⟩, ⟨⟨row15911 h.agree (rest t A B), row15950 h.agree (rest t A B)⟩, ⟨row15951 h.agree (rest t A B), row15956 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15957 h.agree (rest t A B), row15960 h.agree (rest t A B)⟩, ⟨row15962 h.agree (rest t A B), row15963 h.agree (rest t A B)⟩⟩, ⟨⟨row15966 h.agree (rest t A B), row15973 h.agree (rest t A B)⟩, ⟨row15976 h.agree (rest t A B), row16060 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16061 h.agree (rest t A B), row16062 h.agree (rest t A B)⟩, ⟨row16063 h.agree (rest t A B), row16100 h.agree (rest t A B)⟩⟩, ⟨⟨row16101 h.agree (rest t A B), row16136 h.agree (rest t A B)⟩, ⟨row16137 h.agree (rest t A B), row16213 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16215 h.agree (rest t A B), row16218 h.agree (rest t A B)⟩, ⟨row16219 h.agree (rest t A B), row16221 h.agree (rest t A B)⟩⟩, ⟨⟨row16241 h.agree (rest t A B), row16293 h.agree (rest t A B)⟩, ⟨row16294 h.agree (rest t A B), row16295 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row16304 h.agree (rest t A B), row16305 h.agree (rest t A B)⟩, ⟨row16402 h.agree (rest t A B), row16403 h.agree (rest t A B)⟩⟩, ⟨⟨row16406 h.agree (rest t A B), row16410 h.agree (rest t A B)⟩, ⟨row16411 h.agree (rest t A B), row16440 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16441 h.agree (rest t A B), row16490 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16491 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16492 h.agree (rest t A B)⟩⟩, ⟨⟨row16493 h.agree (rest t A B), row16494 h.agree (rest t A B)⟩, ⟨row16495 h.agree (rest t A B), row16500 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16557 h.agree (rest t A B), row16558 h.agree (rest t A B)⟩, ⟨row16559 h.agree (rest t A B), row16564 h.agree (rest t A B)⟩⟩, ⟨⟨row16565 h.agree (rest t A B), row16568 h.agree (rest t A B)⟩, ⟨row16569 h.agree (rest t A B), row16575 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16585 h.agree (rest t A B), row16648 h.agree (rest t A B)⟩, ⟨row16649 h.agree (rest t A B), row16654 h.agree (rest t A B)⟩⟩, ⟨⟨row16655 h.agree (rest t A B), row16661 h.agree (rest t A B)⟩, ⟨row16738 h.agree (rest t A B), row16739 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16741 h.agree (rest t A B), row16816 h.agree (rest t A B)⟩, ⟨row16817 h.agree (rest t A B), row16818 h.agree (rest t A B)⟩⟩, ⟨⟨row16819 h.agree (rest t A B), row16884 h.agree (rest t A B)⟩, ⟨row16885 h.agree (rest t A B), row16887 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16891 h.agree (rest t A B), row16894 h.agree (rest t A B)⟩, ⟨row16896 h.agree (rest t A B), row16897 h.agree (rest t A B)⟩⟩, ⟨⟨row16903 h.agree (rest t A B), row16905 h.agree (rest t A B)⟩, ⟨row16998 h.agree (rest t A B), row16999 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17001 h.agree (rest t A B), row17002 h.agree (rest t A B)⟩, ⟨row17003 h.agree (rest t A B), row17009 h.agree (rest t A B)⟩⟩, ⟨⟨row17081 h.agree (rest t A B), row17084 h.agree (rest t A B)⟩, ⟨row17085 h.agree (rest t A B), row17088 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17089 h.agree (rest t A B), row17168 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17169 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17170 h.agree (rest t A B)⟩⟩, ⟨⟨row17171 h.agree (rest t A B), row17172 h.agree (rest t A B)⟩, ⟨row17173 h.agree (rest t A B), row17184 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row17185 h.agree (rest t A B), row17186 h.agree (rest t A B)⟩, ⟨row17234 h.agree (rest t A B), row17235 h.agree (rest t A B)⟩⟩, ⟨⟨row17240 h.agree (rest t A B), row17241 h.agree (rest t A B)⟩, ⟨row17311 h.agree (rest t A B), row17316 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17317 h.agree (rest t A B), row17392 h.agree (rest t A B)⟩, ⟨row17393 h.agree (rest t A B), row17395 h.agree (rest t A B)⟩⟩, ⟨⟨row17396 h.agree (rest t A B), row17401 h.agree (rest t A B)⟩, ⟨row17408 h.agree (rest t A B), row17492 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17493 h.agree (rest t A B), row17497 h.agree (rest t A B)⟩, ⟨row17498 h.agree (rest t A B), row17499 h.agree (rest t A B)⟩⟩, ⟨⟨row17500 h.agree (rest t A B), row17522 h.agree (rest t A B)⟩, ⟨row17556 h.agree (rest t A B), row17557 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17562 h.agree (rest t A B), row17563 h.agree (rest t A B)⟩, ⟨row17564 h.agree (rest t A B), row17565 h.agree (rest t A B)⟩⟩, ⟨⟨row17598 h.agree (rest t A B), row17645 h.agree (rest t A B)⟩, ⟨row17652 h.agree (rest t A B), row17653 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17730 h.agree (rest t A B), row17731 h.agree (rest t A B)⟩, ⟨row17732 h.agree (rest t A B), row17733 h.agree (rest t A B)⟩⟩, ⟨⟨row17737 h.agree (rest t A B), row17738 h.agree (rest t A B)⟩, ⟨row17742 h.agree (rest t A B), row17749 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17828 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17829 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17830 h.agree (rest t A B), row17831 h.agree (rest t A B)⟩⟩, ⟨⟨row17832 h.agree (rest t A B), row17833 h.agree (rest t A B)⟩, ⟨row17837 h.agree (rest t A B), row17838 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17842 h.agree (rest t A B), row17932 h.agree (rest t A B)⟩, ⟨row17933 h.agree (rest t A B), row17934 h.agree (rest t A B)⟩⟩, ⟨⟨row17935 h.agree (rest t A B), row17990 h.agree (rest t A B)⟩, ⟨row17991 h.agree (rest t A B), row18064 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18065 h.agree (rest t A B), row18068 h.agree (rest t A B)⟩, ⟨row18069 h.agree (rest t A B), row18136 h.agree (rest t A B)⟩⟩, ⟨⟨row18137 h.agree (rest t A B), row18145 h.agree (rest t A B)⟩, ⟨row18146 h.agree (rest t A B), row18148 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row18249 h.agree (rest t A B), row18254 h.agree (rest t A B)⟩, ⟨row18256 h.agree (rest t A B), row18257 h.agree (rest t A B)⟩⟩, ⟨⟨row18341 h.agree (rest t A B), row18348 h.agree (rest t A B)⟩, ⟨row18349 h.agree (rest t A B), row18428 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18429 h.agree (rest t A B), row18431 h.agree (rest t A B)⟩, ⟨row18432 h.agree (rest t A B), row18494 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row18495 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18496 h.agree (rest t A B)⟩, ⟨row18498 h.agree (rest t A B), row18499 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18566 h.agree (rest t A B), row18567 h.agree (rest t A B)⟩, ⟨row18643 h.agree (rest t A B), row18648 h.agree (rest t A B)⟩⟩, ⟨⟨row18649 h.agree (rest t A B), row18730 h.agree (rest t A B)⟩, ⟨row18731 h.agree (rest t A B), row18743 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18747 h.agree (rest t A B), row18834 h.agree (rest t A B)⟩, ⟨row18835 h.agree (rest t A B), row18844 h.agree (rest t A B)⟩⟩, ⟨⟨row18848 h.agree (rest t A B), row18890 h.agree (rest t A B)⟩, ⟨row18891 h.agree (rest t A B), row18974 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18975 h.agree (rest t A B), row18977 h.agree (rest t A B)⟩, ⟨row19041 h.agree (rest t A B), row19043 h.agree (rest t A B)⟩⟩, ⟨⟨row19046 h.agree (rest t A B), row19048 h.agree (rest t A B)⟩, ⟨row19052 h.agree (rest t A B), row19053 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19057 h.agree (rest t A B), row19132 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19133 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19134 h.agree (rest t A B)⟩⟩, ⟨⟨row19135 h.agree (rest t A B), row19140 h.agree (rest t A B)⟩, ⟨row19141 h.agree (rest t A B), row19200 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19201 h.agree (rest t A B), row19202 h.agree (rest t A B)⟩, ⟨row19203 h.agree (rest t A B), row19213 h.agree (rest t A B)⟩⟩, ⟨⟨row19274 h.agree (rest t A B), row19275 h.agree (rest t A B)⟩, ⟨row19277 h.agree (rest t A B), row19279 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19280 h.agree (rest t A B), row19281 h.agree (rest t A B)⟩, ⟨row19284 h.agree (rest t A B), row19287 h.agree (rest t A B)⟩⟩, ⟨⟨row19288 h.agree (rest t A B), row19299 h.agree (rest t A B)⟩, ⟨row19366 h.agree (rest t A B), row19367 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row19368 h.agree (rest t A B), row19369 h.agree (rest t A B)⟩, ⟨row19410 h.agree (rest t A B), row19411 h.agree (rest t A B)⟩⟩, ⟨⟨row19450 h.agree (rest t A B), row19451 h.agree (rest t A B)⟩, ⟨row19453 h.agree (rest t A B), row19454 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19455 h.agree (rest t A B), row19524 h.agree (rest t A B)⟩, ⟨row19525 h.agree (rest t A B), row19526 h.agree (rest t A B)⟩⟩, ⟨⟨row19527 h.agree (rest t A B), row19530 h.agree (rest t A B)⟩, ⟨row19533 h.agree (rest t A B), row19535 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19595 h.agree (rest t A B), row19596 h.agree (rest t A B)⟩, ⟨row19597 h.agree (rest t A B), row19601 h.agree (rest t A B)⟩⟩, ⟨⟨row19603 h.agree (rest t A B), row19607 h.agree (rest t A B)⟩, ⟨row19608 h.agree (rest t A B), row19613 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19692 h.agree (rest t A B), row19693 h.agree (rest t A B)⟩, ⟨row19696 h.agree (rest t A B), row19697 h.agree (rest t A B)⟩⟩, ⟨⟨row19704 h.agree (rest t A B), row19705 h.agree (rest t A B)⟩, ⟨row19739 h.agree (rest t A B), row19790 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19791 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19792 h.agree (rest t A B)⟩, ⟨row19793 h.agree (rest t A B), row19798 h.agree (rest t A B)⟩⟩, ⟨⟨row19799 h.agree (rest t A B), row19859 h.agree (rest t A B)⟩, ⟨row19861 h.agree (rest t A B), row19864 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19865 h.agree (rest t A B), row19871 h.agree (rest t A B)⟩, ⟨row19872 h.agree (rest t A B), row19877 h.agree (rest t A B)⟩⟩, ⟨⟨row19946 h.agree (rest t A B), row19947 h.agree (rest t A B)⟩, ⟨row19949 h.agree (rest t A B), row20024 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20025 h.agree (rest t A B), row20027 h.agree (rest t A B)⟩, ⟨row20108 h.agree (rest t A B), row20109 h.agree (rest t A B)⟩⟩, ⟨⟨row20111 h.agree (rest t A B), row20183 h.agree (rest t A B)⟩, ⟨row20185 h.agree (rest t A B), row20189 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20191 h.agree (rest t A B), row20192 h.agree (rest t A B)⟩, ⟨row20195 h.agree (rest t A B), row20196 h.agree (rest t A B)⟩⟩, ⟨⟨row20197 h.agree (rest t A B), row20280 h.agree (rest t A B)⟩, ⟨row20281 h.agree (rest t A B), row20282 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row20283 h.agree (rest t A B), row20285 h.agree (rest t A B)⟩, ⟨row20291 h.agree (rest t A B), row20350 h.agree (rest t A B)⟩⟩, ⟨⟨row20351 h.agree (rest t A B), row20355 h.agree (rest t A B)⟩, ⟨row20362 h.agree (rest t A B), row20363 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20448 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20449 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20450 h.agree (rest t A B), row20451 h.agree (rest t A B)⟩⟩, ⟨⟨row20456 h.agree (rest t A B), row20457 h.agree (rest t A B)⟩, ⟨row20516 h.agree (rest t A B), row20517 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20518 h.agree (rest t A B), row20519 h.agree (rest t A B)⟩, ⟨row20590 h.agree (rest t A B), row20591 h.agree (rest t A B)⟩⟩, ⟨⟨row20592 h.agree (rest t A B), row20593 h.agree (rest t A B)⟩, ⟨row20603 h.agree (rest t A B), row20613 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20682 h.agree (rest t A B), row20683 h.agree (rest t A B)⟩, ⟨row20685 h.agree (rest t A B), row20764 h.agree (rest t A B)⟩⟩, ⟨⟨row20765 h.agree (rest t A B), row20766 h.agree (rest t A B)⟩, ⟨row20767 h.agree (rest t A B), row20822 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20823 h.agree (rest t A B), row20825 h.agree (rest t A B)⟩, ⟨row20889 h.agree (rest t A B), row20890 h.agree (rest t A B)⟩⟩, ⟨⟨row20891 h.agree (rest t A B), row20895 h.agree (rest t A B)⟩, ⟨row20901 h.agree (rest t A B), row20978 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20979 h.agree (rest t A B), row20988 h.agree (rest t A B)⟩, ⟨row20989 h.agree (rest t A B), row21066 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21067 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21068 h.agree (rest t A B)⟩, ⟨row21069 h.agree (rest t A B), row21074 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21075 h.agree (rest t A B), row21084 h.agree (rest t A B)⟩, ⟨row21134 h.agree (rest t A B), row21135 h.agree (rest t A B)⟩⟩, ⟨⟨row21137 h.agree (rest t A B), row21141 h.agree (rest t A B)⟩, ⟨row21142 h.agree (rest t A B), row21153 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21155 h.agree (rest t A B), row21223 h.agree (rest t A B)⟩, ⟨row21224 h.agree (rest t A B), row21225 h.agree (rest t A B)⟩⟩, ⟨⟨row21300 h.agree (rest t A B), row21301 h.agree (rest t A B)⟩, ⟨row21302 h.agree (rest t A B), row21303 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row21382 h.agree (rest t A B), row21383 h.agree (rest t A B)⟩, ⟨row21384 h.agree (rest t A B), row21440 h.agree (rest t A B)⟩⟩, ⟨⟨row21441 h.agree (rest t A B), row21443 h.agree (rest t A B)⟩, ⟨row21449 h.agree (rest t A B), row21455 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21457 h.agree (rest t A B), row21530 h.agree (rest t A B)⟩, ⟨row21531 h.agree (rest t A B), row21533 h.agree (rest t A B)⟩⟩, ⟨⟨row21598 h.agree (rest t A B), row21606 h.agree (rest t A B)⟩, ⟨row21607 h.agree (rest t A B), row21684 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row21685 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c21686 h⟩, ⟨c21687 h, c21688⟩⟩, ⟨⟨c21689, c21690⟩, ⟨c21691, c21693⟩⟩⟩, ⟨⟨⟨c21694, c21702 h⟩, ⟨c21704, c21705⟩⟩, ⟨⟨c21708, c21709⟩, ⟨c21717 h, c21718 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c21719, c21720⟩, ⟨c21721, c21722⟩⟩, ⟨⟨c21724, c21725⟩, ⟨c21728, c21729 h⟩⟩⟩, ⟨⟨⟨c21730, c21731 h⟩, ⟨c21732, c21733 h⟩⟩, ⟨⟨c21734, c21735⟩, ⟨c21736, c21739⟩⟩⟩⟩, ⟨⟨⟨⟨c21740, c21743⟩, ⟨c21744 h, c21745⟩⟩, ⟨⟨c21746 h, c21747⟩, ⟨c21748 h, c21749 h⟩⟩⟩, ⟨⟨⟨c21750, c21751⟩, ⟨c21752, c21753⟩⟩, ⟨⟨c21755, c21759⟩, ⟨c21761, c21763⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c21764 h, c21766⟩, ⟨c21767, c21770⟩⟩, ⟨⟨c21774, c21776⟩, ⟨c21778, c21779 h⟩⟩⟩, ⟨⟨⟨c21780 h, c21783⟩, ⟨c21784, c21795 h⟩⟩, ⟨⟨c21797, c21798⟩, ⟨c21801, c21802⟩⟩⟩⟩, ⟨⟨⟨⟨c21818 h, c21819 h⟩, ⟨c21820, c21821⟩⟩, ⟨⟨c21822, c21823⟩, ⟨c21824, c21825⟩⟩⟩, ⟨⟨⟨c21826, c21827⟩, ⟨c21829, c21831⟩⟩, ⟨⟨c21833, c21834 h⟩, ⟨c21836, c21837⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c21840, c21841⟩, ⟨c21844, c21846⟩⟩, ⟨⟨c21848, c21849 h⟩, ⟨c21850 h, c21851⟩⟩⟩, ⟨⟨⟨c21852, c21853⟩, ⟨c21854, c21856⟩⟩, ⟨⟨c21858, c21860⟩, ⟨c21862, c21864⟩⟩⟩⟩, ⟨⟨⟨⟨c21865 h, c21866⟩, ⟨c21867, c21868⟩⟩, ⟨⟨c21871, c21872⟩, ⟨c21880 h, c21881 h⟩⟩⟩, ⟨⟨⟨c21882, c21884⟩, ⟨c21896 h, c21898⟩⟩, ⟨⟨c21899, c21902⟩, ⟨c21903, c21904⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c21911 h, c21912 h⟩, ⟨c21913, c21914⟩⟩, ⟨⟨c21915, c21916⟩, ⟨c21918, c21920⟩⟩⟩, ⟨⟨⟨c21922, c21924⟩, ⟨c21926, c21927 h⟩⟩, ⟨⟨c21928, c21929⟩, ⟨c21930, c21932⟩⟩⟩⟩, ⟨⟨⟨⟨c21933, c21934⟩, ⟨c21942 h, c21943 h⟩⟩, ⟨⟨c21944 h, c21945 h⟩, ⟨c21950, c21951⟩⟩⟩, ⟨⟨⟨c21954 h, c21957 h⟩, ⟨c21959, c21966⟩⟩, ⟨⟨c21973, c21977⟩, ⟨c21978, c21981⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c21983, c21986⟩, ⟨c21987, c21989⟩⟩, ⟨⟨c21991, c21994 h⟩, ⟨c21995 h, c21996 h⟩⟩⟩, ⟨⟨⟨c21997, c22026⟩, ⟨c22028, c22030⟩⟩, ⟨⟨c22033, c22034⟩, ⟨c22036, c22038⟩⟩⟩⟩, ⟨⟨⟨⟨c22041 h, c22043 h⟩, ⟨c22044, c22072⟩⟩, ⟨⟨c22075, c22077⟩, ⟨c22083, c22085⟩⟩⟩, ⟨⟨⟨c22088 h, c22089 h⟩, ⟨c22090 h, c22091⟩⟩, ⟨⟨c22092, c22095 h⟩, ⟨c22097, c22101 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c22105, c22112⟩, ⟨c22118, c22120⟩⟩, ⟨⟨c22122, c22124⟩, ⟨c22128, c22130⟩⟩⟩, ⟨⟨⟨c22132, c22135 h⟩, ⟨c22136 h, c22232 h⟩⟩, ⟨⟨c22233 h, c22234 h⟩, ⟨c22235 h, c22236 h⟩⟩⟩⟩, ⟨⟨⟨c22237 h, c22332 h⟩, ⟨c22333 h, c22334 h⟩⟩, ⟨⟨c22335 h, c22336 h⟩, c22337 h⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104109
