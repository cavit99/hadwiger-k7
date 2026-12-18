import Section6Pilot.Attach112469
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch13
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112469
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112469 Attach112469 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 645 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,4,6,5⟩
  | 646 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 1
  | 647 => TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 4
  | 648 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,4⟩
  | 651 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,4,6,5⟩
  | 654 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,4⟩
  | 657 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,4⟩
  | 660 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,1,5⟩
  | 661 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,1,5⟩ 4
  | 662 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,1,5⟩ 6
  | 663 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,4⟩
  | 664 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,4⟩ 1
  | 665 => TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,4⟩ 5
  | 666 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,1,5⟩
  | 669 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,3⟩
  | 670 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,3⟩ 0
  | 671 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,3⟩ 2
  | 672 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,0,2⟩
  | 675 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,3⟩
  | 676 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 0
  | 677 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 2
  | 678 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,0,2⟩
  | 679 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,0,2⟩ 3
  | 680 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,0,2⟩ 6
  | 681 => TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,6,2⟩
  | 682 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 0
  | 683 => TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 3
  | 684 => TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,3⟩
  | 685 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,3⟩ 2
  | 686 => TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,3⟩ 6
  | 687 => TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,6,2⟩
  | 688 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,3,6,2⟩ 0
  | 689 => TradeIndex.Arm (family G t B) (family G t A) ⟨0,3,6,2⟩ 3
  | 690 => TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,3⟩
  | 691 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,3⟩ 2
  | 692 => TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,3⟩ 6
  | 693 => endFull t A B {0,2,3} {1,4,5} 6 1
  | 694 => endC1 t B {0,2,3} {1,4,5} 6 1
  | 695 => endC2 t A B {0,2,3} {1,4,5} 6 1 0
  | 696 => endC2 t A B {0,2,3} {1,4,5} 6 1 2
  | 697 => endC2 t A B {0,2,3} {1,4,5} 6 1 3
  | 698 => False
  | 699 => endC3b t A B {0,2,3} {1,4,5} 6 1
  | 700 => ordFull t A {0,2,3} {1,4,5} 6 4
  | 701 => ordFull t A {0,2,3} {1,4,5} 6 5
  | 702 => endFull t B A {0,2,3} {1,4,5} 6 1
  | 703 => endC1 t A {0,2,3} {1,4,5} 6 1
  | 704 => endC2 t B A {0,2,3} {1,4,5} 6 1 0
  | 705 => endC2 t B A {0,2,3} {1,4,5} 6 1 2
  | 706 => endC2 t B A {0,2,3} {1,4,5} 6 1 3
  | 707 => False
  | 708 => endC3b t B A {0,2,3} {1,4,5} 6 1
  | 709 => ordFull t B {0,2,3} {1,4,5} 6 4
  | 710 => ordFull t B {0,2,3} {1,4,5} 6 5
  | 711 => endFull t A B {1,4,5} {0,2,3} 6 0
  | 712 => endC1 t B {1,4,5} {0,2,3} 6 0
  | 713 => endC2 t A B {1,4,5} {0,2,3} 6 0 1
  | 714 => endC2 t A B {1,4,5} {0,2,3} 6 0 4
  | 715 => endC2 t A B {1,4,5} {0,2,3} 6 0 5
  | 716 => False
  | 717 => endC3b t A B {1,4,5} {0,2,3} 6 0
  | 718 => ordFull t A {1,4,5} {0,2,3} 6 2
  | 719 => ordFull t A {1,4,5} {0,2,3} 6 3
  | 720 => endFull t B A {1,4,5} {0,2,3} 6 0
  | 721 => endC1 t A {1,4,5} {0,2,3} 6 0
  | 722 => endC2 t B A {1,4,5} {0,2,3} 6 0 1
  | 723 => endC2 t B A {1,4,5} {0,2,3} 6 0 4
  | 724 => endC2 t B A {1,4,5} {0,2,3} 6 0 5
  | 725 => False
  | 726 => endC3b t B A {1,4,5} {0,2,3} 6 0
  | 727 => ordFull t B {1,4,5} {0,2,3} 6 2
  | 728 => ordFull t B {1,4,5} {0,2,3} 6 3
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach112469.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach112469.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach112469.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach112469.val Selector.valuation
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

private theorem aux645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 645 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,4,6,5⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 645 (by decide)]
  rfl

private theorem aux646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 646 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 646 (by decide)]
  rfl

private theorem aux647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 647 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨1,4,6,5⟩ 4 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 647 (by decide)]
  rfl

private theorem aux648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 648 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,5,1,4⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 648 (by decide)]
  rfl

private theorem aux651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 651 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,4,6,5⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 651 (by decide)]
  rfl

private theorem aux654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 654 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,5,1,4⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 654 (by decide)]
  rfl

private theorem aux657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 657 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,5,6,4⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 657 (by decide)]
  rfl

private theorem aux660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 660 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,4,1,5⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 660 (by decide)]
  rfl

private theorem aux661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 661 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,1,5⟩ 4 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 661 (by decide)]
  rfl

private theorem aux662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 662 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,4,1,5⟩ 6 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 662 (by decide)]
  rfl

private theorem aux663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 663 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,5,6,4⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 663 (by decide)]
  rfl

private theorem aux664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 664 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,4⟩ 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 664 (by decide)]
  rfl

private theorem aux665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 665 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨1,5,6,4⟩ 5 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 665 (by decide)]
  rfl

private theorem aux666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 666 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,4,1,5⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 666 (by decide)]
  rfl

private theorem aux669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 669 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,2,6,3⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 669 (by decide)]
  rfl

private theorem aux670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 670 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,3⟩ 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 670 (by decide)]
  rfl

private theorem aux671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 671 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,2,6,3⟩ 2 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 671 (by decide)]
  rfl

private theorem aux672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 672 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,3,0,2⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 672 (by decide)]
  rfl

private theorem aux675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 675 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,2,6,3⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 675 (by decide)]
  rfl

private theorem aux676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 676 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 676 (by decide)]
  rfl

private theorem aux677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 677 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,2,6,3⟩ 2 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 677 (by decide)]
  rfl

private theorem aux678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 678 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,3,0,2⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 678 (by decide)]
  rfl

private theorem aux679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 679 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,0,2⟩ 3 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 679 (by decide)]
  rfl

private theorem aux680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 680 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,3,0,2⟩ 6 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 680 (by decide)]
  rfl

private theorem aux681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 681 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨0,3,6,2⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 681 (by decide)]
  rfl

private theorem aux682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 682 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 682 (by decide)]
  rfl

private theorem aux683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 683 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨0,3,6,2⟩ 3 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 683 (by decide)]
  rfl

private theorem aux684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 684 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨6,2,0,3⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 684 (by decide)]
  rfl

private theorem aux685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 685 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,3⟩ 2 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 685 (by decide)]
  rfl

private theorem aux686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 686 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨6,2,0,3⟩ 6 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 686 (by decide)]
  rfl

private theorem aux687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 687 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨0,3,6,2⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 687 (by decide)]
  rfl

private theorem aux688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 688 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,3,6,2⟩ 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 688 (by decide)]
  rfl

private theorem aux689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 689 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨0,3,6,2⟩ 3 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 689 (by decide)]
  rfl

private theorem aux690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 690 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨6,2,0,3⟩ := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 690 (by decide)]
  rfl

private theorem aux691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 691 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,3⟩ 2 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 691 (by decide)]
  rfl

private theorem aux692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 692 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨6,2,0,3⟩ 6 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 692 (by decide)]
  rfl

private theorem aux693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 693 ↔ endFull t A B {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 693 (by decide)]
  rfl

private theorem aux694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 694 ↔ endC1 t B {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 694 (by decide)]
  rfl

private theorem aux695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 695 ↔ endC2 t A B {0,2,3} {1,4,5} 6 1 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 695 (by decide)]
  rfl

private theorem aux696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 696 ↔ endC2 t A B {0,2,3} {1,4,5} 6 1 2 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 696 (by decide)]
  rfl

private theorem aux697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 697 ↔ endC2 t A B {0,2,3} {1,4,5} 6 1 3 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 697 (by decide)]
  rfl

private theorem aux698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 698 ↔ False := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 698 (by decide)]
  rfl

private theorem aux699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 699 ↔ endC3b t A B {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 700 ↔ ordFull t A {0,2,3} {1,4,5} 6 4 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 700 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ ordFull t A {0,2,3} {1,4,5} 6 5 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ endFull t B A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ endC1 t A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

private theorem aux704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 704 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 704 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 2 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 706 ↔ endC2 t B A {0,2,3} {1,4,5} 6 1 3 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 706 (by decide)]
  rfl

private theorem aux707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 707 ↔ False := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 707 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ endC3b t B A {0,2,3} {1,4,5} 6 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ ordFull t B {0,2,3} {1,4,5} 6 4 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ ordFull t B {0,2,3} {1,4,5} 6 5 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ endFull t A B {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 712 ↔ endC1 t B {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 712 (by decide)]
  rfl

private theorem aux713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 713 ↔ endC2 t A B {1,4,5} {0,2,3} 6 0 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 713 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ endC2 t A B {1,4,5} {0,2,3} 6 0 4 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ endC2 t A B {1,4,5} {0,2,3} 6 0 5 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ False := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ endC3b t A B {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 718 ↔ ordFull t A {1,4,5} {0,2,3} 6 2 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 718 (by decide)]
  rfl

private theorem aux719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 719 ↔ ordFull t A {1,4,5} {0,2,3} 6 3 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 719 (by decide)]
  rfl

private theorem aux720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 720 ↔ endFull t B A {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 720 (by decide)]
  rfl

private theorem aux721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 721 ↔ endC1 t A {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 721 (by decide)]
  rfl

private theorem aux722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 722 ↔ endC2 t B A {1,4,5} {0,2,3} 6 0 1 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 722 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ endC2 t B A {1,4,5} {0,2,3} 6 0 4 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 724 ↔ endC2 t B A {1,4,5} {0,2,3} 6 0 5 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 724 (by decide)]
  rfl

private theorem aux725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 725 ↔ False := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 725 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ endC3b t B A {1,4,5} {0,2,3} 6 0 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 727 ↔ ordFull t B {1,4,5} {0,2,3} 6 2 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 727 (by decide)]
  rfl

private theorem aux728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 728 ↔ ordFull t B {1,4,5} {0,2,3} 6 3 := by
  unfold v Attach112469.val Selector.valuation
  rw [Membership.selector 728 (by decide)]
  rfl

private theorem c18664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,5,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 1 → ¬ v t A B 645 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,4,6,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux645.mpr h3)

private theorem c18667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 2, 2, 1, 3, 4] (TradeIndex.paint ⟨1,4,6,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux645.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 2, 1, 3, 3] (TradeIndex.paint ⟨1,4,6,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux645.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 646 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux646.mp p).1)

private theorem c18677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 5 → False := by
  intro p deny
  exact deny ((litPat false 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.armFace ⟨1,4,6,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux647.mp p).1)

private theorem c18679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 646 → ¬ v t A B 647 → ¬ v t A B 75 → False := by
  intro p n0 n1 nb
  rcases (aux645.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux646.mpr hp)
  · exact n1 (aux647.mpr hq)

private theorem c18680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 6 → ¬ v t A B 648 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face ⟨6,5,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux648.mpr h3)

private theorem c18682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 2, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c18686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 2, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 2, 0, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux648.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c18695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 76 → ¬ v t A B 83 → ¬ v t A B 77 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 76 → ¬ v t A B 83 → ¬ v t A B 75 → ¬ v t A B 651 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,4,6,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,6,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,4,6,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux651.mpr h3)

private theorem c18699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨1,4,6,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux651.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 76 → ¬ v t A B 77 → ¬ v t A B 80 → ¬ v t A B 654 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,5,1,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.face ⟨6,5,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,5,1,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux654.mpr h3)

private theorem c18713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 2, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c18717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 2, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 2, 0, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 654 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨6,5,1,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux654.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c18726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 4 → ¬ v t A B 8 → ¬ v t A B 5 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 4 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 657 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux657.mpr h3)

private theorem c18728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 5 → False := by
  intro p deny
  exact deny ((litPat false 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux657.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 2, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux657.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux657.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 4 → ¬ v t A B 5 → ¬ v t A B 6 → ¬ v t A B 660 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,1,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face ⟨6,4,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux660.mpr h3)

private theorem c18744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 2, 2, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux660.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux660.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux660.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c18748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux660.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 2, 0, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux660.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat false 16 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux660.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c18752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 661 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.armFace ⟨6,4,1,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux661.mp p).1)

private theorem c18754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 662 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨6,4,1,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux662.mp p).1)

private theorem c18756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 661 → ¬ v t A B 662 → ¬ v t A B 80 → False := by
  intro p n0 n1 nb
  rcases (aux660.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux662.mpr hp)
  · exact n0 (aux661.mpr hq)

private theorem c18757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 78 → ¬ v t A B 82 → ¬ v t A B 79 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 78 → ¬ v t A B 82 → ¬ v t A B 75 → ¬ v t A B 663 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,5,6,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 1, 0, 0, 2, 3, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux663.mpr h3)

private theorem c18759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 663 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat true 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux663.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 663 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 2, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux663.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 663 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat true 17 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨1,5,6,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux663.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c18764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 663 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨1,5,6,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux663.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 664 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 1, 0, 0, 2, 2, 3] (TradeIndex.armFace ⟨1,5,6,4⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux664.mp p).1)

private theorem c18769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 664 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 13 18) (fun q => TradeIndex.armTest ⟨1,5,6,4⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 2, 3] (by decide +kernel) (aux664.mp p).2

private theorem c18770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 1, 0, 0, 1, 2, 3] (TradeIndex.armFace ⟨1,5,6,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux665.mp p).1)

private theorem c18771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 665 → ¬ v t A B 1 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 13 48) (fun q => TradeIndex.armTest ⟨1,5,6,4⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 6, 7] (by decide +kernel) (aux665.mp p).2

private theorem c18772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 663 → ¬ v t A B 664 → ¬ v t A B 665 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux663.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨1,5,6,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux664.mpr hp)
  · exact n1 (aux665.mpr hq)

private theorem c18773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 78 → ¬ v t A B 79 → ¬ v t A B 80 → ¬ v t A B 666 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,4,1,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 0, 0, 2, 1, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 4 [0, 1, 0, 0, 2, 1, 3] (TradeIndex.face ⟨6,4,1,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 5 [0, 1, 0, 0, 2, 2, 2] (TradeIndex.face ⟨6,4,1,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux666.mpr h3)

private theorem c18775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 2, 2, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux666.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux666.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux666.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c18779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 2, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux666.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 2, 0, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux666.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 1, 0, 2, 3, 1, 3] (TradeIndex.paint ⟨6,4,1,5⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux666.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c18788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 11 → ¬ v t A B 57 → ¬ v t A B 12 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,6⟩) h (by decide) (by decide)
    ((litPat false 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 56 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 11 → ¬ v t A B 57 → ¬ v t A B 1 → ¬ v t A B 669 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 56 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux669.mpr h3)

private theorem c18790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat false 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.paint ⟨0,2,6,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat false 17 [0, 1, 0, 2, 3, 1, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c18795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux670.mp p).1)

private theorem c18801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 671 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux671.mp p).1)

private theorem c18803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 670 → ¬ v t A B 671 → ¬ v t A B 75 → False := by
  intro p n0 n1 nb
  rcases (aux669.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux670.mpr hp)
  · exact n1 (aux671.mpr hq)

private theorem c18804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 11 → ¬ v t A B 12 → ¬ v t A B 41 → ¬ v t A B 672 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,0,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face ⟨6,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 40 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux672.mpr h3)

private theorem c18805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.paint ⟨6,3,0,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 2, 3, 4, 1, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c18808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 3, 1, 4, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c18810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 1, 0, 2, 3, 1, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c18812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c18819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 85 → ¬ v t A B 131 → ¬ v t A B 86 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 56 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 85 → ¬ v t A B 131 → ¬ v t A B 75 → ¬ v t A B 675 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,2,6,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 56 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,6,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux675.mpr h3)

private theorem c18821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.paint ⟨0,2,6,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat true 14 [0, 1, 0, 2, 1, 3, 4] (TradeIndex.paint ⟨0,2,6,3⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c18825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat true 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.paint ⟨0,2,6,3⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c18826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨0,2,6,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨0,2,6,3⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c18830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux676.mp p).1)

private theorem c18832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.armFace ⟨0,2,6,3⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux677.mp p).1)

private theorem c18834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 676 → ¬ v t A B 677 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux675.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,2,6,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux676.mpr hp)
  · exact n1 (aux677.mpr hq)

private theorem c18835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 85 → ¬ v t A B 86 → ¬ v t A B 115 → ¬ v t A B 678 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,3,0,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.face ⟨6,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 40 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux678.mpr h3)

private theorem c18837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 67 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 2, 3, 4, 1, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c18839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 3, 1, 4, 3] (TradeIndex.paint ⟨6,3,0,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c18840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat true 10 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.paint ⟨6,3,0,2⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c18841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 1, 0, 2, 3, 1, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c18843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨6,3,0,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c18846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 679 → ¬ v t A B 1 → ¬ v t A B 41 → ¬ v t A B 42 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 50 12) (fun q => TradeIndex.armTest ⟨6,3,0,2⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 41, 42] (by decide +kernel) (aux679.mp p).2

private theorem c18848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 680 → ¬ v t A B 26 → ¬ v t A B 41 → ¬ v t A B 56 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 50 68) (fun q => TradeIndex.armTest ⟨6,3,0,2⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [26, 41, 56] (by decide +kernel) (aux680.mp p).2

private theorem c18849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 679 → ¬ v t A B 680 → ¬ v t A B 41 → False := by
  intro p n0 n1 nb
  rcases (aux678.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 40 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,3,0,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux680.mpr hp)
  · exact n0 (aux679.mpr hq)

private theorem c18850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 26 → ¬ v t A B 56 → ¬ v t A B 27 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,6⟩) h (by decide) (by decide)
    ((litPat false 25 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 55 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 26 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 26 → ¬ v t A B 56 → ¬ v t A B 1 → ¬ v t A B 681 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,6,2⟩) h (by decide) (by decide +kernel)
    ((litPat false 25 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 55 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux681.mpr h3)

private theorem c18853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 2, 0, 3, 1, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c18855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c18857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 31 → False := by
  intro p deny
  exact deny ((litPat false 30 [0, 1, 2, 0, 3, 1, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c18859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c18862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 682 → ¬ v t A B 75 → ¬ v t A B 85 → ¬ v t A B 86 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 50 5) (fun q => TradeIndex.armTest ⟨0,3,6,2⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [75, 85, 86] (by decide +kernel) (aux682.mp p).2

private theorem c18864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 683 → ¬ v t A B 75 → ¬ v t A B 115 → ¬ v t A B 116 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 50 12) (fun q => TradeIndex.armTest ⟨0,3,6,2⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [75, 115, 116] (by decide +kernel) (aux683.mp p).2

private theorem c18865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 682 → ¬ v t A B 683 → ¬ v t A B 75 → False := by
  intro p n0 n1 nb
  rcases (aux681.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux682.mpr hp)
  · exact n1 (aux683.mpr hq)

private theorem c18866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 26 → ¬ v t A B 27 → ¬ v t A B 41 → ¬ v t A B 684 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,3⟩) h (by decide) (by decide +kernel)
    ((litPat false 25 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 26 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face ⟨6,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 40 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux684.mpr h3)

private theorem c18868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat false 62 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c18872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 31 → False := by
  intro p deny
  exact deny ((litPat false 30 [0, 1, 2, 0, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c18876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 685 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.armFace ⟨6,2,0,3⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux685.mp p).1)

private theorem c18878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨6,2,0,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux686.mp p).1)

private theorem c18880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 685 → ¬ v t A B 686 → ¬ v t A B 115 → False := by
  intro p n0 n1 nb
  rcases (aux684.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 40 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux686.mpr hp)
  · exact n0 (aux685.mpr hq)

private theorem c18881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 100 → ¬ v t A B 130 → ¬ v t A B 101 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 25 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 55 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 26 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 100 → ¬ v t A B 130 → ¬ v t A B 75 → ¬ v t A B 687 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨0,3,6,2⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 25 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 55 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux687.mpr h3)

private theorem c18883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.paint ⟨0,3,6,2⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 110 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨0,3,6,2⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 688 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,3,6,2⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux688.mp p).1)

private theorem c18894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 689 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 11 [0, 1, 0, 2, 1, 1, 3] (TradeIndex.armFace ⟨0,3,6,2⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux689.mp p).1)

private theorem c18896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 688 → ¬ v t A B 689 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux687.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 0, 0, 1, 1, 2] (TradeIndex.face ⟨0,3,6,2⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux688.mpr hp)
  · exact n1 (aux689.mpr hq)

private theorem c18897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 100 → ¬ v t A B 101 → ¬ v t A B 115 → ¬ v t A B 690 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨6,2,0,3⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 25 [0, 1, 2, 0, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 26 [0, 1, 2, 0, 1, 1, 3] (TradeIndex.face ⟨6,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 40 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux690.mpr h3)

private theorem c18898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 3, 1, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat true 66 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 2, 3, 4, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c18903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 30 [0, 1, 2, 0, 3, 1, 2] (TradeIndex.paint ⟨6,2,0,3⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c18907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 691 → ¬ v t A B 131 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.armFace ⟨6,2,0,3⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux691.mp p).1)

private theorem c18909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 692 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 2, 2, 1, 1, 3] (TradeIndex.armFace ⟨6,2,0,3⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux692.mp p).1)

private theorem c18911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 691 → ¬ v t A B 692 → ¬ v t A B 41 → False := by
  intro p n0 n1 nb
  rcases (aux690.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 40 [0, 1, 2, 2, 1, 1, 2] (TradeIndex.face ⟨6,2,0,3⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux692.mpr hp)
  · exact n0 (aux691.mpr hq)

private theorem c18912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 1 → ¬ v t A B 5 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 4 2 {0,2,3} {1,4,5} 6 1 4 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c18913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 75 → ¬ v t A B 79 → ¬ v t A B 77 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 4 2 {0,2,3} {1,4,5} 6 1 4 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 2, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c18914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 1 → ¬ v t A B 27 → ¬ v t A B 12 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 26 11 {1,4,5} {0,2,3} 6 0 2 3
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 1, 3] rfl (by decide +kernel))

private theorem c18915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 75 → ¬ v t A B 101 → ¬ v t A B 86 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 26 11 {1,4,5} {0,2,3} 6 0 2 3
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 0, 1, 1, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 1, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 1, 3] rfl (by decide +kernel))

private theorem c18920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux693.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 694 → ¬ v t A B 80 → False := by
  intro p deny
  have mem := aux694.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = {4,5,6} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 695 → ¬ v t A B 80 → ¬ v t A B 124 → False := by
  intro p
  have hw := (aux695.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 0 = Joint.decode 12 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 112 12 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 12 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [80, 124] (by decide +kernel) hw

private theorem c18926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := (aux696.mp p).2.1
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 697 → ¬ v t A B 80 → ¬ v t A B 94 → False := by
  intro p
  have hw := (aux697.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 3 = Joint.decode 5 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 112 5 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [80, 94] (by decide +kernel) hw

private theorem c18934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 698 → ¬ v t A B 27 → False := by
  intro p; exact (aux698.mp p).elim

private theorem c18941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := ((aux699.mp p).1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 694 → ¬ v t A B 695 → ¬ v t A B 696 → ¬ v t A B 697 → ¬ v t A B 698 → ¬ v t A B 699 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux693.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux694.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,3} : Finset V), d = 0 ∨ d = 2 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux695.mpr h2)
    · exact n2b (aux696.mpr h2)
    · exact n2c (aux697.mpr h2)
  · exact n3b (aux699.mpr h3)

private theorem c18951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := ((aux700.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux700.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux701.mp p).1
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {0,2,3} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := ((aux701.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := ((aux701.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 1 → ¬ v t A B 693 → ¬ v t A B 700 → ¬ v t A B 701 → ¬ v t A B 7 → False := by
  intro p na693 na700 na701 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth false 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na693 (aux693.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na700 (aux700.mpr hand)
    · exact na701 (aux701.mpr hand)

private theorem c18966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 1 → ¬ v t A B 693 → ¬ v t A B 700 → ¬ v t A B 701 → ¬ v t A B 3 → False := by
  intro p na693 na700 na701 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {0,2,3} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na693 (aux693.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na700 (aux700.mpr hand)
    · exact na701 (aux701.mpr hand)

private theorem c18967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := (aux702.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := aux703.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = {4,5,6} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 704 → ¬ v t A B 6 → ¬ v t A B 50 → False := by
  intro p
  have hw := (aux704.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 0 = Joint.decode 12 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 12 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 12 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [6, 50] (by decide +kernel) hw

private theorem c18974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 705 → ¬ v t A B 6 → ¬ v t A B 35 → False := by
  intro p
  have hw := (aux705.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 2 = Joint.decode 9 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 9 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [6, 35] (by decide +kernel) hw

private theorem c18976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 706 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := (aux706.mp p).2.1
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 706 → ¬ v t A B 6 → ¬ v t A B 20 → False := by
  intro p
  have hw := (aux706.mp p).2.2
  rw [show insert (6 : V) (({1,4,5} : Finset V).erase 1) = Joint.decode 112 by decide,
      show ({0,2,3} : Finset V).erase 3 = Joint.decode 5 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 5 2)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [6, 20] (by decide +kernel) hw

private theorem c18983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 86 → False := by
  intro p; exact (aux707.mp p).elim

private theorem c18990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux708.mp p).1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 703 → ¬ v t A B 704 → ¬ v t A B 705 → ¬ v t A B 706 → ¬ v t A B 707 → ¬ v t A B 708 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux702.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux703.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,3} : Finset V), d = 0 ∨ d = 2 ∨ d = 3 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux704.mpr h2)
    · exact n2b (aux705.mpr h2)
    · exact n2c (aux706.mpr h2)
  · exact n3b (aux708.mpr h3)

private theorem c18996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux709.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 41 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := ((aux709.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux709.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := (aux710.mp p).1
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {0,2,3} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux710.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 41 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := ((aux710.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {0,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux710.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {0,2} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 75 → ¬ v t A B 702 → ¬ v t A B 709 → ¬ v t A B 710 → ¬ v t A B 81 → False := by
  intro p na702 na709 na710 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth true 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na702 (aux702.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na709 (aux709.mpr hand)
    · exact na710 (aux710.mpr hand)

private theorem c19012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 75 → ¬ v t A B 702 → ¬ v t A B 709 → ¬ v t A B 710 → ¬ v t A B 79 → False := by
  intro p na702 na709 na710 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth true 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {0,2,3} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na702 (aux702.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na709 (aux709.mpr hand)
    · exact na710 (aux710.mpr hand)

private theorem c19013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 75 → ¬ v t A B 702 → ¬ v t A B 709 → ¬ v t A B 710 → ¬ v t A B 77 → False := by
  intro p na702 na709 na710 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {1,4,5} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {0,2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {0,2,3} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na702 (aux702.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 6 j ≠ true → j = 4 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na709 (aux709.mpr hand)
    · exact na710 (aux710.mpr hand)

private theorem c19014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 42 → False := by
  intro p deny
  have mem := (aux711.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth false 41 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := aux712.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = {2,3,6} by decide] at mem
  exact deny ((litBoth true 40 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 713 → ¬ v t A B 115 → ¬ v t A B 123 → False := by
  intro p
  have hw := (aux713.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 1 = Joint.decode 48 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 76 48 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 48 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [115, 123] (by decide +kernel) hw

private theorem c19020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := (aux714.mp p).2.1
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 714 → ¬ v t A B 115 → ¬ v t A B 120 → False := by
  intro p
  have hw := (aux714.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 4 = Joint.decode 34 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 76 34 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 34 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [115, 120] (by decide +kernel) hw

private theorem c19023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux715.mp p).2.1
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 715 → ¬ v t A B 115 → ¬ v t A B 117 → False := by
  intro p
  have hw := (aux715.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 5 = Joint.decode 18 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 76 18 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 18 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [115, 117] (by decide +kernel) hw

private theorem c19028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 5 → False := by
  intro p; exact (aux716.mp p).elim

private theorem c19030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 3 → False := by
  intro p; exact (aux716.mp p).elim

private theorem c19035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux717.mp p).1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux717.mp p).1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 712 → ¬ v t A B 713 → ¬ v t A B 714 → ¬ v t A B 715 → ¬ v t A B 716 → ¬ v t A B 717 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux711.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux712.mpr h1)
  · have hcases : ∀ d ∈ ({1,4,5} : Finset V), d = 1 ∨ d = 4 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux713.mpr h2)
    · exact n2b (aux714.mpr h2)
    · exact n2c (aux715.mpr h2)
  · exact n3b (aux717.mpr h3)

private theorem c19042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := (aux718.mp p).1
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth false 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {1,4,5} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux718.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux718.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 718 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux718.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 719 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := (aux719.mp p).1
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 719 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux719.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 719 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux719.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 719 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux719.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 1 → ¬ v t A B 711 → ¬ v t A B 718 → ¬ v t A B 719 → ¬ v t A B 42 → False := by
  intro p na711 na718 na719 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth false 41 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na711 (aux711.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na718 (aux718.mpr hand)
    · exact na719 (aux719.mpr hand)

private theorem c19059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 1 → ¬ v t A B 711 → ¬ v t A B 718 → ¬ v t A B 719 → ¬ v t A B 27 → False := by
  intro p na711 na718 na719 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth false 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {1,4,5} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na711 (aux711.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na718 (aux718.mpr hand)
    · exact na719 (aux719.mpr hand)

private theorem c19060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 1 → ¬ v t A B 711 → ¬ v t A B 718 → ¬ v t A B 719 → ¬ v t A B 12 → False := by
  intro p na711 na718 na719 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 1, 0, 2, 1, 1, 3] rfl {1,4,5} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na711 (aux711.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na718 (aux718.mpr hand)
    · exact na719 (aux719.mpr hand)

private theorem c19061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := (aux720.mp p).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 41 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 721 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := aux721.mp p
  unfold endC1 at mem
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = {2,3,6} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 722 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := (aux722.mp p).1
  rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide,
      show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 50 (by decide) [0, 1, 2, 2, 3, 3, 4] rfl {4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 722 → ¬ v t A B 41 → ¬ v t A B 49 → False := by
  intro p
  have hw := (aux722.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 1 = Joint.decode 48 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 76 48 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 48 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [41, 49] (by decide +kernel) hw

private theorem c19066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := (aux723.mp p).1
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide,
      show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 2, 2, 3, 1, 4] rfl {1,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 723 → ¬ v t A B 41 → ¬ v t A B 46 → False := by
  intro p
  have hw := (aux723.mp p).2.2
  rw [show insert (6 : V) (({0,2,3} : Finset V).erase 0) = Joint.decode 76 by decide,
      show ({1,4,5} : Finset V).erase 4 = Joint.decode 34 by decide,
      show ({0} : Finset V) = Joint.decode 1 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 76 34 1)
    (fun q => Joint.decode 76 ∈ q ∧ (∃ s ∈ q, Joint.decode 34 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 76).Nonempty ∧ (s ∩ Joint.decode 1).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [41, 46] (by decide +kernel) hw

private theorem c19070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := (aux724.mp p).2.1
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 77 → False := by
  intro p; exact (aux725.mp p).elim

private theorem c19084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux726.mp p).1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 721 → ¬ v t A B 722 → ¬ v t A B 723 → ¬ v t A B 724 → ¬ v t A B 725 → ¬ v t A B 726 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux720.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux721.mpr h1)
  · have hcases : ∀ d ∈ ({1,4,5} : Finset V), d = 1 ∨ d = 4 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux722.mpr h2)
    · exact n2b (aux723.mpr h2)
    · exact n2c (aux724.mpr h2)
  · exact n3b (aux726.mpr h3)

private theorem c19089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := (aux727.mp p).1
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth true 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {1,4,5} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := ((aux727.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux727.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := ((aux728.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 1, 0, 0, 2, 1, 3] rfl {1,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux728.mp p).2.1 5 (by decide)).2
  rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 0, 0, 1, 2, 3] rfl {1,4} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 75 → ¬ v t A B 720 → ¬ v t A B 727 → ¬ v t A B 728 → ¬ v t A B 116 → False := by
  intro p na720 na727 na728 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth true 41 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na720 (aux720.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na727 (aux727.mpr hand)
    · exact na728 (aux728.mpr hand)

private theorem c19106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 75 → ¬ v t A B 720 → ¬ v t A B 727 → ¬ v t A B 728 → ¬ v t A B 101 → False := by
  intro p na720 na727 na728 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,5} {0,2,3} 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 0, 0, 1, 1, 2] rfl {1,4,5} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth true 26 (by decide) [0, 1, 2, 0, 1, 1, 3] rfl {1,4,5} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j = true → (∀ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 6 u ≠ true) → j = 0 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na720 (aux720.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 6 j ≠ true → j = 2 ∨ j = 3 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na727 (aux727.mpr hand)
    · exact na728 (aux728.mpr hand)

private theorem c19202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 6 → ¬ v t A B 50 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth false 49 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true) j hj)

private theorem c19203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 6 → ¬ v t A B 35 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth false 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true) j hj)

private theorem c19204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 6 → ¬ v t A B 20 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth false 19 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true) j hj)

private theorem c19205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 80 → ¬ v t A B 124 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
    exact deny ((litBoth true 49 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true) j hj)

private theorem c19206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 80 → ¬ v t A B 109 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth true 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true) j hj)

private theorem c19207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 80 → ¬ v t A B 94 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 5 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth true 19 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 112469 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 112469 1 j = true) j hj)

private theorem c19302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 41 → ¬ v t A B 49 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 40 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth false 48 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true) j hj)

private theorem c19303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 41 → ¬ v t A B 46 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 40 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth false 45 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true) j hj)

private theorem c19304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 41 → ¬ v t A B 43 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 40 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth false 42 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true) j hj)

private theorem c19305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 115 → ¬ v t A B 123 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 40 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
    exact deny ((litBoth true 48 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true) j hj)

private theorem c19306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 115 → ¬ v t A B 120 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 40 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth true 45 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true) j hj)

private theorem c19307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112469) : v t A B 115 → ¬ v t A B 117 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 40 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth true 42 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112469 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112469 0 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112469 i j = true) : False := by
  have agree : Realizes G t 112469 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112469 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R112469.unsat (v t A B) (show R112469.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 11 (by decide), no 12 (by decide)⟩⟩, ⟨⟨no 13 (by decide), no 14 (by decide)⟩, ⟨no 15 (by decide), no 16 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 17 (by decide), no 18 (by decide)⟩, ⟨no 19 (by decide), no 20 (by decide)⟩⟩, ⟨⟨no 22 (by decide), no 23 (by decide)⟩, ⟨no 25 (by decide), no 26 (by decide)⟩⟩⟩, ⟨⟨⟨no 27 (by decide), no 28 (by decide)⟩, ⟨no 29 (by decide), no 30 (by decide)⟩⟩, ⟨⟨no 31 (by decide), no 32 (by decide)⟩, ⟨no 33 (by decide), no 34 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 35 (by decide), no 37 (by decide)⟩, ⟨no 38 (by decide), no 40 (by decide)⟩⟩, ⟨⟨no 41 (by decide), no 42 (by decide)⟩, ⟨no 43 (by decide), no 44 (by decide)⟩⟩⟩, ⟨⟨⟨no 45 (by decide), no 46 (by decide)⟩, ⟨no 47 (by decide), no 48 (by decide)⟩⟩, ⟨⟨no 49 (by decide), no 50 (by decide)⟩, ⟨no 52 (by decide), no 53 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 55 (by decide), no 56 (by decide)⟩, ⟨no 59 (by decide), no 62 (by decide)⟩⟩, ⟨⟨no 63 (by decide), no 66 (by decide)⟩, ⟨no 67 (by decide), row344 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row345 h.agree (rest t A B), row348 h.agree (rest t A B)⟩, ⟨row349 h.agree (rest t A B), row355 h.agree (rest t A B)⟩⟩, ⟨⟨row366 h.agree (rest t A B), row367 h.agree (rest t A B)⟩, ⟨row410 h.agree (rest t A B), row412 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row413 h.agree (rest t A B), row418 h.agree (rest t A B)⟩, ⟨row419 h.agree (rest t A B), row421 h.agree (rest t A B)⟩⟩, ⟨⟨row428 h.agree (rest t A B), row429 h.agree (rest t A B)⟩, ⟨row439 h.agree (rest t A B), row542 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row543 h.agree (rest t A B), row544 h.agree (rest t A B)⟩, ⟨row545 h.agree (rest t A B), row554 h.agree (rest t A B)⟩⟩, ⟨⟨row555 h.agree (rest t A B), row556 h.agree (rest t A B)⟩, ⟨row557 h.agree (rest t A B), row572 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row604 h.agree (rest t A B), row605 h.agree (rest t A B)⟩, ⟨row606 h.agree (rest t A B), row607 h.agree (rest t A B)⟩⟩, ⟨⟨row610 h.agree (rest t A B), row611 h.agree (rest t A B)⟩, ⟨row620 h.agree (rest t A B), row621 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row622 h.agree (rest t A B), row623 h.agree (rest t A B)⟩, ⟨row684 h.agree (rest t A B), row685 h.agree (rest t A B)⟩⟩, ⟨⟨row686 h.agree (rest t A B), row687 h.agree (rest t A B)⟩, ⟨row696 h.agree (rest t A B), row697 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row698 h.agree (rest t A B), row699 h.agree (rest t A B)⟩, ⟨row746 h.agree (rest t A B), row747 h.agree (rest t A B)⟩⟩, ⟨⟨row748 h.agree (rest t A B), row749 h.agree (rest t A B)⟩, ⟨row752 h.agree (rest t A B), row753 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row762 h.agree (rest t A B), row763 h.agree (rest t A B)⟩, ⟨row764 h.agree (rest t A B), row765 h.agree (rest t A B)⟩⟩, ⟨⟨row786 h.agree (rest t A B), row826 h.agree (rest t A B)⟩, ⟨row827 h.agree (rest t A B), row832 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row833 h.agree (rest t A B), row863 h.agree (rest t A B)⟩, ⟨row864 h.agree (rest t A B), row892 h.agree (rest t A B)⟩⟩, ⟨⟨row893 h.agree (rest t A B), row894 h.agree (rest t A B)⟩, ⟨row895 h.agree (rest t A B), row901 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row902 h.agree (rest t A B), row903 h.agree (rest t A B)⟩, ⟨row904 h.agree (rest t A B), row905 h.agree (rest t A B)⟩⟩, ⟨⟨row942 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row943 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row944 h.agree (rest t A B), row945 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row952 h.agree (rest t A B), row953 h.agree (rest t A B)⟩, ⟨row998 h.agree (rest t A B), row999 h.agree (rest t A B)⟩⟩, ⟨⟨row1002 h.agree (rest t A B), row1003 h.agree (rest t A B)⟩, ⟨row1021 h.agree (rest t A B), row1036 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1079 h.agree (rest t A B), row1081 h.agree (rest t A B)⟩, ⟨row1084 h.agree (rest t A B), row1085 h.agree (rest t A B)⟩⟩, ⟨⟨row1156 h.agree (rest t A B), row1157 h.agree (rest t A B)⟩, ⟨row1159 h.agree (rest t A B), row1169 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1171 h.agree (rest t A B), row1173 h.agree (rest t A B)⟩, ⟨row1234 h.agree (rest t A B), row1235 h.agree (rest t A B)⟩⟩, ⟨⟨row1239 h.agree (rest t A B), row1257 h.agree (rest t A B)⟩, ⟨row1312 h.agree (rest t A B), row1313 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1314 h.agree (rest t A B), row1315 h.agree (rest t A B)⟩, ⟨row1321 h.agree (rest t A B), row1323 h.agree (rest t A B)⟩⟩, ⟨⟨row1330 h.agree (rest t A B), row1331 h.agree (rest t A B)⟩, ⟨row1449 h.agree (rest t A B), row1450 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1451 h.agree (rest t A B), row1463 h.agree (rest t A B)⟩, ⟨row1472 h.agree (rest t A B), row1477 h.agree (rest t A B)⟩⟩, ⟨⟨row1478 h.agree (rest t A B), row1525 h.agree (rest t A B)⟩, ⟨row1526 h.agree (rest t A B), row1530 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1531 h.agree (rest t A B), row1543 h.agree (rest t A B)⟩, ⟨row1563 h.agree (rest t A B), row1604 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1605 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1606 h.agree (rest t A B)⟩, ⟨row1607 h.agree (rest t A B), row1614 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1615 h.agree (rest t A B), row1660 h.agree (rest t A B)⟩, ⟨row1661 h.agree (rest t A B), row1663 h.agree (rest t A B)⟩⟩, ⟨⟨row1665 h.agree (rest t A B), row1680 h.agree (rest t A B)⟩, ⟨row1681 h.agree (rest t A B), row1740 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1741 h.agree (rest t A B), row1743 h.agree (rest t A B)⟩, ⟨row1744 h.agree (rest t A B), row1746 h.agree (rest t A B)⟩⟩, ⟨⟨row1747 h.agree (rest t A B), row1755 h.agree (rest t A B)⟩, ⟨row1818 h.agree (rest t A B), row1819 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1821 h.agree (rest t A B), row1828 h.agree (rest t A B)⟩, ⟨row1831 h.agree (rest t A B), row1832 h.agree (rest t A B)⟩⟩, ⟨⟨row1833 h.agree (rest t A B), row1896 h.agree (rest t A B)⟩, ⟨row1897 h.agree (rest t A B), row1899 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1918 h.agree (rest t A B), row1919 h.agree (rest t A B)⟩, ⟨row1974 h.agree (rest t A B), row1975 h.agree (rest t A B)⟩⟩, ⟨⟨row1976 h.agree (rest t A B), row1977 h.agree (rest t A B)⟩, ⟨row1985 h.agree (rest t A B), row1990 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1993 h.agree (rest t A B), row2005 h.agree (rest t A B)⟩, ⟨row2111 h.agree (rest t A B), row2112 h.agree (rest t A B)⟩⟩, ⟨⟨row2113 h.agree (rest t A B), row2121 h.agree (rest t A B)⟩, ⟨row2122 h.agree (rest t A B), row2123 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2135 h.agree (rest t A B), row2139 h.agree (rest t A B)⟩, ⟨row2186 h.agree (rest t A B), row2187 h.agree (rest t A B)⟩⟩, ⟨⟨row2188 h.agree (rest t A B), row2189 h.agree (rest t A B)⟩, ⟨row2192 h.agree (rest t A B), row2193 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2266 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2267 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2268 h.agree (rest t A B), row2269 h.agree (rest t A B)⟩⟩, ⟨⟨row2271 h.agree (rest t A B), row2336 h.agree (rest t A B)⟩, ⟨row2337 h.agree (rest t A B), row2402 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2403 h.agree (rest t A B), row2468 h.agree (rest t A B)⟩, ⟨row2469 h.agree (rest t A B), row2473 h.agree (rest t A B)⟩⟩, ⟨⟨row2538 h.agree (rest t A B), row2539 h.agree (rest t A B)⟩, ⟨row2553 h.agree (rest t A B), row2577 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2671 h.agree (rest t A B), row2672 h.agree (rest t A B)⟩, ⟨row2673 h.agree (rest t A B), row2677 h.agree (rest t A B)⟩⟩, ⟨⟨row2755 h.agree (rest t A B), row2758 h.agree (rest t A B)⟩, ⟨row2759 h.agree (rest t A B), row2834 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2835 h.agree (rest t A B), row2884 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2885 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2887 h.agree (rest t A B)⟩⟩, ⟨⟨row2933 h.agree (rest t A B), row3011 h.agree (rest t A B)⟩, ⟨row3089 h.agree (rest t A B), row3217 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row3279 h.agree (rest t A B), row3355 h.agree (rest t A B)⟩, ⟨row3431 h.agree (rest t A B), row3433 h.agree (rest t A B)⟩⟩, ⟨⟨row3495 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3496 h.agree (rest t A B)⟩, ⟨row3497 h.agree (rest t A B), row3504 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3505 h.agree (rest t A B), row3550 h.agree (rest t A B)⟩, ⟨row3551 h.agree (rest t A B), row3553 h.agree (rest t A B)⟩⟩, ⟨⟨row3554 h.agree (rest t A B), row3555 h.agree (rest t A B)⟩, ⟨row3573 h.agree (rest t A B), row3589 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3631 h.agree (rest t A B), row3632 h.agree (rest t A B)⟩, ⟨row3636 h.agree (rest t A B), row3637 h.agree (rest t A B)⟩⟩, ⟨⟨row3646 h.agree (rest t A B), row3708 h.agree (rest t A B)⟩, ⟨row3709 h.agree (rest t A B), row3725 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3786 h.agree (rest t A B), row3787 h.agree (rest t A B)⟩, ⟨row3808 h.agree (rest t A B), row3809 h.agree (rest t A B)⟩⟩, ⟨⟨row3864 h.agree (rest t A B), row3866 h.agree (rest t A B)⟩, ⟨row3867 h.agree (rest t A B), row3882 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3883 h.agree (rest t A B), row3922 h.agree (rest t A B)⟩, ⟨row4000 h.agree (rest t A B), row4002 h.agree (rest t A B)⟩⟩, ⟨⟨row4003 h.agree (rest t A B), row4029 h.agree (rest t A B)⟩, ⟨row4031 h.agree (rest t A B), row4078 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4079 h.agree (rest t A B), row4082 h.agree (rest t A B)⟩, ⟨row4083 h.agree (rest t A B), row4156 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4157 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4158 h.agree (rest t A B)⟩, ⟨row4159 h.agree (rest t A B), row4166 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4167 h.agree (rest t A B), row4212 h.agree (rest t A B)⟩, ⟨row4213 h.agree (rest t A B), row4215 h.agree (rest t A B)⟩⟩, ⟨⟨row4216 h.agree (rest t A B), row4217 h.agree (rest t A B)⟩, ⟨row4250 h.agree (rest t A B), row4251 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4293 h.agree (rest t A B), row4295 h.agree (rest t A B)⟩, ⟨row4298 h.agree (rest t A B), row4299 h.agree (rest t A B)⟩⟩, ⟨⟨row4306 h.agree (rest t A B), row4370 h.agree (rest t A B)⟩, ⟨row4371 h.agree (rest t A B), row4373 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4383 h.agree (rest t A B), row4385 h.agree (rest t A B)⟩, ⟨row4448 h.agree (rest t A B), row4449 h.agree (rest t A B)⟩⟩, ⟨⟨row4451 h.agree (rest t A B), row4458 h.agree (rest t A B)⟩, ⟨row4459 h.agree (rest t A B), row4470 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4471 h.agree (rest t A B), row4526 h.agree (rest t A B)⟩, ⟨row4528 h.agree (rest t A B), row4529 h.agree (rest t A B)⟩⟩, ⟨⟨row4533 h.agree (rest t A B), row4544 h.agree (rest t A B)⟩, ⟨row4545 h.agree (rest t A B), row4554 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4555 h.agree (rest t A B), row4558 h.agree (rest t A B)⟩, ⟨row4582 h.agree (rest t A B), row4662 h.agree (rest t A B)⟩⟩, ⟨⟨row4663 h.agree (rest t A B), row4664 h.agree (rest t A B)⟩, ⟨row4665 h.agree (rest t A B), row4686 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4692 h.agree (rest t A B), row4693 h.agree (rest t A B)⟩, ⟨row4738 h.agree (rest t A B), row4739 h.agree (rest t A B)⟩⟩, ⟨⟨row4740 h.agree (rest t A B), row4741 h.agree (rest t A B)⟩, ⟨row4744 h.agree (rest t A B), row4745 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4818 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4819 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4820 h.agree (rest t A B), row4821 h.agree (rest t A B)⟩⟩, ⟨⟨row4888 h.agree (rest t A B), row4889 h.agree (rest t A B)⟩, ⟨row4954 h.agree (rest t A B), row4955 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5020 h.agree (rest t A B), row5021 h.agree (rest t A B)⟩, ⟨row5037 h.agree (rest t A B), row5089 h.agree (rest t A B)⟩⟩, ⟨⟨row5090 h.agree (rest t A B), row5115 h.agree (rest t A B)⟩, ⟨row5224 h.agree (rest t A B), row5229 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5307 h.agree (rest t A B), row5310 h.agree (rest t A B)⟩, ⟨row5386 h.agree (rest t A B), row5387 h.agree (rest t A B)⟩⟩, ⟨⟨row5436 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5437 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6048 h.agree (rest t A B), row6052 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6053 h.agree (rest t A B), row6054 h.agree (rest t A B)⟩, ⟨row6055 h.agree (rest t A B), row6064 h.agree (rest t A B)⟩⟩, ⟨⟨row6114 h.agree (rest t A B), row6115 h.agree (rest t A B)⟩, ⟨row6116 h.agree (rest t A B), row6117 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6123 h.agree (rest t A B), row6124 h.agree (rest t A B)⟩, ⟨row6125 h.agree (rest t A B), row6127 h.agree (rest t A B)⟩⟩, ⟨⟨row6130 h.agree (rest t A B), row6164 h.agree (rest t A B)⟩, ⟨row6165 h.agree (rest t A B), row6166 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6178 h.agree (rest t A B), row6226 h.agree (rest t A B)⟩, ⟨row6227 h.agree (rest t A B), row6228 h.agree (rest t A B)⟩⟩, ⟨⟨row6230 h.agree (rest t A B), row6248 h.agree (rest t A B)⟩, ⟨row6306 h.agree (rest t A B), row6307 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6308 h.agree (rest t A B), row6320 h.agree (rest t A B)⟩, ⟨row6368 h.agree (rest t A B), row6369 h.agree (rest t A B)⟩⟩, ⟨⟨row6372 h.agree (rest t A B), row6390 h.agree (rest t A B)⟩, ⟨row6448 h.agree (rest t A B), row6451 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6453 h.agree (rest t A B), row6460 h.agree (rest t A B)⟩, ⟨row6470 h.agree (rest t A B), row6471 h.agree (rest t A B)⟩⟩, ⟨⟨row6514 h.agree (rest t A B), row6516 h.agree (rest t A B)⟩, ⟨row6530 h.agree (rest t A B), row6531 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6532 h.agree (rest t A B), row6533 h.agree (rest t A B)⟩, ⟨row6538 h.agree (rest t A B), row6544 h.agree (rest t A B)⟩⟩, ⟨⟨row6546 h.agree (rest t A B), row6646 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6647 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6648 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6649 h.agree (rest t A B), row6694 h.agree (rest t A B)⟩, ⟨row6711 h.agree (rest t A B), row6756 h.agree (rest t A B)⟩⟩, ⟨⟨row6757 h.agree (rest t A B), row6834 h.agree (rest t A B)⟩, ⟨row6835 h.agree (rest t A B), row6910 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6911 h.agree (rest t A B), row6988 h.agree (rest t A B)⟩, ⟨row6989 h.agree (rest t A B), row7066 h.agree (rest t A B)⟩⟩, ⟨⟨row7123 h.agree (rest t A B), row7192 h.agree (rest t A B)⟩, ⟨row7194 h.agree (rest t A B), row7198 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7199 h.agree (rest t A B), row7256 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7257 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7876 h.agree (rest t A B)⟩⟩, ⟨⟨row7877 h.agree (rest t A B), row7922 h.agree (rest t A B)⟩, ⟨row7925 h.agree (rest t A B), row7927 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7984 h.agree (rest t A B), row7985 h.agree (rest t A B)⟩, ⟨row8062 h.agree (rest t A B), row8063 h.agree (rest t A B)⟩⟩, ⟨⟨row8138 h.agree (rest t A B), row8139 h.agree (rest t A B)⟩, ⟨row8141 h.agree (rest t A B), row8216 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8217 h.agree (rest t A B), row8294 h.agree (rest t A B)⟩, ⟨row8307 h.agree (rest t A B), row8309 h.agree (rest t A B)⟩⟩, ⟨⟨row8422 h.agree (rest t A B), row8423 h.agree (rest t A B)⟩, ⟨row8426 h.agree (rest t A B), row8427 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8484 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8485 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9664 h.agree (rest t A B), row9665 h.agree (rest t A B)⟩⟩, ⟨⟨row9666 h.agree (rest t A B), row9674 h.agree (rest t A B)⟩, ⟨row9675 h.agree (rest t A B), row9682 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9685 h.agree (rest t A B), row9694 h.agree (rest t A B)⟩, ⟨row9695 h.agree (rest t A B), row9752 h.agree (rest t A B)⟩⟩, ⟨⟨row9753 h.agree (rest t A B), row9754 h.agree (rest t A B)⟩, ⟨row9755 h.agree (rest t A B), row9802 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9803 h.agree (rest t A B), row9804 h.agree (rest t A B)⟩, ⟨row9805 h.agree (rest t A B), row9852 h.agree (rest t A B)⟩⟩, ⟨⟨row9853 h.agree (rest t A B), row9854 h.agree (rest t A B)⟩, ⟨row9855 h.agree (rest t A B), row9912 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9913 h.agree (rest t A B), row9914 h.agree (rest t A B)⟩, ⟨row9921 h.agree (rest t A B), row9931 h.agree (rest t A B)⟩⟩, ⟨⟨row9932 h.agree (rest t A B), row9933 h.agree (rest t A B)⟩, ⟨row9941 h.agree (rest t A B), row10003 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10004 h.agree (rest t A B), row10005 h.agree (rest t A B)⟩, ⟨row10008 h.agree (rest t A B), row10009 h.agree (rest t A B)⟩⟩, ⟨⟨row10078 h.agree (rest t A B), row10079 h.agree (rest t A B)⟩, ⟨row10082 h.agree (rest t A B), row10083 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10150 h.agree (rest t A B), row10151 h.agree (rest t A B)⟩, ⟨row10156 h.agree (rest t A B), row10157 h.agree (rest t A B)⟩⟩, ⟨⟨row10162 h.agree (rest t A B), row10163 h.agree (rest t A B)⟩, ⟨row10204 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10205 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row10206 h.agree (rest t A B), row10207 h.agree (rest t A B)⟩, ⟨row10208 h.agree (rest t A B), row10209 h.agree (rest t A B)⟩⟩, ⟨⟨row10218 h.agree (rest t A B), row10219 h.agree (rest t A B)⟩, ⟨row10220 h.agree (rest t A B), row10266 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10267 h.agree (rest t A B), row10268 h.agree (rest t A B)⟩, ⟨row10269 h.agree (rest t A B), row10334 h.agree (rest t A B)⟩⟩, ⟨⟨row10335 h.agree (rest t A B), row10336 h.agree (rest t A B)⟩, ⟨row10337 h.agree (rest t A B), row10364 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10402 h.agree (rest t A B), row10404 h.agree (rest t A B)⟩, ⟨row10405 h.agree (rest t A B), row10408 h.agree (rest t A B)⟩⟩, ⟨⟨row10409 h.agree (rest t A B), row10411 h.agree (rest t A B)⟩, ⟨row10423 h.agree (rest t A B), row10430 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10431 h.agree (rest t A B), row10484 h.agree (rest t A B)⟩, ⟨row10485 h.agree (rest t A B), row10486 h.agree (rest t A B)⟩⟩, ⟨⟨row10487 h.agree (rest t A B), row10489 h.agree (rest t A B)⟩, ⟨row10493 h.agree (rest t A B), row10513 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10538 h.agree (rest t A B), row10539 h.agree (rest t A B)⟩, ⟨row10540 h.agree (rest t A B), row10541 h.agree (rest t A B)⟩⟩, ⟨⟨row10542 h.agree (rest t A B), row10543 h.agree (rest t A B)⟩, ⟨row10576 h.agree (rest t A B), row10606 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10607 h.agree (rest t A B), row10608 h.agree (rest t A B)⟩, ⟨row10609 h.agree (rest t A B), row10611 h.agree (rest t A B)⟩⟩, ⟨⟨row10674 h.agree (rest t A B), row10675 h.agree (rest t A B)⟩, ⟨row10676 h.agree (rest t A B), row10684 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10685 h.agree (rest t A B), row10690 h.agree (rest t A B)⟩, ⟨row10694 h.agree (rest t A B), row10723 h.agree (rest t A B)⟩⟩, ⟨⟨row10762 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10763 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10764 h.agree (rest t A B), row10765 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10766 h.agree (rest t A B), row10767 h.agree (rest t A B)⟩, ⟨row10822 h.agree (rest t A B), row10823 h.agree (rest t A B)⟩⟩, ⟨⟨row10824 h.agree (rest t A B), row10825 h.agree (rest t A B)⟩, ⟨row10896 h.agree (rest t A B), row10897 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10898 h.agree (rest t A B), row10907 h.agree (rest t A B)⟩, ⟨row10911 h.agree (rest t A B), row10917 h.agree (rest t A B)⟩⟩, ⟨⟨row10980 h.agree (rest t A B), row10981 h.agree (rest t A B)⟩, ⟨row10982 h.agree (rest t A B), row10983 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11014 h.agree (rest t A B), row11042 h.agree (rest t A B)⟩, ⟨row11043 h.agree (rest t A B), row11052 h.agree (rest t A B)⟩⟩, ⟨⟨row11053 h.agree (rest t A B), row11100 h.agree (rest t A B)⟩, ⟨row11101 h.agree (rest t A B), row11106 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11107 h.agree (rest t A B), row11166 h.agree (rest t A B)⟩, ⟨row11167 h.agree (rest t A B), row11168 h.agree (rest t A B)⟩⟩, ⟨⟨row11169 h.agree (rest t A B), row11181 h.agree (rest t A B)⟩, ⟨row11195 h.agree (rest t A B), row11260 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11263 h.agree (rest t A B), row11264 h.agree (rest t A B)⟩, ⟨row11265 h.agree (rest t A B), row11338 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11339 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11340 h.agree (rest t A B)⟩, ⟨row11341 h.agree (rest t A B), row11342 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11343 h.agree (rest t A B), row11398 h.agree (rest t A B)⟩, ⟨row11399 h.agree (rest t A B), row11400 h.agree (rest t A B)⟩⟩, ⟨⟨row11401 h.agree (rest t A B), row11412 h.agree (rest t A B)⟩, ⟨row11413 h.agree (rest t A B), row11416 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11417 h.agree (rest t A B), row11427 h.agree (rest t A B)⟩, ⟨row11482 h.agree (rest t A B), row11483 h.agree (rest t A B)⟩⟩, ⟨⟨row11484 h.agree (rest t A B), row11485 h.agree (rest t A B)⟩, ⟨row11497 h.agree (rest t A B), row11556 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11557 h.agree (rest t A B), row11558 h.agree (rest t A B)⟩, ⟨row11559 h.agree (rest t A B), row11572 h.agree (rest t A B)⟩⟩, ⟨⟨row11590 h.agree (rest t A B), row11618 h.agree (rest t A B)⟩, ⟨row11619 h.agree (rest t A B), row11622 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11623 h.agree (rest t A B), row11628 h.agree (rest t A B)⟩, ⟨row11676 h.agree (rest t A B), row11677 h.agree (rest t A B)⟩⟩, ⟨⟨row11678 h.agree (rest t A B), row11679 h.agree (rest t A B)⟩, ⟨row11686 h.agree (rest t A B), row11687 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row11688 h.agree (rest t A B), row11690 h.agree (rest t A B)⟩, ⟨row11691 h.agree (rest t A B), row11697 h.agree (rest t A B)⟩⟩, ⟨⟨row11770 h.agree (rest t A B), row11771 h.agree (rest t A B)⟩, ⟨row11775 h.agree (rest t A B), row11782 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11783 h.agree (rest t A B), row11836 h.agree (rest t A B)⟩, ⟨row11837 h.agree (rest t A B), row11838 h.agree (rest t A B)⟩⟩, ⟨⟨row11840 h.agree (rest t A B), row11841 h.agree (rest t A B)⟩, ⟨row11868 h.agree (rest t A B), row11914 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row11915 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11916 h.agree (rest t A B)⟩, ⟨row11917 h.agree (rest t A B), row11918 h.agree (rest t A B)⟩⟩, ⟨⟨row11919 h.agree (rest t A B), row11921 h.agree (rest t A B)⟩, ⟨row11974 h.agree (rest t A B), row11975 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11976 h.agree (rest t A B), row11977 h.agree (rest t A B)⟩, ⟨row11989 h.agree (rest t A B), row11995 h.agree (rest t A B)⟩⟩, ⟨⟨row12048 h.agree (rest t A B), row12049 h.agree (rest t A B)⟩, ⟨row12050 h.agree (rest t A B), row12051 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12059 h.agree (rest t A B), row12067 h.agree (rest t A B)⟩, ⟨row12132 h.agree (rest t A B), row12133 h.agree (rest t A B)⟩⟩, ⟨⟨row12134 h.agree (rest t A B), row12135 h.agree (rest t A B)⟩, ⟨row12194 h.agree (rest t A B), row12195 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12197 h.agree (rest t A B), row12204 h.agree (rest t A B)⟩, ⟨row12205 h.agree (rest t A B), row12252 h.agree (rest t A B)⟩⟩, ⟨⟨row12253 h.agree (rest t A B), row12257 h.agree (rest t A B)⟩, ⟨row12258 h.agree (rest t A B), row12259 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12318 h.agree (rest t A B), row12319 h.agree (rest t A B)⟩, ⟨row12320 h.agree (rest t A B), row12321 h.agree (rest t A B)⟩⟩, ⟨⟨row12327 h.agree (rest t A B), row12337 h.agree (rest t A B)⟩, ⟨row12339 h.agree (rest t A B), row12413 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12414 h.agree (rest t A B), row12415 h.agree (rest t A B)⟩, ⟨row12416 h.agree (rest t A B), row12417 h.agree (rest t A B)⟩⟩, ⟨⟨row12490 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12491 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12493 h.agree (rest t A B), row12494 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12495 h.agree (rest t A B), row12551 h.agree (rest t A B)⟩, ⟨row12552 h.agree (rest t A B), row12553 h.agree (rest t A B)⟩⟩, ⟨⟨row12557 h.agree (rest t A B), row12559 h.agree (rest t A B)⟩, ⟨row12570 h.agree (rest t A B), row12571 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12634 h.agree (rest t A B), row12635 h.agree (rest t A B)⟩, ⟨row12636 h.agree (rest t A B), row12637 h.agree (rest t A B)⟩⟩, ⟨⟨row12647 h.agree (rest t A B), row12708 h.agree (rest t A B)⟩, ⟨row12709 h.agree (rest t A B), row12711 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12743 h.agree (rest t A B), row12771 h.agree (rest t A B)⟩, ⟨row12772 h.agree (rest t A B), row12773 h.agree (rest t A B)⟩⟩, ⟨⟨row12829 h.agree (rest t A B), row12830 h.agree (rest t A B)⟩, ⟨row12839 h.agree (rest t A B), row12846 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12847 h.agree (rest t A B), row12877 h.agree (rest t A B)⟩, ⟨row12922 h.agree (rest t A B), row12923 h.agree (rest t A B)⟩⟩, ⟨⟨row12925 h.agree (rest t A B), row12927 h.agree (rest t A B)⟩, ⟨row12988 h.agree (rest t A B), row12989 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12990 h.agree (rest t A B), row12991 h.agree (rest t A B)⟩, ⟨row12992 h.agree (rest t A B), row12993 h.agree (rest t A B)⟩⟩, ⟨⟨row13020 h.agree (rest t A B), row13066 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13067 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13069 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13070 h.agree (rest t A B), row13071 h.agree (rest t A B)⟩, ⟨row13127 h.agree (rest t A B), row13128 h.agree (rest t A B)⟩⟩, ⟨⟨row13129 h.agree (rest t A B), row13201 h.agree (rest t A B)⟩, ⟨row13202 h.agree (rest t A B), row13215 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13219 h.agree (rest t A B), row13221 h.agree (rest t A B)⟩, ⟨row13231 h.agree (rest t A B), row13284 h.agree (rest t A B)⟩⟩, ⟨⟨row13285 h.agree (rest t A B), row13287 h.agree (rest t A B)⟩, ⟨row13346 h.agree (rest t A B), row13347 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13349 h.agree (rest t A B), row13392 h.agree (rest t A B)⟩, ⟨row13393 h.agree (rest t A B), row13394 h.agree (rest t A B)⟩⟩, ⟨⟨row13395 h.agree (rest t A B), row13455 h.agree (rest t A B)⟩, ⟨row13456 h.agree (rest t A B), row13463 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row13469 h.agree (rest t A B), row13483 h.agree (rest t A B)⟩, ⟨row13541 h.agree (rest t A B), row13542 h.agree (rest t A B)⟩⟩, ⟨⟨row13543 h.agree (rest t A B), row13614 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13615 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13618 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13674 h.agree (rest t A B), row13676 h.agree (rest t A B)⟩, ⟨row13750 h.agree (rest t A B), row13760 h.agree (rest t A B)⟩⟩, ⟨⟨row13832 h.agree (rest t A B), row13894 h.agree (rest t A B)⟩, ⟨row13952 h.agree (rest t A B), row13958 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14020 h.agree (rest t A B), row14030 h.agree (rest t A B)⟩, ⟨row14112 h.agree (rest t A B), row14114 h.agree (rest t A B)⟩⟩, ⟨⟨row14116 h.agree (rest t A B), row14190 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14192 h.agree (rest t A B), row14193 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14194 h.agree (rest t A B), row14195 h.agree (rest t A B)⟩, ⟨row14200 h.agree (rest t A B), row14201 h.agree (rest t A B)⟩⟩, ⟨⟨row14250 h.agree (rest t A B), row14251 h.agree (rest t A B)⟩, ⟨row14252 h.agree (rest t A B), row14253 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14266 h.agree (rest t A B), row14279 h.agree (rest t A B)⟩, ⟨row14334 h.agree (rest t A B), row14335 h.agree (rest t A B)⟩⟩, ⟨⟨row14336 h.agree (rest t A B), row14337 h.agree (rest t A B)⟩, ⟨row14355 h.agree (rest t A B), row14408 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14409 h.agree (rest t A B), row14410 h.agree (rest t A B)⟩, ⟨row14411 h.agree (rest t A B), row14424 h.agree (rest t A B)⟩⟩, ⟨⟨row14442 h.agree (rest t A B), row14470 h.agree (rest t A B)⟩, ⟨row14471 h.agree (rest t A B), row14474 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14475 h.agree (rest t A B), row14528 h.agree (rest t A B)⟩, ⟨row14529 h.agree (rest t A B), row14530 h.agree (rest t A B)⟩⟩, ⟨⟨row14538 h.agree (rest t A B), row14539 h.agree (rest t A B)⟩, ⟨row14545 h.agree (rest t A B), row14622 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14623 h.agree (rest t A B), row14627 h.agree (rest t A B)⟩, ⟨row14632 h.agree (rest t A B), row14688 h.agree (rest t A B)⟩⟩, ⟨⟨row14689 h.agree (rest t A B), row14690 h.agree (rest t A B)⟩, ⟨row14692 h.agree (rest t A B), row14693 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14700 h.agree (rest t A B), row14701 h.agree (rest t A B)⟩, ⟨row14766 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14767 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14768 h.agree (rest t A B), row14769 h.agree (rest t A B)⟩, ⟨row14770 h.agree (rest t A B), row14771 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14826 h.agree (rest t A B), row14827 h.agree (rest t A B)⟩, ⟨row14828 h.agree (rest t A B), row14829 h.agree (rest t A B)⟩⟩, ⟨⟨row14902 h.agree (rest t A B), row14903 h.agree (rest t A B)⟩, ⟨row14911 h.agree (rest t A B), row14912 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14913 h.agree (rest t A B), row14918 h.agree (rest t A B)⟩, ⟨row14919 h.agree (rest t A B), row14984 h.agree (rest t A B)⟩⟩, ⟨⟨row14985 h.agree (rest t A B), row14986 h.agree (rest t A B)⟩, ⟨row14987 h.agree (rest t A B), row15046 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15047 h.agree (rest t A B), row15056 h.agree (rest t A B)⟩, ⟨row15057 h.agree (rest t A B), row15067 h.agree (rest t A B)⟩⟩, ⟨⟨row15104 h.agree (rest t A B), row15105 h.agree (rest t A B)⟩, ⟨row15107 h.agree (rest t A B), row15110 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15111 h.agree (rest t A B), row15172 h.agree (rest t A B)⟩, ⟨row15173 h.agree (rest t A B), row15182 h.agree (rest t A B)⟩⟩, ⟨⟨row15183 h.agree (rest t A B), row15189 h.agree (rest t A B)⟩, ⟨row15190 h.agree (rest t A B), row15191 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15265 h.agree (rest t A B), row15266 h.agree (rest t A B)⟩, ⟨row15267 h.agree (rest t A B), row15268 h.agree (rest t A B)⟩⟩, ⟨⟨row15269 h.agree (rest t A B), row15342 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15343 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15345 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15346 h.agree (rest t A B), row15347 h.agree (rest t A B)⟩, ⟨row15403 h.agree (rest t A B), row15404 h.agree (rest t A B)⟩⟩, ⟨⟨row15405 h.agree (rest t A B), row15409 h.agree (rest t A B)⟩, ⟨row15415 h.agree (rest t A B), row15423 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15487 h.agree (rest t A B), row15488 h.agree (rest t A B)⟩, ⟨row15489 h.agree (rest t A B), row15560 h.agree (rest t A B)⟩⟩, ⟨⟨row15561 h.agree (rest t A B), row15624 h.agree (rest t A B)⟩, ⟨row15625 h.agree (rest t A B), row15681 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row15682 h.agree (rest t A B), row15691 h.agree (rest t A B)⟩, ⟨row15693 h.agree (rest t A B), row15699 h.agree (rest t A B)⟩⟩, ⟨⟨row15774 h.agree (rest t A B), row15775 h.agree (rest t A B)⟩, ⟨row15777 h.agree (rest t A B), row15841 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15842 h.agree (rest t A B), row15843 h.agree (rest t A B)⟩, ⟨row15844 h.agree (rest t A B), row15845 h.agree (rest t A B)⟩⟩, ⟨⟨row15918 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15919 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15921 h.agree (rest t A B), row15922 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15923 h.agree (rest t A B), row15978 h.agree (rest t A B)⟩, ⟨row15979 h.agree (rest t A B), row15980 h.agree (rest t A B)⟩⟩, ⟨⟨row15981 h.agree (rest t A B), row16053 h.agree (rest t A B)⟩, ⟨row16054 h.agree (rest t A B), row16073 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16083 h.agree (rest t A B), row16136 h.agree (rest t A B)⟩, ⟨row16137 h.agree (rest t A B), row16138 h.agree (rest t A B)⟩⟩, ⟨⟨row16198 h.agree (rest t A B), row16199 h.agree (rest t A B)⟩, ⟨row16201 h.agree (rest t A B), row16244 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16245 h.agree (rest t A B), row16246 h.agree (rest t A B)⟩, ⟨row16247 h.agree (rest t A B), row16307 h.agree (rest t A B)⟩⟩, ⟨⟨row16308 h.agree (rest t A B), row16315 h.agree (rest t A B)⟩, ⟨row16335 h.agree (rest t A B), row16392 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16394 h.agree (rest t A B), row16395 h.agree (rest t A B)⟩, ⟨row16466 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16467 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16468 h.agree (rest t A B), row16470 h.agree (rest t A B)⟩, ⟨row16471 h.agree (rest t A B), row16480 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16528 h.agree (rest t A B), row16529 h.agree (rest t A B)⟩, ⟨row16530 h.agree (rest t A B), row16531 h.agree (rest t A B)⟩⟩, ⟨⟨row16596 h.agree (rest t A B), row16597 h.agree (rest t A B)⟩, ⟨row16598 h.agree (rest t A B), row16599 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16664 h.agree (rest t A B), row16665 h.agree (rest t A B)⟩, ⟨row16666 h.agree (rest t A B), row16667 h.agree (rest t A B)⟩⟩, ⟨⟨row16673 h.agree (rest t A B), row16674 h.agree (rest t A B)⟩, ⟨row16675 h.agree (rest t A B), row16746 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16747 h.agree (rest t A B), row16751 h.agree (rest t A B)⟩, ⟨row16752 h.agree (rest t A B), row16753 h.agree (rest t A B)⟩⟩, ⟨⟨row16800 h.agree (rest t A B), row16801 h.agree (rest t A B)⟩, ⟨row16802 h.agree (rest t A B), row16803 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16838 h.agree (rest t A B), row16868 h.agree (rest t A B)⟩, ⟨row16869 h.agree (rest t A B), row16870 h.agree (rest t A B)⟩⟩, ⟨⟨row16871 h.agree (rest t A B), row16936 h.agree (rest t A B)⟩, ⟨row16937 h.agree (rest t A B), row16938 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16939 h.agree (rest t A B), row17024 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17025 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17027 h.agree (rest t A B)⟩⟩, ⟨⟨row17029 h.agree (rest t A B), row17040 h.agree (rest t A B)⟩, ⟨row17114 h.agree (rest t A B), row17115 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17164 h.agree (rest t A B), row17165 h.agree (rest t A B)⟩, ⟨row17214 h.agree (rest t A B), row17215 h.agree (rest t A B)⟩⟩, ⟨⟨row17217 h.agree (rest t A B), row17275 h.agree (rest t A B)⟩, ⟨row17285 h.agree (rest t A B), row17288 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17365 h.agree (rest t A B), row17366 h.agree (rest t A B)⟩, ⟨row17367 h.agree (rest t A B), row17439 h.agree (rest t A B)⟩⟩, ⟨⟨row17440 h.agree (rest t A B), row17441 h.agree (rest t A B)⟩, ⟨row17512 h.agree (rest t A B), row17513 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17566 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17567 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17570 h.agree (rest t A B), row17571 h.agree (rest t A B)⟩⟩, ⟨⟨row17627 h.agree (rest t A B), row17628 h.agree (rest t A B)⟩, ⟨row17700 h.agree (rest t A B), row17702 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17703 h.agree (rest t A B), row17775 h.agree (rest t A B)⟩, ⟨row17776 h.agree (rest t A B), row17795 h.agree (rest t A B)⟩⟩, ⟨⟨row17860 h.agree (rest t A B), row17861 h.agree (rest t A B)⟩, ⟨row17906 h.agree (rest t A B), row17907 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17909 h.agree (rest t A B), row17968 h.agree (rest t A B)⟩, ⟨row17969 h.agree (rest t A B), row17970 h.agree (rest t A B)⟩⟩, ⟨⟨row18031 h.agree (rest t A B), row18032 h.agree (rest t A B)⟩, ⟨row18059 h.agree (rest t A B), row18114 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row18115 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18117 h.agree (rest t A B)⟩, ⟨row18118 h.agree (rest t A B), row18119 h.agree (rest t A B)⟩⟩, ⟨⟨row18175 h.agree (rest t A B), row18176 h.agree (rest t A B)⟩, ⟨row18177 h.agree (rest t A B), row18248 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18249 h.agree (rest t A B), row18250 h.agree (rest t A B)⟩, ⟨row18251 h.agree (rest t A B), row18323 h.agree (rest t A B)⟩⟩, ⟨⟨row18324 h.agree (rest t A B), row18408 h.agree (rest t A B)⟩, ⟨row18409 h.agree (rest t A B), row18454 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18455 h.agree (rest t A B), row18457 h.agree (rest t A B)⟩, ⟨row18516 h.agree (rest t A B), row18517 h.agree (rest t A B)⟩⟩, ⟨⟨row18519 h.agree (rest t A B), row18579 h.agree (rest t A B)⟩, ⟨row18580 h.agree (rest t A B), row18595 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18662 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18663 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c18664 h, c18665 h⟩⟩, ⟨⟨c18667, c18671⟩, ⟨c18675, c18677⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c18679, c18680 h⟩, ⟨c18682, c18683⟩⟩, ⟨⟨c18684, c18686⟩, ⟨c18687, c18688⟩⟩⟩, ⟨⟨⟨c18695 h, c18696 h⟩, ⟨c18699, c18711 h⟩⟩, ⟨⟨c18713, c18714⟩, ⟨c18715, c18717⟩⟩⟩⟩, ⟨⟨⟨⟨c18718, c18719⟩, ⟨c18726 h, c18727 h⟩⟩, ⟨⟨c18728, c18729⟩, ⟨c18733, c18742 h⟩⟩⟩, ⟨⟨⟨c18744, c18745⟩, ⟨c18746, c18748⟩⟩, ⟨⟨c18749, c18750⟩, ⟨c18752, c18754⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c18756, c18757 h⟩, ⟨c18758 h, c18759⟩⟩, ⟨⟨c18760, c18762⟩, ⟨c18764, c18768⟩⟩⟩, ⟨⟨⟨c18769 h, c18770⟩, ⟨c18771 h, c18772⟩⟩, ⟨⟨c18773 h, c18775⟩, ⟨c18776, c18777⟩⟩⟩⟩, ⟨⟨⟨⟨c18779, c18780⟩, ⟨c18781, c18788 h⟩⟩, ⟨⟨c18789 h, c18790⟩, ⟨c18791, c18792⟩⟩⟩, ⟨⟨⟨c18795, c18799⟩, ⟨c18801, c18803⟩⟩, ⟨⟨c18804 h, c18805⟩, ⟨c18806, c18807⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c18808, c18810⟩, ⟨c18811, c18812⟩⟩, ⟨⟨c18819 h, c18820 h⟩, ⟨c18821, c18822⟩⟩⟩, ⟨⟨⟨c18824, c18825⟩, ⟨c18826, c18828⟩⟩, ⟨⟨c18830, c18832⟩, ⟨c18834, c18835 h⟩⟩⟩⟩, ⟨⟨⟨⟨c18837, c18838⟩, ⟨c18839, c18840⟩⟩, ⟨⟨c18841, c18842⟩, ⟨c18843, c18846 h⟩⟩⟩, ⟨⟨⟨c18848 h, c18849⟩, ⟨c18850 h, c18851 h⟩⟩, ⟨⟨c18853, c18854⟩, ⟨c18855, c18857⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c18858, c18859⟩, ⟨c18862 h, c18864 h⟩⟩, ⟨⟨c18865, c18866 h⟩, ⟨c18868, c18869⟩⟩⟩, ⟨⟨⟨c18872, c18873⟩, ⟨c18876, c18878⟩⟩, ⟨⟨c18880, c18881 h⟩, ⟨c18882 h, c18883⟩⟩⟩⟩, ⟨⟨⟨⟨c18884, c18888⟩, ⟨c18892, c18894⟩⟩, ⟨⟨c18896, c18897 h⟩, ⟨c18898, c18899⟩⟩⟩, ⟨⟨⟨c18900, c18903⟩, ⟨c18904, c18907⟩⟩, ⟨⟨c18909, c18911⟩, ⟨c18912 h, c18913 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c18914 h, c18915 h⟩, ⟨c18920, c18921⟩⟩, ⟨⟨c18924 h, c18926⟩, ⟨c18930 h, c18934⟩⟩⟩, ⟨⟨⟨c18941, c18947⟩, ⟨c18951, c18953⟩⟩, ⟨⟨c18956, c18959⟩, ⟨c18961, c18964 h⟩⟩⟩⟩, ⟨⟨⟨⟨c18966 h, c18967⟩, ⟨c18968, c18971 h⟩⟩, ⟨⟨c18974 h, c18976⟩, ⟨c18977 h, c18983⟩⟩⟩, ⟨⟨⟨c18990, c18994⟩, ⟨c18996, c18998⟩⟩, ⟨⟨c19000, c19003⟩, ⟨c19004, c19006⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c19008, c19011 h⟩, ⟨c19012 h, c19013 h⟩⟩, ⟨⟨c19014, c19015⟩, ⟨c19018 h, c19020⟩⟩⟩, ⟨⟨⟨c19021 h, c19023⟩, ⟨c19024 h, c19028⟩⟩, ⟨⟨c19030, c19035⟩, ⟨c19037, c19041⟩⟩⟩⟩, ⟨⟨⟨⟨c19042, c19043⟩, ⟨c19045, c19047⟩⟩, ⟨⟨c19050, c19051⟩, ⟨c19053, c19055⟩⟩⟩, ⟨⟨⟨c19058 h, c19059 h⟩, ⟨c19060 h, c19061⟩⟩, ⟨⟨c19062, c19063⟩, ⟨c19065 h, c19066⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c19068 h, c19070⟩, ⟨c19077, c19084⟩⟩, ⟨⟨c19088, c19089⟩, ⟨c19092, c19094⟩⟩⟩, ⟨⟨⟨c19100, c19102⟩, ⟨c19105 h, c19106 h⟩⟩, ⟨⟨c19202 h, c19203 h⟩, ⟨c19204 h, c19205 h⟩⟩⟩⟩, ⟨⟨⟨c19206 h, c19207 h⟩, ⟨c19302 h, c19303 h⟩⟩, ⟨⟨c19304 h, c19305 h⟩, ⟨c19306 h, c19307 h⟩⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112469
