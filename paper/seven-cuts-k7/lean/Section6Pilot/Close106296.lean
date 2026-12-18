import Section6Pilot.Attach106296
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch15
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106296
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106296 Attach106296 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 669 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 670 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3
  | 671 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5
  | 672 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 675 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 676 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3
  | 677 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5
  | 678 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 681 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 682 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3
  | 683 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6
  | 684 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 687 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 688 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3
  | 689 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6
  | 690 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 691 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4
  | 692 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5
  | 693 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,1⟩
  | 694 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,1⟩ 0
  | 695 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,1⟩ 2
  | 696 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,0⟩
  | 699 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,1⟩
  | 700 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,1⟩ 0
  | 701 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,1⟩ 2
  | 702 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,2,0⟩
  | 703 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 1
  | 704 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 4
  | 705 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,2,1⟩
  | 706 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 0
  | 707 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 4
  | 708 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,4,0⟩
  | 709 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 1
  | 710 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 2
  | 711 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,2,1⟩
  | 712 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,1⟩ 0
  | 713 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,1⟩ 4
  | 714 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,4,0⟩
  | 715 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 1
  | 716 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 2
  | 717 => endFull t A B {0,1,2} {3,5,6} 4 3
  | 724 => ordFull t A {0,1,2} {3,5,6} 4 5
  | 725 => ordFull t A {0,1,2} {3,5,6} 4 6
  | 726 => endFull t B A {0,1,2} {3,5,6} 4 3
  | 733 => ordFull t B {0,1,2} {3,5,6} 4 5
  | 734 => ordFull t B {0,1,2} {3,5,6} 4 6
  | 735 => ordFull t A {3,5,6} {0,1,2} 4 0
  | 736 => ordFull t A {3,5,6} {0,1,2} 4 1
  | 737 => endFull t A B {3,5,6} {0,1,2} 4 2
  | 738 => endC1 t B {3,5,6} {0,1,2} 4 2
  | 739 => endC2 t A B {3,5,6} {0,1,2} 4 2 3
  | 740 => endC2 t A B {3,5,6} {0,1,2} 4 2 5
  | 741 => endC2 t A B {3,5,6} {0,1,2} 4 2 6
  | 742 => False
  | 743 => endC3b t A B {3,5,6} {0,1,2} 4 2
  | 744 => ordFull t B {3,5,6} {0,1,2} 4 0
  | 745 => ordFull t B {3,5,6} {0,1,2} 4 1
  | 746 => endFull t B A {3,5,6} {0,1,2} 4 2
  | 771 => ordFull t A {0,1,4} {3,5,6} 2 6
  | 772 => ordFull t B {0,1,4} {3,5,6} 2 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach106296.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach106296.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach106296.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach106296.val Selector.valuation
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
    v t A B 669 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 669 (by decide)]
  rfl

private theorem aux670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 670 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 670 (by decide)]
  rfl

private theorem aux671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 671 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 671 (by decide)]
  rfl

private theorem aux672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 672 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 672 (by decide)]
  rfl

private theorem aux675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 675 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 675 (by decide)]
  rfl

private theorem aux676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 676 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 676 (by decide)]
  rfl

private theorem aux677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 677 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 677 (by decide)]
  rfl

private theorem aux678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 678 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 678 (by decide)]
  rfl

private theorem aux681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 681 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 681 (by decide)]
  rfl

private theorem aux682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 682 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 682 (by decide)]
  rfl

private theorem aux683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 683 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 683 (by decide)]
  rfl

private theorem aux684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 684 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 684 (by decide)]
  rfl

private theorem aux687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 687 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 687 (by decide)]
  rfl

private theorem aux688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 688 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 688 (by decide)]
  rfl

private theorem aux689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 689 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 689 (by decide)]
  rfl

private theorem aux690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 690 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 690 (by decide)]
  rfl

private theorem aux691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 691 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 691 (by decide)]
  rfl

private theorem aux692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 692 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 692 (by decide)]
  rfl

private theorem aux693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 693 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,1⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 693 (by decide)]
  rfl

private theorem aux694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 694 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,1⟩ 0 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 694 (by decide)]
  rfl

private theorem aux695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 695 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,1⟩ 2 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 695 (by decide)]
  rfl

private theorem aux696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 696 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,0⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 696 (by decide)]
  rfl

private theorem aux699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 699 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,1⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 700 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,1⟩ 0 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 700 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,1⟩ 2 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,2,0⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 1 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

private theorem aux704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 704 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 4 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 704 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,2,1⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 706 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 0 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 706 (by decide)]
  rfl

private theorem aux707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 707 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 4 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 707 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,4,0⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 1 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 2 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 711 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,2,1⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 711 (by decide)]
  rfl

private theorem aux712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 712 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,1⟩ 0 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 712 (by decide)]
  rfl

private theorem aux713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 713 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,1⟩ 4 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 713 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,4,0⟩ := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 715 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 1 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 715 (by decide)]
  rfl

private theorem aux716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 716 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 2 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 716 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ endFull t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 724 ↔ ordFull t A {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 724 (by decide)]
  rfl

private theorem aux725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 725 ↔ ordFull t A {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 725 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ endFull t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 733 ↔ ordFull t B {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 733 (by decide)]
  rfl

private theorem aux734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 734 ↔ ordFull t B {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 734 (by decide)]
  rfl

private theorem aux735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 735 ↔ ordFull t A {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 735 (by decide)]
  rfl

private theorem aux736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 736 ↔ ordFull t A {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 736 (by decide)]
  rfl

private theorem aux737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 737 ↔ endFull t A B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 737 (by decide)]
  rfl

private theorem aux738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 738 ↔ endC1 t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 738 (by decide)]
  rfl

private theorem aux739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 739 ↔ endC2 t A B {3,5,6} {0,1,2} 4 2 3 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 739 (by decide)]
  rfl

private theorem aux740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 740 ↔ endC2 t A B {3,5,6} {0,1,2} 4 2 5 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 740 (by decide)]
  rfl

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ endC2 t A B {3,5,6} {0,1,2} 4 2 6 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ False := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ endC3b t A B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ ordFull t B {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ ordFull t B {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ endFull t B A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ ordFull t A {0,1,4} {3,5,6} 2 6 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ ordFull t B {0,1,4} {3,5,6} 2 6 := by
  unfold v Attach106296.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem c160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 15 → ¬ v t A B 72 → ¬ v t A B 27 → ¬ v t A B 65 → ¬ v t A B 17 → ¬ v t A B 98 → ¬ v t A B 101 → False := by
  intro hp
  have hm : ps[14] ∈ family G t A := (Membership.left 14 (by decide)).mp hp
  have hsub : ∀ s ∈ ([19, 72] : List Nat), Joint.decode s ∈ ps[14] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[14] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([19, 72] : List Nat), s ∈ raw[14] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 14 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[14].card = raw[14].length := by
    have hok := matched.2 14 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([19, 72] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[14].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := ps.length) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [19, 72] hsub hbud [72, 27, 65, 17, 98, 101]
    (by decide +kernel) (by decide +kernel)

private theorem c320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 55 → ¬ v t A B 81 → ¬ v t A B 59 → ¬ v t A B 56 → ¬ v t A B 58 → ¬ v t A B 91 → ¬ v t A B 141 → False := by
  intro hp
  have hm : ps[54] ∈ family G t A := (Membership.left 54 (by decide)).mp hp
  have hsub : ∀ s ∈ ([6, 112] : List Nat), Joint.decode s ∈ ps[54] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[54] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([6, 112] : List Nat), s ∈ raw[54] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 54 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[54].card = raw[54].length := by
    have hok := matched.2 54 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([6, 112] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[54].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := ps.length) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [6, 112] hsub hbud [81, 59, 56, 58, 91, 141]
    (by decide +kernel) (by decide +kernel)

private theorem c22008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 669 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux669.mpr h3)

private theorem c22010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c22014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux669.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux670.mp p).1)

private theorem c22021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 671 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux671.mp p).1)

private theorem c22023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 670 → ¬ v t A B 671 → ¬ v t A B 87 → False := by
  intro p n0 n1 nb
  rcases (aux669.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux670.mpr hp)
  · exact n1 (aux671.mpr hq)

private theorem c22024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 672 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux672.mpr h3)

private theorem c22026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c22030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux672.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c22039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 88 → ¬ v t A B 94 → ¬ v t A B 89 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 88 → ¬ v t A B 94 → ¬ v t A B 87 → ¬ v t A B 675 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux675.mpr h3)

private theorem c22041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux675.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux676.mp p).1)

private theorem c22052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux677.mp p).1)

private theorem c22054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 675 → ¬ v t A B 676 → ¬ v t A B 677 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux675.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux676.mpr hp)
  · exact n1 (aux677.mpr hq)

private theorem c22055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 88 → ¬ v t A B 89 → ¬ v t A B 91 → ¬ v t A B 678 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux678.mpr h3)

private theorem c22056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 144 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c22061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 678 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux678.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c22070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 681 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux681.mpr h3)

private theorem c22072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c22076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux681.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c22081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux682.mp p).1)

private theorem c22083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 683 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux683.mp p).1)

private theorem c22085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 682 → ¬ v t A B 683 → ¬ v t A B 87 → False := by
  intro p n0 n1 nb
  rcases (aux681.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux682.mpr hp)
  · exact n1 (aux683.mpr hq)

private theorem c22086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 684 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux684.mpr h3)

private theorem c22088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux684.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c22101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 90 → ¬ v t A B 92 → ¬ v t A B 93 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 90 → ¬ v t A B 92 → ¬ v t A B 87 → ¬ v t A B 687 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux687.mpr h3)

private theorem c22104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c22108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux687.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c22112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 688 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux688.mp p).1)

private theorem c22113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 688 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 2, 3] (by decide +kernel) (aux688.mp p).2

private theorem c22114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 689 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux689.mp p).1)

private theorem c22115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 689 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux689.mp p).2

private theorem c22116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 688 → ¬ v t A B 689 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux687.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux688.mpr hp)
  · exact n1 (aux689.mpr hq)

private theorem c22117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 90 → ¬ v t A B 93 → ¬ v t A B 91 → ¬ v t A B 690 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux690.mpr h3)

private theorem c22118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 127 → False := by
  intro p deny
  exact deny ((litPat true 40 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 691 → ¬ v t A B 2 → ¬ v t A B 5 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 80) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [2, 5, 8] (by decide +kernel) (aux691.mp p).2

private theorem c22130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 692 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux692.mp p).2

private theorem c22131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 691 → ¬ v t A B 692 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux690.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux691.mpr hp)
  · exact n1 (aux692.mpr hq)

private theorem c22132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 11 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((litPat false 10 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 97 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((litPat true 10 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 31 → ¬ v t A B 69 → ¬ v t A B 36 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,4⟩) h (by decide) (by decide)
    ((litPat false 30 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 68 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 35 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 31 → ¬ v t A B 69 → ¬ v t A B 1 → ¬ v t A B 693 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 68 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨2,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux693.mpr h3)

private theorem c22138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.paint ⟨2,0,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨2,0,4,1⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c22141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨2,0,4,1⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c22142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 31 → False := by
  intro p deny
  exact deny ((litPat false 30 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.paint ⟨2,0,4,1⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨2,0,4,1⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c22147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 694 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,0,4,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux694.mp p).1)

private theorem c22149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,0,4,1⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux695.mp p).1)

private theorem c22151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 694 → ¬ v t A B 695 → ¬ v t A B 87 → False := by
  intro p n0 n1 nb
  rcases (aux693.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux695.mpr hp)
  · exact n0 (aux694.mpr hq)

private theorem c22152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 31 → ¬ v t A B 36 → ¬ v t A B 12 → ¬ v t A B 696 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 30 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 35 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux696.mpr h3)

private theorem c22153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.paint ⟨4,1,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 3, 1, 4, 4] (TradeIndex.paint ⟨4,1,2,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c22155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat false 71 [0, 1, 2, 3, 1, 4, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c22157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 31 → False := by
  intro p deny
  exact deny ((litPat false 30 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.paint ⟨4,1,2,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c22159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨4,1,2,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c22160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 1, 2, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c22167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 117 → ¬ v t A B 155 → ¬ v t A B 122 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide)
    ((litPat true 30 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 68 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 35 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 117 → ¬ v t A B 155 → ¬ v t A B 87 → ¬ v t A B 699 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 68 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨2,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux699.mpr h3)

private theorem c22169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.paint ⟨2,0,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨2,0,4,1⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c22171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,4,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c22174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨2,0,4,1⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c22178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,0,4,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux700.mp p).1)

private theorem c22179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 700 → ¬ v t A B 1 → ¬ v t A B 12 → ¬ v t A B 19 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 104 3) (fun q => TradeIndex.armTest ⟨2,0,4,1⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 12, 19] (by decide +kernel) (aux700.mp p).2

private theorem c22180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,0,4,1⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux701.mp p).1)

private theorem c22181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 701 → ¬ v t A B 1 → ¬ v t A B 46 → ¬ v t A B 51 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 104 6) (fun q => TradeIndex.armTest ⟨2,0,4,1⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 46, 51] (by decide +kernel) (aux701.mp p).2

private theorem c22182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 700 → ¬ v t A B 701 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux699.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux701.mpr hp)
  · exact n0 (aux700.mpr hq)

private theorem c22183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 117 → ¬ v t A B 122 → ¬ v t A B 98 → ¬ v t A B 702 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 30 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 35 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux702.mpr h3)

private theorem c22185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 2, 3, 1, 4, 4] (TradeIndex.paint ⟨4,1,2,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c22186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 71 [0, 1, 2, 3, 1, 4, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c22188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 117 → False := by
  intro p deny
  exact deny ((litPat true 30 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.paint ⟨4,1,2,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 1, 3, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c22190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨4,1,2,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c22191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 2, 1, 2, 3] (TradeIndex.paint ⟨4,1,2,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c22193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.armFace ⟨4,1,2,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux703.mp p).1)

private theorem c22194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 703 → ¬ v t A B 1 → ¬ v t A B 12 → ¬ v t A B 19 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 104 3) (fun q => TradeIndex.armTest ⟨4,1,2,0⟩ 1 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 12, 19] (by decide +kernel) (aux703.mp p).2

private theorem c22195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨4,1,2,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux704.mp p).1)

private theorem c22196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 704 → ¬ v t A B 12 → ¬ v t A B 46 → ¬ v t A B 62 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 104 17) (fun q => TradeIndex.armTest ⟨4,1,2,0⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [12, 46, 62] (by decide +kernel) (aux704.mp p).2

private theorem c22197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 703 → ¬ v t A B 704 → ¬ v t A B 12 → False := by
  intro p n0 n1 nb
  rcases (aux702.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux704.mpr hp)
  · exact n0 (aux703.mpr hq)

private theorem c22198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 46 → ¬ v t A B 51 → ¬ v t A B 62 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,2⟩) h (by decide) (by decide)
    ((litPat false 45 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 50 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 61 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 46 → ¬ v t A B 51 → ¬ v t A B 12 → ¬ v t A B 705 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,2,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 45 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 50 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux705.mpr h3)

private theorem c22201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨4,0,2,1⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c22202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat false 64 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨4,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c22205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 1, 2, 0, 3, 3] (TradeIndex.paint ⟨4,0,2,1⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c22206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨4,0,2,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c22207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨4,0,2,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c22210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 706 → ¬ v t A B 87 → ¬ v t A B 98 → ¬ v t A B 105 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 104 3) (fun q => TradeIndex.armTest ⟨4,0,2,1⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [87, 98, 105] (by decide +kernel) (aux706.mp p).2

private theorem c22212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 707 → ¬ v t A B 98 → ¬ v t A B 117 → ¬ v t A B 155 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 104 18) (fun q => TradeIndex.armTest ⟨4,0,2,1⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [98, 117, 155] (by decide +kernel) (aux707.mp p).2

private theorem c22213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 706 → ¬ v t A B 707 → ¬ v t A B 98 → False := by
  intro p n0 n1 nb
  rcases (aux705.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux707.mpr hp)
  · exact n0 (aux706.mpr hq)

private theorem c22214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 46 → ¬ v t A B 62 → ¬ v t A B 1 → ¬ v t A B 708 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 45 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 61 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨2,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux708.mpr h3)

private theorem c22215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.paint ⟨2,1,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨2,1,4,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c22220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 1, 2, 0, 3, 3] (TradeIndex.paint ⟨2,1,4,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c22224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,1,4,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux709.mp p).1)

private theorem c22226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,1,4,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux710.mp p).1)

private theorem c22228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 709 → ¬ v t A B 710 → ¬ v t A B 87 → False := by
  intro p n0 n1 nb
  rcases (aux708.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux710.mpr hp)
  · exact n0 (aux709.mpr hq)

private theorem c22229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 132 → ¬ v t A B 137 → ¬ v t A B 148 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide)
    ((litPat true 45 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 50 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 61 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 132 → ¬ v t A B 137 → ¬ v t A B 98 → ¬ v t A B 711 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,2,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 45 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 50 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux711.mpr h3)

private theorem c22231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.paint ⟨4,0,2,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 2, 3, 0, 4, 4] (TradeIndex.paint ⟨4,0,2,1⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c22233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat true 64 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨4,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c22235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.paint ⟨4,0,2,1⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 1, 2, 0, 3, 3] (TradeIndex.paint ⟨4,0,2,1⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c22237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨4,0,2,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c22238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨4,0,2,1⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux711.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c22240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 712 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.armFace ⟨4,0,2,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux712.mp p).1)

private theorem c22242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 713 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨4,0,2,1⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux713.mp p).1)

private theorem c22244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 711 → ¬ v t A B 712 → ¬ v t A B 713 → ¬ v t A B 12 → False := by
  intro p n0 n1 nb
  rcases (aux711.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 11 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux713.mpr hp)
  · exact n0 (aux712.mpr hq)

private theorem c22245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 132 → ¬ v t A B 148 → ¬ v t A B 87 → ¬ v t A B 714 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 45 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 61 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨2,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux714.mpr h3)

private theorem c22246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.paint ⟨2,1,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨2,1,4,0⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c22248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨2,1,4,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c22249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨2,1,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c22251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 1, 2, 0, 3, 3] (TradeIndex.paint ⟨2,1,4,0⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c22252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨2,1,4,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c22253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨2,1,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c22255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 715 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,1,4,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux715.mp p).1)

private theorem c22257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 716 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.armFace ⟨2,1,4,0⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux716.mp p).1)

private theorem c22259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 715 → ¬ v t A B 716 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux714.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux716.mpr hp)
  · exact n0 (aux715.mpr hq)

private theorem c22260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c22261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 87 → ¬ v t A B 93 → ¬ v t A B 89 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c22262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 1 → ¬ v t A B 51 → ¬ v t A B 36 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 50 35 {3,5,6} {0,1,2} 4 2 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 2, 2] rfl (by decide +kernel))

private theorem c22263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 87 → ¬ v t A B 137 → ¬ v t A B 122 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 50 35 {3,5,6} {0,1,2} 4 2 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 2, 2] rfl (by decide +kernel))

private theorem c22268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux717.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := ((aux724.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 50 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 724 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux724.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := ((aux725.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 50 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 725 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux725.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 1 → ¬ v t A B 717 → ¬ v t A B 724 → ¬ v t A B 725 → ¬ v t A B 9 → False := by
  intro p na717 na724 na725 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106296 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na717 (aux717.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na724 (aux724.mpr hand)
    · exact na725 (aux725.mpr hand)

private theorem c22313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 1 → ¬ v t A B 717 → ¬ v t A B 724 → ¬ v t A B 725 → ¬ v t A B 7 → False := by
  intro p na717 na724 na725 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {0,1,2} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106296 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na717 (aux717.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na724 (aux724.mpr hand)
    · exact na725 (aux725.mpr hand)

private theorem c22315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 95 → False := by
  intro p deny
  have mem := (aux726.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 733 → ¬ v t A B 105 → False := by
  intro p deny
  have mem := ((aux733.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 734 → ¬ v t A B 105 → False := by
  intro p deny
  have mem := ((aux734.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 87 → ¬ v t A B 726 → ¬ v t A B 733 → ¬ v t A B 734 → ¬ v t A B 95 → False := by
  intro p na726 na733 na734 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106296 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na726 (aux726.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na733 (aux733.mpr hand)
    · exact na734 (aux734.mpr hand)

private theorem c22362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := (aux735.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 50 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux735.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 735 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux735.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux736.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 736 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux736.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux737.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 738 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := aux738.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = {0,1,4} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 739 → ¬ v t A B 98 → ¬ v t A B 102 → False := by
  intro p
  have hw := (aux739.mp p).2.2
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = Joint.decode 19 by decide,
      show ({3,5,6} : Finset V).erase 3 = Joint.decode 96 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 96 4)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 96 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [98, 102] (by decide +kernel) hw

private theorem c22384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux740.mp p).2.1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 740 → ¬ v t A B 98 → ¬ v t A B 101 → False := by
  intro p
  have hw := (aux740.mp p).2.2
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = Joint.decode 19 by decide,
      show ({3,5,6} : Finset V).erase 5 = Joint.decode 72 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 72 4)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [98, 101] (by decide +kernel) hw

private theorem c22387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux741.mp p).2.1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 741 → ¬ v t A B 97 → ¬ v t A B 98 → ¬ v t A B 99 → False := by
  intro p
  have hw := (aux741.mp p).2.2
  rw [show insert (4 : V) (({0,1,2} : Finset V).erase 2) = Joint.decode 19 by decide,
      show ({3,5,6} : Finset V).erase 6 = Joint.decode 40 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.endC2Raw 19 40 4)
    (fun q => Joint.decode 19 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 19).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [97, 98, 99] (by decide +kernel) hw

private theorem c22392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 7 → False := by
  intro p; exact (aux742.mp p).elim

private theorem c22394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 3 → False := by
  intro p; exact (aux742.mp p).elim

private theorem c22399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux743.mp p).1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux743.mp p).1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 738 → ¬ v t A B 739 → ¬ v t A B 740 → ¬ v t A B 741 → ¬ v t A B 742 → ¬ v t A B 743 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux737.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux738.mpr h1)
  · have hcases : ∀ d ∈ ({3,5,6} : Finset V), d = 3 ∨ d = 5 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux739.mpr h2)
    · exact n2b (aux740.mpr h2)
    · exact n2c (aux741.mpr h2)
  · exact n3b (aux743.mpr h3)

private theorem c22406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 1 → ¬ v t A B 735 → ¬ v t A B 736 → ¬ v t A B 737 → ¬ v t A B 51 → False := by
  intro p na735 na736 na737 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 50 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106296 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na737 (aux737.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na735 (aux735.mpr hand)
    · exact na736 (aux736.mpr hand)

private theorem c22408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 1 → ¬ v t A B 735 → ¬ v t A B 736 → ¬ v t A B 737 → ¬ v t A B 19 → False := by
  intro p na735 na736 na737 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106296 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na737 (aux737.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na735 (aux735.mpr hand)
    · exact na736 (aux736.mpr hand)

private theorem c22412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := ((aux744.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 89 → False := by
  intro p deny
  have mem := ((aux744.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := ((aux745.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 745 → ¬ v t A B 89 → False := by
  intro p deny
  have mem := ((aux745.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 105 → False := by
  intro p deny
  have mem := (aux746.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 87 → ¬ v t A B 744 → ¬ v t A B 745 → ¬ v t A B 746 → ¬ v t A B 105 → False := by
  intro p na744 na745 na746 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106296 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na746 (aux746.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na744 (aux744.mpr hand)
    · exact na745 (aux745.mpr hand)

private theorem c22550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 5 → ¬ v t A B 55 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 54 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106296 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true) j hj)

private theorem c22551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 5 → ¬ v t A B 40 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 39 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106296 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true) j hj)

private theorem c22552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 5 → ¬ v t A B 24 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106296 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true) j hj)

private theorem c22553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 91 → ¬ v t A B 141 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 54 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106296 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true) j hj)

private theorem c22554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 91 → ¬ v t A B 126 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 39 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106296 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true) j hj)

private theorem c22555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 91 → ¬ v t A B 110 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106296 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106296 3 j = true) j hj)

private theorem c22556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux771.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 69 → False := by
  intro p deny
  have mem := ((aux771.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 68 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := ((aux771.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 61 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 771 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux771.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 12 → ¬ v t A B 771 → ¬ v t A B 16 → False := by
  intro p na771 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106296 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na771 (aux771.mpr hand)

private theorem c22565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 12 → ¬ v t A B 771 → ¬ v t A B 15 → False := by
  intro p na771 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {0,1,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106296 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na771 (aux771.mpr hand)

private theorem c22566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 12 → ¬ v t A B 771 → ¬ v t A B 13 → False := by
  intro p na771 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth false 12 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106296 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na771 (aux771.mpr hand)

private theorem c22567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 99 → False := by
  intro p deny
  have mem := (aux772.mp p).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 155 → False := by
  intro p deny
  have mem := ((aux772.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 68 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux772.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 61 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 105 → False := by
  intro p deny
  have mem := ((aux772.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 772 → ¬ v t A B 107 → False := by
  intro p deny
  have mem := ((aux772.mp p).2.1 4 (by decide)).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide,
      show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 0, 1, 2, 3, 2, 4] rfl {0,1} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 98 → ¬ v t A B 772 → ¬ v t A B 102 → False := by
  intro p na772 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106296 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na772 (aux772.mpr hand)

private theorem c22576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 98 → ¬ v t A B 772 → ¬ v t A B 101 → False := by
  intro p na772 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth true 14 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {0,1,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106296 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na772 (aux772.mpr hand)

private theorem c22577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106296) : v t A B 98 → ¬ v t A B 772 → ¬ v t A B 99 → False := by
  intro p na772 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 11 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
    exact deny ((litBoth true 12 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j = true → ∃ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106296 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106296 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na772 (aux772.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106296 i j = true) : False := by
  have agree : Realizes G t 106296 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106296 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R106296.unsat (v t A B) (show R106296.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 14 (by decide)⟩⟩, ⟨⟨no 15 (by decide), no 16 (by decide)⟩, ⟨no 18 (by decide), no 19 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 20 (by decide), no 22 (by decide)⟩, ⟨no 23 (by decide), no 26 (by decide)⟩⟩, ⟨⟨no 27 (by decide), no 30 (by decide)⟩, ⟨no 31 (by decide), no 32 (by decide)⟩⟩⟩, ⟨⟨⟨no 33 (by decide), no 35 (by decide)⟩, ⟨no 36 (by decide), no 37 (by decide)⟩⟩, ⟨⟨no 38 (by decide), no 39 (by decide)⟩, ⟨no 40 (by decide), no 41 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 42 (by decide), no 43 (by decide)⟩, ⟨no 45 (by decide), no 46 (by decide)⟩⟩, ⟨⟨no 47 (by decide), no 48 (by decide)⟩, ⟨no 50 (by decide), no 51 (by decide)⟩⟩⟩, ⟨⟨⟨no 52 (by decide), no 53 (by decide)⟩, ⟨no 54 (by decide), no 55 (by decide)⟩⟩, ⟨⟨no 56 (by decide), no 57 (by decide)⟩, ⟨no 58 (by decide), no 61 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 64 (by decide), no 65 (by decide)⟩, ⟨no 68 (by decide), no 71 (by decide)⟩⟩, ⟨⟨no 72 (by decide), no 80 (by decide)⟩, ⟨c160 h, c320 h⟩⟩⟩, ⟨⟨⟨row406 h.agree (rest t A B), row407 h.agree (rest t A B)⟩, ⟨row408 h.agree (rest t A B), row409 h.agree (rest t A B)⟩⟩, ⟨⟨row410 h.agree (rest t A B), row411 h.agree (rest t A B)⟩, ⟨row413 h.agree (rest t A B), row480 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row481 h.agree (rest t A B), row485 h.agree (rest t A B)⟩, ⟨row487 h.agree (rest t A B), row494 h.agree (rest t A B)⟩⟩, ⟨⟨row495 h.agree (rest t A B), row513 h.agree (rest t A B)⟩, ⟨row558 h.agree (rest t A B), row559 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row560 h.agree (rest t A B), row561 h.agree (rest t A B)⟩, ⟨row572 h.agree (rest t A B), row574 h.agree (rest t A B)⟩⟩, ⟨⟨row575 h.agree (rest t A B), row581 h.agree (rest t A B)⟩, ⟨row624 h.agree (rest t A B), row625 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row628 h.agree (rest t A B), row629 h.agree (rest t A B)⟩, ⟨row635 h.agree (rest t A B), row642 h.agree (rest t A B)⟩⟩, ⟨⟨row643 h.agree (rest t A B), row669 h.agree (rest t A B)⟩, ⟨row722 h.agree (rest t A B), row724 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row725 h.agree (rest t A B), row728 h.agree (rest t A B)⟩, ⟨row732 h.agree (rest t A B), row734 h.agree (rest t A B)⟩⟩, ⟨⟨row736 h.agree (rest t A B), row737 h.agree (rest t A B)⟩, ⟨row740 h.agree (rest t A B), row741 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row742 h.agree (rest t A B), row743 h.agree (rest t A B)⟩, ⟨row744 h.agree (rest t A B), row750 h.agree (rest t A B)⟩⟩, ⟨⟨row767 h.agree (rest t A B), row780 h.agree (rest t A B)⟩, ⟨row781 h.agree (rest t A B), row868 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row869 h.agree (rest t A B), row873 h.agree (rest t A B)⟩, ⟨row877 h.agree (rest t A B), row886 h.agree (rest t A B)⟩⟩, ⟨⟨row887 h.agree (rest t A B), row913 h.agree (rest t A B)⟩, ⟨row966 h.agree (rest t A B), row967 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row971 h.agree (rest t A B), row973 h.agree (rest t A B)⟩, ⟨row978 h.agree (rest t A B), row980 h.agree (rest t A B)⟩⟩, ⟨⟨row981 h.agree (rest t A B), row985 h.agree (rest t A B)⟩, ⟨row993 h.agree (rest t A B), row1012 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1013 h.agree (rest t A B), row1052 h.agree (rest t A B)⟩, ⟨row1053 h.agree (rest t A B), row1056 h.agree (rest t A B)⟩⟩, ⟨⟨row1057 h.agree (rest t A B), row1066 h.agree (rest t A B)⟩, ⟨row1067 h.agree (rest t A B), row1083 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1087 h.agree (rest t A B), row1128 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1129 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1130 h.agree (rest t A B)⟩⟩, ⟨⟨row1131 h.agree (rest t A B), row1133 h.agree (rest t A B)⟩, ⟨row1154 h.agree (rest t A B), row1228 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1229 h.agree (rest t A B), row1230 h.agree (rest t A B)⟩, ⟨row1231 h.agree (rest t A B), row1289 h.agree (rest t A B)⟩⟩, ⟨⟨row1292 h.agree (rest t A B), row1300 h.agree (rest t A B)⟩, ⟨row1301 h.agree (rest t A B), row1302 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1368 h.agree (rest t A B), row1369 h.agree (rest t A B)⟩, ⟨row1372 h.agree (rest t A B), row1373 h.agree (rest t A B)⟩⟩, ⟨⟨row1462 h.agree (rest t A B), row1463 h.agree (rest t A B)⟩, ⟨row1467 h.agree (rest t A B), row1494 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1565 h.agree (rest t A B), row1568 h.agree (rest t A B)⟩, ⟨row1569 h.agree (rest t A B), row1656 h.agree (rest t A B)⟩⟩, ⟨⟨row1657 h.agree (rest t A B), row1658 h.agree (rest t A B)⟩, ⟨row1659 h.agree (rest t A B), row1726 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1727 h.agree (rest t A B), row1786 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1787 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1790 h.agree (rest t A B)⟩⟩, ⟨⟨row1798 h.agree (rest t A B), row1799 h.agree (rest t A B)⟩, ⟨row1813 h.agree (rest t A B), row1815 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1864 h.agree (rest t A B), row1865 h.agree (rest t A B)⟩, ⟨row1868 h.agree (rest t A B), row1869 h.agree (rest t A B)⟩⟩, ⟨⟨row1948 h.agree (rest t A B), row1950 h.agree (rest t A B)⟩, ⟨row1957 h.agree (rest t A B), row1975 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2068 h.agree (rest t A B), row2069 h.agree (rest t A B)⟩, ⟨row2072 h.agree (rest t A B), row2073 h.agree (rest t A B)⟩⟩, ⟨⟨row2160 h.agree (rest t A B), row2164 h.agree (rest t A B)⟩, ⟨row2165 h.agree (rest t A B), row2166 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2167 h.agree (rest t A B), row2191 h.agree (rest t A B)⟩, ⟨row2226 h.agree (rest t A B), row2227 h.agree (rest t A B)⟩⟩, ⟨⟨row2230 h.agree (rest t A B), row2231 h.agree (rest t A B)⟩, ⟨row2318 h.agree (rest t A B), row2320 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2326 h.agree (rest t A B), row2327 h.agree (rest t A B)⟩, ⟨row2328 h.agree (rest t A B), row2329 h.agree (rest t A B)⟩⟩, ⟨⟨row2345 h.agree (rest t A B), row2416 h.agree (rest t A B)⟩, ⟨row2420 h.agree (rest t A B), row2421 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2500 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2501 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2504 h.agree (rest t A B), row2576 h.agree (rest t A B)⟩⟩, ⟨⟨row2658 h.agree (rest t A B), row2730 h.agree (rest t A B)⟩, ⟨row2822 h.agree (rest t A B), row2828 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2970 h.agree (rest t A B), row3070 h.agree (rest t A B)⟩, ⟨row3152 h.agree (rest t A B), row3232 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3242 h.agree (rest t A B), row3250 h.agree (rest t A B)⟩, ⟨row3296 h.agree (rest t A B), row3402 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3410 h.agree (rest t A B), row3412 h.agree (rest t A B)⟩, ⟨row3476 h.agree (rest t A B), row3566 h.agree (rest t A B)⟩⟩, ⟨⟨row3570 h.agree (rest t A B), row3642 h.agree (rest t A B)⟩, ⟨row3734 h.agree (rest t A B), row3738 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3750 h.agree (rest t A B), row3760 h.agree (rest t A B)⟩, ⟨row3886 h.agree (rest t A B), row3990 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3992 h.agree (rest t A B), row3993 h.agree (rest t A B)⟩, ⟨row4000 h.agree (rest t A B), row4001 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4003 h.agree (rest t A B), row4060 h.agree (rest t A B)⟩, ⟨row4061 h.agree (rest t A B), row4071 h.agree (rest t A B)⟩⟩, ⟨⟨row4074 h.agree (rest t A B), row4075 h.agree (rest t A B)⟩, ⟨row4077 h.agree (rest t A B), row4085 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4160 h.agree (rest t A B), row4161 h.agree (rest t A B)⟩, ⟨row4162 h.agree (rest t A B), row4163 h.agree (rest t A B)⟩⟩, ⟨⟨row4178 h.agree (rest t A B), row4179 h.agree (rest t A B)⟩, ⟨row4248 h.agree (rest t A B), row4249 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4268 h.agree (rest t A B), row4269 h.agree (rest t A B)⟩, ⟨row4328 h.agree (rest t A B), row4329 h.agree (rest t A B)⟩⟩, ⟨⟨row4331 h.agree (rest t A B), row4335 h.agree (rest t A B)⟩, ⟨row4338 h.agree (rest t A B), row4368 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row4416 h.agree (rest t A B), row4417 h.agree (rest t A B)⟩, ⟨row4418 h.agree (rest t A B), row4419 h.agree (rest t A B)⟩⟩, ⟨⟨row4436 h.agree (rest t A B), row4437 h.agree (rest t A B)⟩, ⟨row4498 h.agree (rest t A B), row4500 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4501 h.agree (rest t A B), row4505 h.agree (rest t A B)⟩, ⟨row4507 h.agree (rest t A B), row4513 h.agree (rest t A B)⟩⟩, ⟨⟨row4519 h.agree (rest t A B), row4521 h.agree (rest t A B)⟩, ⟨row4526 h.agree (rest t A B), row4557 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4652 h.agree (rest t A B), row4653 h.agree (rest t A B)⟩, ⟨row4654 h.agree (rest t A B), row4655 h.agree (rest t A B)⟩⟩, ⟨⟨row4656 h.agree (rest t A B), row4667 h.agree (rest t A B)⟩, ⟨row4678 h.agree (rest t A B), row4679 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4694 h.agree (rest t A B), row4744 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4745 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4746 h.agree (rest t A B)⟩⟩, ⟨⟨row4747 h.agree (rest t A B), row4754 h.agree (rest t A B)⟩, ⟨row4755 h.agree (rest t A B), row4757 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4814 h.agree (rest t A B), row4815 h.agree (rest t A B)⟩, ⟨row4828 h.agree (rest t A B), row4829 h.agree (rest t A B)⟩⟩, ⟨⟨row4831 h.agree (rest t A B), row4913 h.agree (rest t A B)⟩, ⟨row4915 h.agree (rest t A B), row4916 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4917 h.agree (rest t A B), row4930 h.agree (rest t A B)⟩, ⟨row4931 h.agree (rest t A B), row5002 h.agree (rest t A B)⟩⟩, ⟨⟨row5003 h.agree (rest t A B), row5020 h.agree (rest t A B)⟩, ⟨row5021 h.agree (rest t A B), row5082 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5083 h.agree (rest t A B), row5087 h.agree (rest t A B)⟩, ⟨row5092 h.agree (rest t A B), row5120 h.agree (rest t A B)⟩⟩, ⟨⟨row5170 h.agree (rest t A B), row5171 h.agree (rest t A B)⟩, ⟨row5173 h.agree (rest t A B), row5184 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5188 h.agree (rest t A B), row5189 h.agree (rest t A B)⟩, ⟨row5200 h.agree (rest t A B), row5252 h.agree (rest t A B)⟩⟩, ⟨⟨row5254 h.agree (rest t A B), row5255 h.agree (rest t A B)⟩, ⟨row5259 h.agree (rest t A B), row5261 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5264 h.agree (rest t A B), row5271 h.agree (rest t A B)⟩, ⟨row5304 h.agree (rest t A B), row5406 h.agree (rest t A B)⟩⟩, ⟨⟨row5407 h.agree (rest t A B), row5409 h.agree (rest t A B)⟩, ⟨row5418 h.agree (rest t A B), row5424 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5425 h.agree (rest t A B), row5498 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5499 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5510 h.agree (rest t A B)⟩⟩, ⟨⟨row5511 h.agree (rest t A B), row5574 h.agree (rest t A B)⟩, ⟨row5575 h.agree (rest t A B), row5578 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5579 h.agree (rest t A B), row5664 h.agree (rest t A B)⟩, ⟨row5665 h.agree (rest t A B), row5718 h.agree (rest t A B)⟩⟩, ⟨⟨row5719 h.agree (rest t A B), row5720 h.agree (rest t A B)⟩, ⟨row5721 h.agree (rest t A B), row5804 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5805 h.agree (rest t A B), row5806 h.agree (rest t A B)⟩, ⟨row5831 h.agree (rest t A B), row5843 h.agree (rest t A B)⟩⟩, ⟨⟨row5918 h.agree (rest t A B), row5919 h.agree (rest t A B)⟩, ⟨row5920 h.agree (rest t A B), row6004 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6006 h.agree (rest t A B), row6007 h.agree (rest t A B)⟩, ⟨row6031 h.agree (rest t A B), row6106 h.agree (rest t A B)⟩⟩, ⟨⟨row6110 h.agree (rest t A B), row6111 h.agree (rest t A B)⟩, ⟨row6196 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6197 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row6198 h.agree (rest t A B), row6199 h.agree (rest t A B)⟩, ⟨row6200 h.agree (rest t A B), row6201 h.agree (rest t A B)⟩⟩, ⟨⟨row6265 h.agree (rest t A B), row6266 h.agree (rest t A B)⟩, ⟨row6267 h.agree (rest t A B), row6278 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6279 h.agree (rest t A B), row6356 h.agree (rest t A B)⟩, ⟨row6357 h.agree (rest t A B), row6358 h.agree (rest t A B)⟩⟩, ⟨⟨row6359 h.agree (rest t A B), row6367 h.agree (rest t A B)⟩, ⟨row6428 h.agree (rest t A B), row6429 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6431 h.agree (rest t A B), row6443 h.agree (rest t A B)⟩, ⟨row6502 h.agree (rest t A B), row6503 h.agree (rest t A B)⟩⟩, ⟨⟨row6505 h.agree (rest t A B), row6511 h.agree (rest t A B)⟩, ⟨row6526 h.agree (rest t A B), row6527 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6535 h.agree (rest t A B), row6594 h.agree (rest t A B)⟩, ⟨row6595 h.agree (rest t A B), row6596 h.agree (rest t A B)⟩⟩, ⟨⟨row6597 h.agree (rest t A B), row6598 h.agree (rest t A B)⟩, ⟨row6600 h.agree (rest t A B), row6601 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6606 h.agree (rest t A B), row6607 h.agree (rest t A B)⟩, ⟨row6608 h.agree (rest t A B), row6617 h.agree (rest t A B)⟩⟩, ⟨⟨row6680 h.agree (rest t A B), row6681 h.agree (rest t A B)⟩, ⟨row6685 h.agree (rest t A B), row6689 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6697 h.agree (rest t A B), row6712 h.agree (rest t A B)⟩, ⟨row6713 h.agree (rest t A B), row6794 h.agree (rest t A B)⟩⟩, ⟨⟨row6795 h.agree (rest t A B), row6796 h.agree (rest t A B)⟩, ⟨row6797 h.agree (rest t A B), row6808 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6874 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6875 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6877 h.agree (rest t A B), row6878 h.agree (rest t A B)⟩⟩, ⟨⟨row6879 h.agree (rest t A B), row6883 h.agree (rest t A B)⟩, ⟨row6943 h.agree (rest t A B), row6944 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6945 h.agree (rest t A B), row6956 h.agree (rest t A B)⟩, ⟨row6957 h.agree (rest t A B), row6989 h.agree (rest t A B)⟩⟩, ⟨⟨row7034 h.agree (rest t A B), row7035 h.agree (rest t A B)⟩, ⟨row7045 h.agree (rest t A B), row7106 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7107 h.agree (rest t A B), row7108 h.agree (rest t A B)⟩, ⟨row7109 h.agree (rest t A B), row7121 h.agree (rest t A B)⟩⟩, ⟨⟨row7145 h.agree (rest t A B), row7181 h.agree (rest t A B)⟩, ⟨row7183 h.agree (rest t A B), row7189 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7192 h.agree (rest t A B), row7193 h.agree (rest t A B)⟩, ⟨row7203 h.agree (rest t A B), row7273 h.agree (rest t A B)⟩⟩, ⟨⟨row7275 h.agree (rest t A B), row7278 h.agree (rest t A B)⟩, ⟨row7279 h.agree (rest t A B), row7284 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7285 h.agree (rest t A B), row7287 h.agree (rest t A B)⟩, ⟨row7295 h.agree (rest t A B), row7357 h.agree (rest t A B)⟩⟩, ⟨⟨row7359 h.agree (rest t A B), row7363 h.agree (rest t A B)⟩, ⟨row7367 h.agree (rest t A B), row7372 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7373 h.agree (rest t A B), row7383 h.agree (rest t A B)⟩, ⟨row7473 h.agree (rest t A B), row7474 h.agree (rest t A B)⟩⟩, ⟨⟨row7475 h.agree (rest t A B), row7487 h.agree (rest t A B)⟩, ⟨row7552 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7553 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row7556 h.agree (rest t A B), row7557 h.agree (rest t A B)⟩, ⟨row7566 h.agree (rest t A B), row7567 h.agree (rest t A B)⟩⟩, ⟨⟨row7631 h.agree (rest t A B), row7632 h.agree (rest t A B)⟩, ⟨row7633 h.agree (rest t A B), row7640 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7641 h.agree (rest t A B), row7673 h.agree (rest t A B)⟩, ⟨row7718 h.agree (rest t A B), row7724 h.agree (rest t A B)⟩⟩, ⟨⟨row7725 h.agree (rest t A B), row7729 h.agree (rest t A B)⟩, ⟨row7806 h.agree (rest t A B), row7807 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7808 h.agree (rest t A B), row7809 h.agree (rest t A B)⟩, ⟨row7829 h.agree (rest t A B), row7886 h.agree (rest t A B)⟩⟩, ⟨⟨row7887 h.agree (rest t A B), row7892 h.agree (rest t A B)⟩, ⟨row7893 h.agree (rest t A B), row7908 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7912 h.agree (rest t A B), row7968 h.agree (rest t A B)⟩, ⟨row7969 h.agree (rest t A B), row7971 h.agree (rest t A B)⟩⟩, ⟨⟨row7981 h.agree (rest t A B), row7997 h.agree (rest t A B)⟩, ⟨row8092 h.agree (rest t A B), row8093 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8098 h.agree (rest t A B), row8103 h.agree (rest t A B)⟩, ⟨row8125 h.agree (rest t A B), row8180 h.agree (rest t A B)⟩⟩, ⟨⟨row8181 h.agree (rest t A B), row8188 h.agree (rest t A B)⟩, ⟨row8195 h.agree (rest t A B), row8197 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8219 h.agree (rest t A B), row8288 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8289 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8292 h.agree (rest t A B)⟩⟩, ⟨⟨row8293 h.agree (rest t A B), row8302 h.agree (rest t A B)⟩, ⟨row8303 h.agree (rest t A B), row8368 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8376 h.agree (rest t A B), row8377 h.agree (rest t A B)⟩, ⟨row8454 h.agree (rest t A B), row8455 h.agree (rest t A B)⟩⟩, ⟨⟨row8458 h.agree (rest t A B), row8459 h.agree (rest t A B)⟩, ⟨row8542 h.agree (rest t A B), row8543 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row8544 h.agree (rest t A B), row8622 h.agree (rest t A B)⟩, ⟨row8623 h.agree (rest t A B), row8628 h.agree (rest t A B)⟩⟩, ⟨⟨row8629 h.agree (rest t A B), row8630 h.agree (rest t A B)⟩, ⟨row8642 h.agree (rest t A B), row8643 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8704 h.agree (rest t A B), row8705 h.agree (rest t A B)⟩, ⟨row8712 h.agree (rest t A B), row8714 h.agree (rest t A B)⟩⟩, ⟨⟨row8719 h.agree (rest t A B), row8731 h.agree (rest t A B)⟩, ⟨row8743 h.agree (rest t A B), row8828 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8829 h.agree (rest t A B), row8832 h.agree (rest t A B)⟩, ⟨row8838 h.agree (rest t A B), row8914 h.agree (rest t A B)⟩⟩, ⟨⟨row8916 h.agree (rest t A B), row8917 h.agree (rest t A B)⟩, ⟨row8922 h.agree (rest t A B), row8926 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8941 h.agree (rest t A B), row9024 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9025 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9028 h.agree (rest t A B)⟩⟩, ⟨⟨row9108 h.agree (rest t A B), row9194 h.agree (rest t A B)⟩, ⟨row9246 h.agree (rest t A B), row9350 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9382 h.agree (rest t A B), row9472 h.agree (rest t A B)⟩, ⟨row9550 h.agree (rest t A B), row9568 h.agree (rest t A B)⟩⟩, ⟨⟨row9644 h.agree (rest t A B), row9730 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9734 h.agree (rest t A B), row9735 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9738 h.agree (rest t A B), row9786 h.agree (rest t A B)⟩, ⟨row9802 h.agree (rest t A B), row9803 h.agree (rest t A B)⟩⟩, ⟨⟨row9878 h.agree (rest t A B), row9879 h.agree (rest t A B)⟩, ⟨row9880 h.agree (rest t A B), row9881 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9884 h.agree (rest t A B), row9950 h.agree (rest t A B)⟩, ⟨row9956 h.agree (rest t A B), row9957 h.agree (rest t A B)⟩⟩, ⟨⟨row10044 h.agree (rest t A B), row10045 h.agree (rest t A B)⟩, ⟨row10048 h.agree (rest t A B), row10053 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10124 h.agree (rest t A B), row10130 h.agree (rest t A B)⟩, ⟨row10131 h.agree (rest t A B), row10218 h.agree (rest t A B)⟩⟩, ⟨⟨row10220 h.agree (rest t A B), row10221 h.agree (rest t A B)⟩, ⟨row10224 h.agree (rest t A B), row10228 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10230 h.agree (rest t A B), row10232 h.agree (rest t A B)⟩, ⟨row10236 h.agree (rest t A B), row10238 h.agree (rest t A B)⟩⟩, ⟨⟨row10240 h.agree (rest t A B), row10243 h.agree (rest t A B)⟩, ⟨row10364 h.agree (rest t A B), row10380 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10381 h.agree (rest t A B), row10452 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10453 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10456 h.agree (rest t A B)⟩⟩, ⟨⟨row10457 h.agree (rest t A B), row10463 h.agree (rest t A B)⟩, ⟨row10522 h.agree (rest t A B), row10523 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10529 h.agree (rest t A B), row10607 h.agree (rest t A B)⟩, ⟨row10608 h.agree (rest t A B), row10609 h.agree (rest t A B)⟩⟩, ⟨⟨row10611 h.agree (rest t A B), row10704 h.agree (rest t A B)⟩, ⟨row10705 h.agree (rest t A B), row10707 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10783 h.agree (rest t A B), row10785 h.agree (rest t A B)⟩, ⟨row10788 h.agree (rest t A B), row10789 h.agree (rest t A B)⟩⟩, ⟨⟨row10790 h.agree (rest t A B), row10791 h.agree (rest t A B)⟩, ⟨row10866 h.agree (rest t A B), row10867 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10887 h.agree (rest t A B), row10905 h.agree (rest t A B)⟩, ⟨row10967 h.agree (rest t A B), row10979 h.agree (rest t A B)⟩⟩, ⟨⟨row10984 h.agree (rest t A B), row10985 h.agree (rest t A B)⟩, ⟨row10988 h.agree (rest t A B), row10989 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11102 h.agree (rest t A B), row11103 h.agree (rest t A B)⟩, ⟨row11109 h.agree (rest t A B), row11116 h.agree (rest t A B)⟩⟩, ⟨⟨row11117 h.agree (rest t A B), row11129 h.agree (rest t A B)⟩, ⟨row11198 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11199 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row11202 h.agree (rest t A B), row11203 h.agree (rest t A B)⟩, ⟨row11208 h.agree (rest t A B), row11209 h.agree (rest t A B)⟩⟩, ⟨⟨row11268 h.agree (rest t A B), row11269 h.agree (rest t A B)⟩, ⟨row11274 h.agree (rest t A B), row11275 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11352 h.agree (rest t A B), row11353 h.agree (rest t A B)⟩, ⟨row11354 h.agree (rest t A B), row11355 h.agree (rest t A B)⟩⟩, ⟨⟨row11356 h.agree (rest t A B), row11357 h.agree (rest t A B)⟩, ⟨row11450 h.agree (rest t A B), row11451 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row11452 h.agree (rest t A B), row11453 h.agree (rest t A B)⟩, ⟨row11528 h.agree (rest t A B), row11529 h.agree (rest t A B)⟩⟩, ⟨⟨row11610 h.agree (rest t A B), row11611 h.agree (rest t A B)⟩, ⟨row11613 h.agree (rest t A B), row11630 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11631 h.agree (rest t A B), row11712 h.agree (rest t A B)⟩, ⟨row11713 h.agree (rest t A B), row11717 h.agree (rest t A B)⟩⟩, ⟨⟨row11722 h.agree (rest t A B), row11755 h.agree (rest t A B)⟩, ⟨row11848 h.agree (rest t A B), row11849 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11853 h.agree (rest t A B), row11855 h.agree (rest t A B)⟩, ⟨row11860 h.agree (rest t A B), row11863 h.agree (rest t A B)⟩⟩, ⟨⟨row11867 h.agree (rest t A B), row11875 h.agree (rest t A B)⟩, ⟨row11944 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11945 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row11946 h.agree (rest t A B), row11947 h.agree (rest t A B)⟩, ⟨row12014 h.agree (rest t A B), row12015 h.agree (rest t A B)⟩⟩, ⟨⟨row12096 h.agree (rest t A B), row12097 h.agree (rest t A B)⟩, ⟨row12154 h.agree (rest t A B), row12155 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12234 h.agree (rest t A B), row12235 h.agree (rest t A B)⟩, ⟨row12260 h.agree (rest t A B), row12348 h.agree (rest t A B)⟩⟩, ⟨⟨row12349 h.agree (rest t A B), row12350 h.agree (rest t A B)⟩, ⟨row12430 h.agree (rest t A B), row12431 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12454 h.agree (rest t A B), row12522 h.agree (rest t A B)⟩, ⟨row12524 h.agree (rest t A B), row12525 h.agree (rest t A B)⟩⟩, ⟨⟨row12604 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12605 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12606 h.agree (rest t A B), row12607 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12608 h.agree (rest t A B), row12609 h.agree (rest t A B)⟩, ⟨row12672 h.agree (rest t A B), row12673 h.agree (rest t A B)⟩⟩, ⟨⟨row12674 h.agree (rest t A B), row12675 h.agree (rest t A B)⟩, ⟨row12676 h.agree (rest t A B), row12677 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12752 h.agree (rest t A B), row12753 h.agree (rest t A B)⟩, ⟨row12754 h.agree (rest t A B), row12760 h.agree (rest t A B)⟩⟩, ⟨⟨row12832 h.agree (rest t A B), row12833 h.agree (rest t A B)⟩, ⟨row12834 h.agree (rest t A B), row12835 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12842 h.agree (rest t A B), row12843 h.agree (rest t A B)⟩, ⟨row12896 h.agree (rest t A B), row12897 h.agree (rest t A B)⟩⟩, ⟨⟨row12898 h.agree (rest t A B), row12902 h.agree (rest t A B)⟩, ⟨row12904 h.agree (rest t A B), row12905 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12907 h.agree (rest t A B), row12913 h.agree (rest t A B)⟩, ⟨row12921 h.agree (rest t A B), row12982 h.agree (rest t A B)⟩⟩, ⟨⟨row12983 h.agree (rest t A B), row12986 h.agree (rest t A B)⟩, ⟨row12989 h.agree (rest t A B), row12994 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12995 h.agree (rest t A B), row12996 h.agree (rest t A B)⟩, ⟨row13074 h.agree (rest t A B), row13076 h.agree (rest t A B)⟩⟩, ⟨⟨row13085 h.agree (rest t A B), row13087 h.agree (rest t A B)⟩, ⟨row13094 h.agree (rest t A B), row13109 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13170 h.agree (rest t A B), row13171 h.agree (rest t A B)⟩, ⟨row13172 h.agree (rest t A B), row13173 h.agree (rest t A B)⟩⟩, ⟨⟨row13256 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13257 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13258 h.agree (rest t A B), row13259 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13260 h.agree (rest t A B), row13261 h.agree (rest t A B)⟩, ⟨row13324 h.agree (rest t A B), row13325 h.agree (rest t A B)⟩⟩, ⟨⟨row13326 h.agree (rest t A B), row13327 h.agree (rest t A B)⟩, ⟨row13328 h.agree (rest t A B), row13329 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13404 h.agree (rest t A B), row13405 h.agree (rest t A B)⟩, ⟨row13406 h.agree (rest t A B), row13412 h.agree (rest t A B)⟩⟩, ⟨⟨row13413 h.agree (rest t A B), row13484 h.agree (rest t A B)⟩, ⟨row13485 h.agree (rest t A B), row13486 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13487 h.agree (rest t A B), row13495 h.agree (rest t A B)⟩, ⟨row13548 h.agree (rest t A B), row13549 h.agree (rest t A B)⟩⟩, ⟨⟨row13550 h.agree (rest t A B), row13554 h.agree (rest t A B)⟩, ⟨row13556 h.agree (rest t A B), row13557 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13559 h.agree (rest t A B), row13571 h.agree (rest t A B)⟩, ⟨row13634 h.agree (rest t A B), row13635 h.agree (rest t A B)⟩⟩, ⟨⟨row13638 h.agree (rest t A B), row13646 h.agree (rest t A B)⟩, ⟨row13647 h.agree (rest t A B), row13648 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row13649 h.agree (rest t A B), row13726 h.agree (rest t A B)⟩, ⟨row13727 h.agree (rest t A B), row13728 h.agree (rest t A B)⟩⟩, ⟨⟨row13729 h.agree (rest t A B), row13737 h.agree (rest t A B)⟩, ⟨row13739 h.agree (rest t A B), row13746 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13753 h.agree (rest t A B), row13822 h.agree (rest t A B)⟩, ⟨row13823 h.agree (rest t A B), row13824 h.agree (rest t A B)⟩⟩, ⟨⟨row13825 h.agree (rest t A B), row13908 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13909 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13910 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13912 h.agree (rest t A B), row13913 h.agree (rest t A B)⟩, ⟨row13972 h.agree (rest t A B), row13974 h.agree (rest t A B)⟩⟩, ⟨⟨row13975 h.agree (rest t A B), row14005 h.agree (rest t A B)⟩, ⟨row14062 h.agree (rest t A B), row14066 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14067 h.agree (rest t A B), row14136 h.agree (rest t A B)⟩, ⟨row14137 h.agree (rest t A B), row14138 h.agree (rest t A B)⟩⟩, ⟨⟨row14155 h.agree (rest t A B), row14218 h.agree (rest t A B)⟩, ⟨row14219 h.agree (rest t A B), row14226 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14227 h.agree (rest t A B), row14244 h.agree (rest t A B)⟩, ⟨row14306 h.agree (rest t A B), row14308 h.agree (rest t A B)⟩⟩, ⟨⟨row14312 h.agree (rest t A B), row14314 h.agree (rest t A B)⟩, ⟨row14335 h.agree (rest t A B), row14424 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14425 h.agree (rest t A B), row14430 h.agree (rest t A B)⟩, ⟨row14455 h.agree (rest t A B), row14504 h.agree (rest t A B)⟩⟩, ⟨⟨row14506 h.agree (rest t A B), row14514 h.agree (rest t A B)⟩, ⟨row14539 h.agree (rest t A B), row14545 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14594 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14595 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14596 h.agree (rest t A B), row14598 h.agree (rest t A B)⟩⟩, ⟨⟨row14599 h.agree (rest t A B), row14658 h.agree (rest t A B)⟩, ⟨row14660 h.agree (rest t A B), row14661 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14748 h.agree (rest t A B), row14750 h.agree (rest t A B)⟩, ⟨row14751 h.agree (rest t A B), row14822 h.agree (rest t A B)⟩⟩, ⟨⟨row14823 h.agree (rest t A B), row14824 h.agree (rest t A B)⟩, ⟨row14904 h.agree (rest t A B), row14905 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14912 h.agree (rest t A B), row14921 h.agree (rest t A B)⟩, ⟨row14992 h.agree (rest t A B), row14993 h.agree (rest t A B)⟩⟩, ⟨⟨row15002 h.agree (rest t A B), row15018 h.agree (rest t A B)⟩, ⟨row15110 h.agree (rest t A B), row15111 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15122 h.agree (rest t A B), row15190 h.agree (rest t A B)⟩, ⟨row15193 h.agree (rest t A B), row15194 h.agree (rest t A B)⟩⟩, ⟨⟨row15202 h.agree (rest t A B), row15216 h.agree (rest t A B)⟩, ⟨row15280 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15281 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row15942 h.agree (rest t A B), row16004 h.agree (rest t A B)⟩, ⟨row16064 h.agree (rest t A B), row16160 h.agree (rest t A B)⟩⟩, ⟨⟨row16242 h.agree (rest t A B), row16320 h.agree (rest t A B)⟩, ⟨row16414 h.agree (rest t A B), row16550 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16620 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16622 h.agree (rest t A B)⟩, ⟨row16623 h.agree (rest t A B), row16624 h.agree (rest t A B)⟩⟩, ⟨⟨row16678 h.agree (rest t A B), row16684 h.agree (rest t A B)⟩, ⟨row16685 h.agree (rest t A B), row16746 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16751 h.agree (rest t A B), row16842 h.agree (rest t A B)⟩, ⟨row16843 h.agree (rest t A B), row16920 h.agree (rest t A B)⟩⟩, ⟨⟨row16921 h.agree (rest t A B), row16924 h.agree (rest t A B)⟩, ⟨row17002 h.agree (rest t A B), row17003 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17096 h.agree (rest t A B), row17141 h.agree (rest t A B)⟩, ⟨row17148 h.agree (rest t A B), row17232 h.agree (rest t A B)⟩⟩, ⟨⟨row17244 h.agree (rest t A B), row17245 h.agree (rest t A B)⟩, ⟨row17302 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17303 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row17304 h.agree (rest t A B), row17306 h.agree (rest t A B)⟩, ⟨row17382 h.agree (rest t A B), row17444 h.agree (rest t A B)⟩⟩, ⟨⟨row17520 h.agree (rest t A B), row17522 h.agree (rest t A B)⟩, ⟨row17628 h.agree (rest t A B), row17718 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17720 h.agree (rest t A B), row17802 h.agree (rest t A B)⟩, ⟨row17808 h.agree (rest t A B), row17882 h.agree (rest t A B)⟩⟩, ⟨⟨row17900 h.agree (rest t A B), row18028 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18030 h.agree (rest t A B), row18031 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row18108 h.agree (rest t A B), row18109 h.agree (rest t A B)⟩, ⟨row18170 h.agree (rest t A B), row18171 h.agree (rest t A B)⟩⟩, ⟨⟨row18188 h.agree (rest t A B), row18246 h.agree (rest t A B)⟩, ⟨row18248 h.agree (rest t A B), row18249 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18250 h.agree (rest t A B), row18354 h.agree (rest t A B)⟩, ⟨row18355 h.agree (rest t A B), row18444 h.agree (rest t A B)⟩⟩, ⟨⟨row18445 h.agree (rest t A B), row18446 h.agree (rest t A B)⟩, ⟨row18528 h.agree (rest t A B), row18532 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18537 h.agree (rest t A B), row18538 h.agree (rest t A B)⟩, ⟨row18606 h.agree (rest t A B), row18618 h.agree (rest t A B)⟩⟩, ⟨⟨row18628 h.agree (rest t A B), row18631 h.agree (rest t A B)⟩, ⟨row18754 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18755 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row18756 h.agree (rest t A B), row18757 h.agree (rest t A B)⟩, ⟨row18759 h.agree (rest t A B), row18760 h.agree (rest t A B)⟩⟩, ⟨⟨row18771 h.agree (rest t A B), row18838 h.agree (rest t A B)⟩, ⟨row18839 h.agree (rest t A B), row18841 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18898 h.agree (rest t A B), row18899 h.agree (rest t A B)⟩, ⟨row18907 h.agree (rest t A B), row18984 h.agree (rest t A B)⟩⟩, ⟨⟨row18985 h.agree (rest t A B), row18987 h.agree (rest t A B)⟩, ⟨row18988 h.agree (rest t A B), row18989 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19087 h.agree (rest t A B), row19088 h.agree (rest t A B)⟩, ⟨row19089 h.agree (rest t A B), row19150 h.agree (rest t A B)⟩⟩, ⟨⟨row19151 h.agree (rest t A B), row19152 h.agree (rest t A B)⟩, ⟨row19153 h.agree (rest t A B), row19232 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19233 h.agree (rest t A B), row19235 h.agree (rest t A B)⟩, ⟨row19239 h.agree (rest t A B), row19246 h.agree (rest t A B)⟩⟩, ⟨⟨row19300 h.agree (rest t A B), row19302 h.agree (rest t A B)⟩, ⟨row19303 h.agree (rest t A B), row19307 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19309 h.agree (rest t A B), row19321 h.agree (rest t A B)⟩, ⟨row19434 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19435 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19436 h.agree (rest t A B), row19437 h.agree (rest t A B)⟩, ⟨row19438 h.agree (rest t A B), row19439 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row19498 h.agree (rest t A B), row19499 h.agree (rest t A B)⟩, ⟨row19500 h.agree (rest t A B), row19501 h.agree (rest t A B)⟩⟩, ⟨⟨row19556 h.agree (rest t A B), row19557 h.agree (rest t A B)⟩, ⟨row19558 h.agree (rest t A B), row19640 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19641 h.agree (rest t A B), row19642 h.agree (rest t A B)⟩, ⟨row19722 h.agree (rest t A B), row19730 h.agree (rest t A B)⟩⟩, ⟨⟨row19731 h.agree (rest t A B), row19810 h.agree (rest t A B)⟩, ⟨row19811 h.agree (rest t A B), row19812 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19886 h.agree (rest t A B), row19887 h.agree (rest t A B)⟩, ⟨row19888 h.agree (rest t A B), row19899 h.agree (rest t A B)⟩⟩, ⟨⟨row19992 h.agree (rest t A B), row19994 h.agree (rest t A B)⟩, ⟨row19995 h.agree (rest t A B), row20002 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20009 h.agree (rest t A B), row20082 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20083 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20084 h.agree (rest t A B)⟩⟩, ⟨⟨row20086 h.agree (rest t A B), row20087 h.agree (rest t A B)⟩, ⟨row20146 h.agree (rest t A B), row20147 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20148 h.agree (rest t A B), row20158 h.agree (rest t A B)⟩, ⟨row20160 h.agree (rest t A B), row20204 h.agree (rest t A B)⟩⟩, ⟨⟨row20205 h.agree (rest t A B), row20206 h.agree (rest t A B)⟩, ⟨row20288 h.agree (rest t A B), row20289 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20290 h.agree (rest t A B), row20370 h.agree (rest t A B)⟩, ⟨row20378 h.agree (rest t A B), row20379 h.agree (rest t A B)⟩⟩, ⟨⟨row20458 h.agree (rest t A B), row20459 h.agree (rest t A B)⟩, ⟨row20534 h.agree (rest t A B), row20535 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20536 h.agree (rest t A B), row20640 h.agree (rest t A B)⟩, ⟨row20642 h.agree (rest t A B), row20643 h.agree (rest t A B)⟩⟩, ⟨⟨row20650 h.agree (rest t A B), row20730 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20731 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20732 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20733 h.agree (rest t A B), row20734 h.agree (rest t A B)⟩, ⟨row20735 h.agree (rest t A B), row20746 h.agree (rest t A B)⟩⟩, ⟨⟨row20747 h.agree (rest t A B), row20798 h.agree (rest t A B)⟩, ⟨row20799 h.agree (rest t A B), row20800 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row20801 h.agree (rest t A B), row20802 h.agree (rest t A B)⟩, ⟨row20803 h.agree (rest t A B), row20804 h.agree (rest t A B)⟩⟩, ⟨⟨row20805 h.agree (rest t A B), row20810 h.agree (rest t A B)⟩, ⟨row20811 h.agree (rest t A B), row20812 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20835 h.agree (rest t A B), row20868 h.agree (rest t A B)⟩, ⟨row20869 h.agree (rest t A B), row20870 h.agree (rest t A B)⟩⟩, ⟨⟨row20871 h.agree (rest t A B), row20905 h.agree (rest t A B)⟩, ⟨row20952 h.agree (rest t A B), row20953 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20960 h.agree (rest t A B), row20961 h.agree (rest t A B)⟩, ⟨row20962 h.agree (rest t A B), row20963 h.agree (rest t A B)⟩⟩, ⟨⟨row21003 h.agree (rest t A B), row21044 h.agree (rest t A B)⟩, ⟨row21045 h.agree (rest t A B), row21046 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21047 h.agree (rest t A B), row21114 h.agree (rest t A B)⟩, ⟨row21115 h.agree (rest t A B), row21116 h.agree (rest t A B)⟩⟩, ⟨⟨row21118 h.agree (rest t A B), row21119 h.agree (rest t A B)⟩, ⟨row21184 h.agree (rest t A B), row21185 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21186 h.agree (rest t A B), row21192 h.agree (rest t A B)⟩, ⟨row21193 h.agree (rest t A B), row21194 h.agree (rest t A B)⟩⟩, ⟨⟨row21268 h.agree (rest t A B), row21270 h.agree (rest t A B)⟩, ⟨row21271 h.agree (rest t A B), row21278 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21279 h.agree (rest t A B), row21280 h.agree (rest t A B)⟩, ⟨row21288 h.agree (rest t A B), row21358 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21359 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21360 h.agree (rest t A B)⟩, ⟨row21363 h.agree (rest t A B), row21373 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21454 h.agree (rest t A B), row21455 h.agree (rest t A B)⟩, ⟨row21465 h.agree (rest t A B), row21564 h.agree (rest t A B)⟩⟩, ⟨⟨row21565 h.agree (rest t A B), row21632 h.agree (rest t A B)⟩, ⟨row21633 h.agree (rest t A B), row21718 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21719 h.agree (rest t A B), row21721 h.agree (rest t A B)⟩, ⟨row21786 h.agree (rest t A B), row21787 h.agree (rest t A B)⟩⟩, ⟨⟨row21789 h.agree (rest t A B), row21878 h.agree (rest t A B)⟩, ⟨row21879 h.agree (rest t A B), row21884 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row21885 h.agree (rest t A B), row21893 h.agree (rest t A B)⟩, ⟨row21944 h.agree (rest t A B), row21945 h.agree (rest t A B)⟩⟩, ⟨⟨row21950 h.agree (rest t A B), row22006 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22007 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c22008 h⟩⟩⟩, ⟨⟨⟨c22009 h, c22010⟩, ⟨c22011, c22012⟩⟩, ⟨⟨c22013, c22014⟩, ⟨c22015, c22016⟩⟩⟩⟩, ⟨⟨⟨⟨c22019, c22021⟩, ⟨c22023, c22024 h⟩⟩, ⟨⟨c22026, c22027⟩, ⟨c22028, c22030⟩⟩⟩, ⟨⟨⟨c22031, c22032⟩, ⟨c22039 h, c22040 h⟩⟩, ⟨⟨c22041, c22042⟩, ⟨c22043, c22045⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c22046, c22047⟩, ⟨c22050, c22052⟩⟩, ⟨⟨c22054, c22055 h⟩, ⟨c22056, c22057⟩⟩⟩, ⟨⟨⟨c22058, c22059⟩, ⟨c22061, c22062⟩⟩, ⟨⟨c22063, c22070 h⟩, ⟨c22071 h, c22072⟩⟩⟩⟩, ⟨⟨⟨⟨c22073, c22074⟩, ⟨c22075, c22076⟩⟩, ⟨⟨c22078, c22079⟩, ⟨c22081, c22083⟩⟩⟩, ⟨⟨⟨c22085, c22086 h⟩, ⟨c22088, c22089⟩⟩, ⟨⟨c22092, c22093⟩, ⟨c22094, c22101 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c22102 h, c22104⟩, ⟨c22105, c22106⟩⟩, ⟨⟨c22108, c22109⟩, ⟨c22110, c22112⟩⟩⟩, ⟨⟨⟨c22113 h, c22114⟩, ⟨c22115 h, c22116⟩⟩, ⟨⟨c22117 h, c22118⟩, ⟨c22119, c22120⟩⟩⟩⟩, ⟨⟨⟨⟨c22122, c22123⟩, ⟨c22124, c22128 h⟩⟩, ⟨⟨c22130 h, c22131⟩, ⟨c22132 h, c22134 h⟩⟩⟩, ⟨⟨⟨c22136 h, c22137 h⟩, ⟨c22138, c22139⟩⟩, ⟨⟨c22141, c22142⟩, ⟨c22143, c22147⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c22149, c22151⟩, ⟨c22152 h, c22153⟩⟩, ⟨⟨c22154, c22155⟩, ⟨c22157, c22158⟩⟩⟩, ⟨⟨⟨c22159, c22160⟩, ⟨c22167 h, c22168 h⟩⟩, ⟨⟨c22169, c22170⟩, ⟨c22171, c22174⟩⟩⟩⟩, ⟨⟨⟨⟨c22178, c22179 h⟩, ⟨c22180, c22181 h⟩⟩, ⟨⟨c22182, c22183 h⟩, ⟨c22185, c22186⟩⟩⟩, ⟨⟨⟨c22188, c22189⟩, ⟨c22190, c22191⟩⟩, ⟨⟨c22193, c22194 h⟩, ⟨c22195, c22196 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c22197, c22198 h⟩, ⟨c22199 h, c22201⟩⟩, ⟨⟨c22202, c22205⟩, ⟨c22206, c22207⟩⟩⟩, ⟨⟨⟨c22210 h, c22212 h⟩, ⟨c22213, c22214 h⟩⟩, ⟨⟨c22215, c22216⟩, ⟨c22220, c22224⟩⟩⟩⟩, ⟨⟨⟨⟨c22226, c22228⟩, ⟨c22229 h, c22230 h⟩⟩, ⟨⟨c22231, c22232⟩, ⟨c22233, c22235⟩⟩⟩, ⟨⟨⟨c22236, c22237⟩, ⟨c22238, c22240⟩⟩, ⟨⟨c22242, c22244⟩, ⟨c22245 h, c22246⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c22247, c22248⟩, ⟨c22249, c22251⟩⟩, ⟨⟨c22252, c22253⟩, ⟨c22255, c22257⟩⟩⟩, ⟨⟨⟨c22259, c22260 h⟩, ⟨c22261 h, c22262 h⟩⟩, ⟨⟨c22263 h, c22268⟩, ⟨c22297, c22301⟩⟩⟩⟩, ⟨⟨⟨⟨c22305, c22309⟩, ⟨c22312 h, c22313 h⟩⟩, ⟨⟨c22315, c22348⟩, ⟨c22356, c22359 h⟩⟩⟩, ⟨⟨⟨c22362, c22365⟩, ⟨c22367, c22373⟩⟩, ⟨⟨c22375, c22378⟩, ⟨c22379, c22382 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c22384, c22385 h⟩, ⟨c22387, c22388 h⟩⟩, ⟨⟨c22392, c22394⟩, ⟨c22399, c22401⟩⟩⟩, ⟨⟨⟨c22405, c22406 h⟩, ⟨c22408 h, c22412⟩⟩, ⟨⟨c22414, c22420⟩, ⟨c22422, c22425⟩⟩⟩⟩, ⟨⟨⟨⟨c22455 h, c22550 h⟩, ⟨c22551 h, c22552 h⟩⟩, ⟨⟨c22553 h, c22554 h⟩, ⟨c22555 h, c22556⟩⟩⟩, ⟨⟨⟨c22557, c22559⟩, ⟨c22561, c22564 h⟩⟩, ⟨⟨c22565 h, c22566 h⟩, ⟨c22567, c22568⟩⟩⟩⟩⟩, ⟨⟨⟨c22570, c22572⟩, ⟨c22573, c22575 h⟩⟩, ⟨c22576 h, c22577 h⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106296
