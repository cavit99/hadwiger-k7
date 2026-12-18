import Section6Pilot.Attach39857
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch07
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39857
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39857 Attach39857 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 641 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩
  | 642 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 0
  | 643 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 3
  | 644 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩
  | 645 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 4
  | 646 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 5
  | 647 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩
  | 648 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,5⟩ 0
  | 649 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,5⟩ 3
  | 650 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩
  | 651 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 4
  | 652 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 5
  | 653 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩
  | 656 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩
  | 657 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 3
  | 658 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 5
  | 659 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩
  | 660 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 0
  | 661 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 4
  | 662 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩
  | 663 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 3
  | 664 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 5
  | 665 => ordFull t A {0,3,5} {1,2,6} 4 6
  | 666 => ordFull t B {0,3,5} {1,2,6} 4 6
  | 676 => ordFull t B {1,2,6} {0,3,5} 4 0
  | 677 => endFull t B A {1,2,6} {0,3,5} 4 3
  | 684 => ordFull t B {1,2,6} {0,3,5} 4 5
  | 685 => ordFull t A {0,4,5} {1,2,6} 3 6
  | 686 => ordFull t B {0,4,5} {1,2,6} 3 6
  | 687 => ordFull t A {1,2,6} {0,4,5} 3 0
  | 688 => endFull t A B {1,2,6} {0,4,5} 3 4
  | 695 => ordFull t A {1,2,6} {0,4,5} 3 5
  | 696 => ordFull t B {1,2,6} {0,4,5} 3 0
  | 697 => endFull t B A {1,2,6} {0,4,5} 3 4
  | 698 => endC1 t A {1,2,6} {0,4,5} 3 4
  | 699 => endC2 t B A {1,2,6} {0,4,5} 3 4 1
  | 700 => endC2 t B A {1,2,6} {0,4,5} 3 4 2
  | 701 => endC2 t B A {1,2,6} {0,4,5} 3 4 6
  | 702 => False
  | 703 => endC3b t B A {1,2,6} {0,4,5} 3 4
  | 704 => ordFull t B {1,2,6} {0,4,5} 3 5
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39857.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach39857.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach39857.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach39857.val Selector.valuation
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

private theorem aux641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 641 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩ := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 641 (by decide)]
  rfl

private theorem aux642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 642 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 0 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 642 (by decide)]
  rfl

private theorem aux643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 643 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 3 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 643 (by decide)]
  rfl

private theorem aux644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 644 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩ := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 644 (by decide)]
  rfl

private theorem aux645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 645 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 4 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 645 (by decide)]
  rfl

private theorem aux646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 646 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 5 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 646 (by decide)]
  rfl

private theorem aux647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 647 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩ := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 647 (by decide)]
  rfl

private theorem aux648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 648 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,5⟩ 0 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 648 (by decide)]
  rfl

private theorem aux649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 649 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,5⟩ 3 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 649 (by decide)]
  rfl

private theorem aux650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 650 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩ := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 650 (by decide)]
  rfl

private theorem aux651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 651 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 4 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 651 (by decide)]
  rfl

private theorem aux652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 652 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 5 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 652 (by decide)]
  rfl

private theorem aux653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 653 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩ := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 653 (by decide)]
  rfl

private theorem aux656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 656 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩ := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 656 (by decide)]
  rfl

private theorem aux657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 657 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 3 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 657 (by decide)]
  rfl

private theorem aux658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 658 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 5 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 658 (by decide)]
  rfl

private theorem aux659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 659 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩ := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 659 (by decide)]
  rfl

private theorem aux660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 660 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 0 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 660 (by decide)]
  rfl

private theorem aux661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 661 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 4 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 661 (by decide)]
  rfl

private theorem aux662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 662 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩ := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 662 (by decide)]
  rfl

private theorem aux663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 663 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 3 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 663 (by decide)]
  rfl

private theorem aux664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 664 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 5 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 664 (by decide)]
  rfl

private theorem aux665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 665 ↔ ordFull t A {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 665 (by decide)]
  rfl

private theorem aux666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 666 ↔ ordFull t B {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 666 (by decide)]
  rfl

private theorem aux676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 676 ↔ ordFull t B {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 676 (by decide)]
  rfl

private theorem aux677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 677 ↔ endFull t B A {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 677 (by decide)]
  rfl

private theorem aux684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 684 ↔ ordFull t B {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 684 (by decide)]
  rfl

private theorem aux685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 685 ↔ ordFull t A {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 685 (by decide)]
  rfl

private theorem aux686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 686 ↔ ordFull t B {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 686 (by decide)]
  rfl

private theorem aux687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 687 ↔ ordFull t A {1,2,6} {0,4,5} 3 0 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 687 (by decide)]
  rfl

private theorem aux688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 688 ↔ endFull t A B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 688 (by decide)]
  rfl

private theorem aux695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 695 ↔ ordFull t A {1,2,6} {0,4,5} 3 5 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 695 (by decide)]
  rfl

private theorem aux696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 696 ↔ ordFull t B {1,2,6} {0,4,5} 3 0 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 696 (by decide)]
  rfl

private theorem aux697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 697 ↔ endFull t B A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 697 (by decide)]
  rfl

private theorem aux698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 698 ↔ endC1 t A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 698 (by decide)]
  rfl

private theorem aux699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 699 ↔ endC2 t B A {1,2,6} {0,4,5} 3 4 1 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 700 ↔ endC2 t B A {1,2,6} {0,4,5} 3 4 2 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 700 (by decide)]
  rfl

private theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ endC2 t B A {1,2,6} {0,4,5} 3 4 6 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ False := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ endC3b t B A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

private theorem aux704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 704 ↔ ordFull t B {1,2,6} {0,4,5} 3 5 := by
  unfold v Attach39857.val Selector.valuation
  rw [Membership.selector 704 (by decide)]
  rfl

private theorem c21922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 15 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,6,1,2⟩) h (by decide) (by decide) ((litPat false 14 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c21924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 111 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,6,1,2⟩) h.flip (by decide) (by decide) ((litPat true 14 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c21926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 17 → ¬ v t A B 42 → ¬ v t A B 20 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide)
    ((litPat false 16 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 41 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 19 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 17 → ¬ v t A B 42 → ¬ v t A B 14 → ¬ v t A B 641 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 16 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 41 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 13 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux641.mpr h3)

private theorem c21929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 641 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux641.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 641 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 0, 3, 4, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux641.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 641 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux641.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 641 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat false 54 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux641.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c21937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 642 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.armFace ⟨3,0,4,5⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux642.mp p).1)

private theorem c21939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 643 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,0,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux643.mp p).1)

private theorem c21941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 641 → ¬ v t A B 642 → ¬ v t A B 643 → ¬ v t A B 110 → False := by
  intro p n0 n1 nb
  rcases (aux641.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 13 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux643.mpr hp)
  · exact n0 (aux642.mpr hq)

private theorem c21942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 17 → ¬ v t A B 20 → ¬ v t A B 24 → ¬ v t A B 644 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 16 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 19 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 23 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux644.mpr h3)

private theorem c21943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 644 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux644.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 644 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat false 87 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux644.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 644 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux644.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux645.mp p).1)

private theorem c21953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 645 → ¬ v t A B 120 → ¬ v t A B 123 → ¬ v t A B 126 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 70 17) (fun q => TradeIndex.armTest ⟨4,5,3,0⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [120, 123, 126] (by decide +kernel) (aux645.mp p).2

private theorem c21954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 646 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux646.mp p).1)

private theorem c21955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 646 → ¬ v t A B 110 → ¬ v t A B 120 → ¬ v t A B 130 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 70 33) (fun q => TradeIndex.armTest ⟨4,5,3,0⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [110, 120, 130] (by decide +kernel) (aux646.mp p).2

private theorem c21956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 644 → ¬ v t A B 645 → ¬ v t A B 646 → ¬ v t A B 120 → False := by
  intro p n0 n1 nb
  rcases (aux644.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 23 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux645.mpr hp)
  · exact n1 (aux646.mpr hq)

private theorem c21957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 113 → ¬ v t A B 138 → ¬ v t A B 116 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 16 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 41 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 19 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 113 → ¬ v t A B 138 → ¬ v t A B 110 → ¬ v t A B 647 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 16 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 41 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 13 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux647.mpr h3)

private theorem c21959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux647.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux647.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 0, 3, 4, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux647.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c21964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux647.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat true 54 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux647.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c21968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.armFace ⟨3,0,4,5⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux648.mp p).1)

private theorem c21970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,0,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux649.mp p).1)

private theorem c21972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 648 → ¬ v t A B 649 → ¬ v t A B 14 → False := by
  intro p n0 n1 nb
  rcases (aux647.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 13 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux649.mpr hp)
  · exact n0 (aux648.mpr hq)

private theorem c21973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 113 → ¬ v t A B 116 → ¬ v t A B 120 → ¬ v t A B 650 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 16 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 19 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 23 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux650.mpr h3)

private theorem c21974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux650.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 87 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux650.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux650.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c21979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux650.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 651 → ¬ v t A B 24 → ¬ v t A B 27 → ¬ v t A B 30 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 70 17) (fun q => TradeIndex.armTest ⟨4,5,3,0⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [24, 27, 30] (by decide +kernel) (aux651.mp p).2

private theorem c21986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 652 → ¬ v t A B 14 → ¬ v t A B 24 → ¬ v t A B 34 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 70 33) (fun q => TradeIndex.armTest ⟨4,5,3,0⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [14, 24, 34] (by decide +kernel) (aux652.mp p).2

private theorem c21987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 651 → ¬ v t A B 652 → ¬ v t A B 24 → False := by
  intro p n0 n1 nb
  rcases (aux650.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 23 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux651.mpr hp)
  · exact n1 (aux652.mpr hq)

private theorem c21996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 25 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat false 25 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,6,1,2⟩) h (by decide) (by decide) ((litPat false 24 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c21998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 121 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,6,1,2⟩) h.flip (by decide) (by decide) ((litPat true 24 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 27 → ¬ v t A B 38 → ¬ v t A B 30 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide)
    ((litPat false 26 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 37 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 29 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 27 → ¬ v t A B 38 → ¬ v t A B 24 → ¬ v t A B 653 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 26 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 37 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 23 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux653.mpr h3)

private theorem c22003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 653 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux653.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 653 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux653.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 27 → ¬ v t A B 30 → ¬ v t A B 14 → ¬ v t A B 656 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 26 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 29 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 13 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux656.mpr h3)

private theorem c22017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 656 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux656.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 656 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat false 82 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux656.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 656 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux656.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 657 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux657.mp p).1)

private theorem c22028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 658 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux658.mp p).1)

private theorem c22030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 656 → ¬ v t A B 657 → ¬ v t A B 658 → ¬ v t A B 110 → False := by
  intro p n0 n1 nb
  rcases (aux656.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 13 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux657.mpr hp)
  · exact n1 (aux658.mpr hq)

private theorem c22031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 123 → ¬ v t A B 134 → ¬ v t A B 126 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 26 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 37 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 29 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 123 → ¬ v t A B 134 → ¬ v t A B 120 → ¬ v t A B 659 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 26 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 37 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 23 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux659.mpr h3)

private theorem c22033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux659.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux659.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat true 71 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux659.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c22038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 165 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux659.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat true 67 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux659.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c22043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 660 → ¬ v t A B 14 → ¬ v t A B 24 → ¬ v t A B 34 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 70 33) (fun q => TradeIndex.armTest ⟨4,0,3,5⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [14, 24, 34] (by decide +kernel) (aux660.mp p).2

private theorem c22045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 661 → ¬ v t A B 17 → ¬ v t A B 24 → ¬ v t A B 42 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 70 48) (fun q => TradeIndex.armTest ⟨4,0,3,5⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [17, 24, 42] (by decide +kernel) (aux661.mp p).2

private theorem c22046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 660 → ¬ v t A B 661 → ¬ v t A B 24 → False := by
  intro p n0 n1 nb
  rcases (aux659.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 23 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux661.mpr hp)
  · exact n0 (aux660.mpr hq)

private theorem c22047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 123 → ¬ v t A B 126 → ¬ v t A B 110 → ¬ v t A B 662 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 26 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 29 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 13 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux662.mpr h3)

private theorem c22049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 662 → ¬ v t A B 179 → False := by
  intro p deny
  exact deny ((litPat true 82 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux662.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 662 → ¬ v t A B 165 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux662.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 663 → ¬ v t A B 14 → ¬ v t A B 17 → ¬ v t A B 20 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 70 9) (fun q => TradeIndex.armTest ⟨3,5,4,0⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [14, 17, 20] (by decide +kernel) (aux663.mp p).2

private theorem c22060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 664 → ¬ v t A B 14 → ¬ v t A B 24 → ¬ v t A B 34 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 70 33) (fun q => TradeIndex.armTest ⟨3,5,4,0⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [14, 24, 34] (by decide +kernel) (aux664.mp p).2

private theorem c22061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 662 → ¬ v t A B 663 → ¬ v t A B 664 → ¬ v t A B 14 → False := by
  intro p n0 n1 nb
  rcases (aux662.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 13 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux663.mpr hp)
  · exact n1 (aux664.mpr hq)

private theorem c22073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 120 → ¬ v t A B 138 → ¬ v t A B 126 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 23 41 29 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c22074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := (aux665.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 15 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := ((aux665.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 37 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux665.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 37 → False := by
  intro p deny
  have mem := ((aux665.mp p).2.1 3 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 36 (by decide) [0, 1, 1, 2, 3, 0, 4] rfl {0,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 20 → False := by
  intro p deny
  have mem := ((aux665.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 19 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 14 → ¬ v t A B 665 → ¬ v t A B 52 → False := by
  intro p na665 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 13 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth false 51 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na665 (aux665.mpr hand)

private theorem c22083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 14 → ¬ v t A B 665 → ¬ v t A B 51 → False := by
  intro p na665 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 13 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth false 50 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na665 (aux665.mpr hand)

private theorem c22084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 14 → ¬ v t A B 665 → ¬ v t A B 16 → False := by
  intro p na665 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 13 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth false 15 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na665 (aux665.mpr hand)

private theorem c22085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := (aux666.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := ((aux666.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 37 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux666.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 666 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux666.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 19 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 110 → ¬ v t A B 666 → ¬ v t A B 148 → False := by
  intro p na666 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 13 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth true 51 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na666 (aux666.mpr hand)

private theorem c22094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 110 → ¬ v t A B 666 → ¬ v t A B 147 → False := by
  intro p na666 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 13 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth true 50 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na666 (aux666.mpr hand)

private theorem c22095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 110 → ¬ v t A B 666 → ¬ v t A B 112 → False := by
  intro p na666 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 13 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth true 15 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na666 (aux666.mpr hand)

private theorem c22144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 676 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux676.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := (aux677.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 148 → False := by
  intro p deny
  have mem := ((aux684.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 51 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 110 → ¬ v t A B 676 → ¬ v t A B 677 → ¬ v t A B 684 → ¬ v t A B 130 → False := by
  intro p na676 na677 na684 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 13 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39857 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39857 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na677 (aux677.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39857 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na676 (aux676.mpr hand)
    · exact na684 (aux684.mpr hand)

private theorem c22190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 685 → ¬ v t A B 26 → False := by
  intro p deny
  have mem := (aux685.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 25 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 685 → ¬ v t A B 42 → False := by
  intro p deny
  have mem := ((aux685.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 41 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 685 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := ((aux685.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 685 → ¬ v t A B 37 → False := by
  intro p deny
  have mem := ((aux685.mp p).2.1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 36 (by decide) [0, 1, 1, 2, 3, 0, 4] rfl {0,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 685 → ¬ v t A B 30 → False := by
  intro p deny
  have mem := ((aux685.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 29 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 24 → ¬ v t A B 685 → ¬ v t A B 65 → False := by
  intro p na685 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 23 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth false 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na685 (aux685.mpr hand)

private theorem c22199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 24 → ¬ v t A B 685 → ¬ v t A B 64 → False := by
  intro p na685 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 23 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth false 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na685 (aux685.mpr hand)

private theorem c22200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 24 → ¬ v t A B 685 → ¬ v t A B 26 → False := by
  intro p na685 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 23 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth false 25 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na685 (aux685.mpr hand)

private theorem c22201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := (aux686.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 25 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := ((aux686.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 41 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux686.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux686.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 29 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 120 → ¬ v t A B 686 → ¬ v t A B 161 → False := by
  intro p na686 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 23 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth true 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na686 (aux686.mpr hand)

private theorem c22210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 120 → ¬ v t A B 686 → ¬ v t A B 160 → False := by
  intro p na686 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 23 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth true 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na686 (aux686.mpr hand)

private theorem c22211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 120 → ¬ v t A B 686 → ¬ v t A B 122 → False := by
  intro p na686 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 23 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth true 25 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39857 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39857 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na686 (aux686.mpr hand)

private theorem c22213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux687.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 688 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux688.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 695 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux695.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 24 → ¬ v t A B 687 → ¬ v t A B 688 → ¬ v t A B 695 → ¬ v t A B 34 → False := by
  intro p na687 na688 na695 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 23 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39857 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39857 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na688 (aux688.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39857 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na687 (aux687.mpr hand)
    · exact na695 (aux695.mpr hand)

private theorem c22259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := (aux696.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 41 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {1,2,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux696.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux696.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 697 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := (aux697.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 698 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := aux698.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = {0,3,5} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 699 → ¬ v t A B 14 → ¬ v t A B 52 → False := by
  intro p
  have hw := (aux699.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 1 = Joint.decode 68 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 68 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [14, 52] (by decide +kernel) hw

private theorem c22273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 700 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := (aux700.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := (aux701.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 701 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := (aux701.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 25 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 701 → ¬ v t A B 14 → ¬ v t A B 15 → ¬ v t A B 16 → False := by
  intro p
  have hw := (aux701.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 6 = Joint.decode 6 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 6 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [14, 15, 16] (by decide +kernel) hw

private theorem c22278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 174 → False := by
  intro p; exact (aux702.mp p).elim

private theorem c22279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 161 → False := by
  intro p; exact (aux702.mp p).elim

private theorem c22281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 160 → False := by
  intro p; exact (aux702.mp p).elim

private theorem c22282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 133 → False := by
  intro p; exact (aux702.mp p).elim

private theorem c22283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 122 → False := by
  intro p; exact (aux702.mp p).elim

private theorem c22285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := ((aux703.mp p).1 1 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux703.mp p).1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := ((aux703.mp p).1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 76 (by decide) [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux703.mp p).1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux703.mp p).1 6 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 36 (by decide) [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := ((aux703.mp p).1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 25 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 177 → False := by
  intro p deny
  have mem := (aux703.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litSingle true 80 (by decide) [0, 1, 2, 3, 4, 0, 5] rfl {0,5} (by unfold matchesSingle; decide +kernel)).mpr mem)

private theorem c22292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 163 → False := by
  intro p deny
  exact deny ((litSingle true 66 (by decide) [0, 1, 2, 3, 0, 0, 4] rfl {0,4,5} (by unfold matchesSingle; decide +kernel)).mpr (aux703.mp p).2.2.1)

private theorem c22294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 697 → ¬ v t A B 698 → ¬ v t A B 699 → ¬ v t A B 700 → ¬ v t A B 701 → ¬ v t A B 702 → ¬ v t A B 703 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux697.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux698.mpr h1)
  · have hcases : ∀ d ∈ ({1,2,6} : Finset V), d = 1 ∨ d = 2 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux699.mpr h2)
    · exact n2b (aux700.mpr h2)
    · exact n2c (aux701.mpr h2)
  · exact n3b (aux703.mpr h3)

private theorem c22295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := (aux704.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 29 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 161 → False := by
  intro p deny
  have mem := ((aux704.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 160 → False := by
  intro p deny
  have mem := ((aux704.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 63 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := ((aux704.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 25 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 120 → ¬ v t A B 696 → ¬ v t A B 697 → ¬ v t A B 704 → ¬ v t A B 138 → False := by
  intro p na696 na697 na704 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 23 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth true 41 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {1,2,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39857 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39857 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na697 (aux697.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39857 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na696 (aux696.mpr hand)
    · exact na704 (aux704.mpr hand)

private theorem c22304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39857) : v t A B 120 → ¬ v t A B 696 → ¬ v t A B 697 → ¬ v t A B 704 → ¬ v t A B 130 → False := by
  intro p na696 na697 na704 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 23 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39857 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39857 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na697 (aux697.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39857 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na696 (aux696.mpr hand)
    · exact na704 (aux704.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39857 i j = true) : False := by
  have agree : Realizes G t 39857 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39857 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39857.unsat (v t A B) (show R39857.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 6 (by decide)⟩, ⟨no 11 (by decide), no 13 (by decide)⟩⟩, ⟨⟨no 15 (by decide), no 16 (by decide)⟩, ⟨no 19 (by decide), no 23 (by decide)⟩⟩⟩, ⟨⟨⟨no 25 (by decide), no 26 (by decide)⟩, ⟨no 29 (by decide), no 33 (by decide)⟩⟩, ⟨⟨no 36 (by decide), no 37 (by decide)⟩, ⟨no 41 (by decide), no 50 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 51 (by decide), no 54 (by decide)⟩, ⟨no 55 (by decide), no 58 (by decide)⟩⟩, ⟨⟨no 59 (by decide), no 63 (by decide)⟩, ⟨no 64 (by decide), no 66 (by decide)⟩⟩⟩, ⟨⟨⟨no 67 (by decide), no 68 (by decide)⟩, ⟨no 71 (by decide), no 72 (by decide)⟩⟩, ⟨⟨no 76 (by decide), no 77 (by decide)⟩, ⟨no 80 (by decide), no 82 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 87 (by decide), row454 h.agree (rest t A B)⟩, ⟨row455 h.agree (rest t A B), row458 h.agree (rest t A B)⟩⟩, ⟨⟨row459 h.agree (rest t A B), row478 h.agree (rest t A B)⟩, ⟨row479 h.agree (rest t A B), row540 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row541 h.agree (rest t A B), row544 h.agree (rest t A B)⟩, ⟨row545 h.agree (rest t A B), row546 h.agree (rest t A B)⟩⟩, ⟨⟨row556 h.agree (rest t A B), row557 h.agree (rest t A B)⟩, ⟨row558 h.agree (rest t A B), row575 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row603 h.agree (rest t A B), row642 h.agree (rest t A B)⟩, ⟨row643 h.agree (rest t A B), row652 h.agree (rest t A B)⟩⟩, ⟨⟨row653 h.agree (rest t A B), row666 h.agree (rest t A B)⟩, ⟨row667 h.agree (rest t A B), row672 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row673 h.agree (rest t A B), row728 h.agree (rest t A B)⟩, ⟨row729 h.agree (rest t A B), row730 h.agree (rest t A B)⟩⟩, ⟨⟨row731 h.agree (rest t A B), row733 h.agree (rest t A B)⟩, ⟨row737 h.agree (rest t A B), row739 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row740 h.agree (rest t A B), row741 h.agree (rest t A B)⟩, ⟨row749 h.agree (rest t A B), row751 h.agree (rest t A B)⟩⟩, ⟨⟨row752 h.agree (rest t A B), row755 h.agree (rest t A B)⟩, ⟨row759 h.agree (rest t A B), row872 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row873 h.agree (rest t A B), row874 h.agree (rest t A B)⟩, ⟨row875 h.agree (rest t A B), row876 h.agree (rest t A B)⟩⟩, ⟨⟨row907 h.agree (rest t A B), row908 h.agree (rest t A B)⟩, ⟨row909 h.agree (rest t A B), row998 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row999 h.agree (rest t A B), row1000 h.agree (rest t A B)⟩, ⟨row1001 h.agree (rest t A B), row1002 h.agree (rest t A B)⟩⟩, ⟨⟨row1003 h.agree (rest t A B), row1008 h.agree (rest t A B)⟩, ⟨row1009 h.agree (rest t A B), row1061 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1102 h.agree (rest t A B), row1103 h.agree (rest t A B)⟩, ⟨row1120 h.agree (rest t A B), row1121 h.agree (rest t A B)⟩⟩, ⟨⟨row1126 h.agree (rest t A B), row1127 h.agree (rest t A B)⟩, ⟨row1178 h.agree (rest t A B), row1179 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1180 h.agree (rest t A B), row1181 h.agree (rest t A B)⟩, ⟨row1182 h.agree (rest t A B), row1183 h.agree (rest t A B)⟩⟩, ⟨⟨row1185 h.agree (rest t A B), row1186 h.agree (rest t A B)⟩, ⟨row1187 h.agree (rest t A B), row1188 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1189 h.agree (rest t A B), row1191 h.agree (rest t A B)⟩, ⟨row1274 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1275 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1276 h.agree (rest t A B), row1277 h.agree (rest t A B)⟩, ⟨row1281 h.agree (rest t A B), row1300 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1301 h.agree (rest t A B), row1362 h.agree (rest t A B)⟩, ⟨row1363 h.agree (rest t A B), row1367 h.agree (rest t A B)⟩⟩, ⟨⟨row1368 h.agree (rest t A B), row1369 h.agree (rest t A B)⟩, ⟨row1370 h.agree (rest t A B), row1371 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1381 h.agree (rest t A B), row1425 h.agree (rest t A B)⟩, ⟨row1464 h.agree (rest t A B), row1465 h.agree (rest t A B)⟩⟩, ⟨⟨row1466 h.agree (rest t A B), row1467 h.agree (rest t A B)⟩, ⟨row1487 h.agree (rest t A B), row1492 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1493 h.agree (rest t A B), row1551 h.agree (rest t A B)⟩, ⟨row1557 h.agree (rest t A B), row1558 h.agree (rest t A B)⟩⟩, ⟨⟨row1559 h.agree (rest t A B), row1560 h.agree (rest t A B)⟩, ⟨row1562 h.agree (rest t A B), row1563 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1571 h.agree (rest t A B), row1573 h.agree (rest t A B)⟩, ⟨row1577 h.agree (rest t A B), row1694 h.agree (rest t A B)⟩⟩, ⟨⟨row1695 h.agree (rest t A B), row1696 h.agree (rest t A B)⟩, ⟨row1697 h.agree (rest t A B), row1728 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1729 h.agree (rest t A B), row1820 h.agree (rest t A B)⟩, ⟨row1821 h.agree (rest t A B), row1822 h.agree (rest t A B)⟩⟩, ⟨⟨row1823 h.agree (rest t A B), row1825 h.agree (rest t A B)⟩, ⟨row1830 h.agree (rest t A B), row1831 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1881 h.agree (rest t A B), row1924 h.agree (rest t A B)⟩, ⟨row1925 h.agree (rest t A B), row1943 h.agree (rest t A B)⟩⟩, ⟨⟨row1948 h.agree (rest t A B), row1949 h.agree (rest t A B)⟩, ⟨row2000 h.agree (rest t A B), row2001 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2003 h.agree (rest t A B), row2004 h.agree (rest t A B)⟩, ⟨row2005 h.agree (rest t A B), row2009 h.agree (rest t A B)⟩⟩, ⟨⟨row2013 h.agree (rest t A B), row2096 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2097 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2897 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2900 h.agree (rest t A B), row2901 h.agree (rest t A B)⟩, ⟨row2976 h.agree (rest t A B), row2977 h.agree (rest t A B)⟩⟩, ⟨⟨row2978 h.agree (rest t A B), row2981 h.agree (rest t A B)⟩, ⟨row2982 h.agree (rest t A B), row2986 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2989 h.agree (rest t A B), row3000 h.agree (rest t A B)⟩, ⟨row3110 h.agree (rest t A B), row3111 h.agree (rest t A B)⟩⟩, ⟨⟨row3186 h.agree (rest t A B), row3191 h.agree (rest t A B)⟩, ⟨row3194 h.agree (rest t A B), row3197 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3199 h.agree (rest t A B), row3302 h.agree (rest t A B)⟩, ⟨row3303 h.agree (rest t A B), row3332 h.agree (rest t A B)⟩⟩, ⟨⟨row3333 h.agree (rest t A B), row3392 h.agree (rest t A B)⟩, ⟨row3393 h.agree (rest t A B), row3395 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3402 h.agree (rest t A B), row3484 h.agree (rest t A B)⟩, ⟨row3511 h.agree (rest t A B), row3512 h.agree (rest t A B)⟩⟩, ⟨⟨row3513 h.agree (rest t A B), row3556 h.agree (rest t A B)⟩, ⟨row3557 h.agree (rest t A B), row3600 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3601 h.agree (rest t A B), row3602 h.agree (rest t A B)⟩, ⟨row3605 h.agree (rest t A B), row3624 h.agree (rest t A B)⟩⟩, ⟨⟨row3625 h.agree (rest t A B), row3628 h.agree (rest t A B)⟩, ⟨row3696 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3697 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row3698 h.agree (rest t A B), row3702 h.agree (rest t A B)⟩, ⟨row3703 h.agree (rest t A B), row3778 h.agree (rest t A B)⟩⟩, ⟨⟨row3780 h.agree (rest t A B), row3781 h.agree (rest t A B)⟩, ⟨row3788 h.agree (rest t A B), row3789 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3802 h.agree (rest t A B), row3904 h.agree (rest t A B)⟩, ⟨row3905 h.agree (rest t A B), row3982 h.agree (rest t A B)⟩⟩, ⟨⟨row3983 h.agree (rest t A B), row3984 h.agree (rest t A B)⟩, ⟨row3985 h.agree (rest t A B), row3990 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4066 h.agree (rest t A B), row4067 h.agree (rest t A B)⟩, ⟨row4071 h.agree (rest t A B), row4169 h.agree (rest t A B)⟩⟩, ⟨⟨row4170 h.agree (rest t A B), row4171 h.agree (rest t A B)⟩, ⟨row4258 h.agree (rest t A B), row4259 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4260 h.agree (rest t A B), row4261 h.agree (rest t A B)⟩, ⟨row4382 h.agree (rest t A B), row4383 h.agree (rest t A B)⟩⟩, ⟨⟨row4452 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4453 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4464 h.agree (rest t A B), row4465 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4533 h.agree (rest t A B), row4543 h.agree (rest t A B)⟩, ⟨row4546 h.agree (rest t A B), row4547 h.agree (rest t A B)⟩⟩, ⟨⟨row4653 h.agree (rest t A B), row4654 h.agree (rest t A B)⟩, ⟨row4655 h.agree (rest t A B), row4751 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4760 h.agree (rest t A B), row4761 h.agree (rest t A B)⟩, ⟨row4848 h.agree (rest t A B), row4851 h.agree (rest t A B)⟩⟩, ⟨⟨row4863 h.agree (rest t A B), row4964 h.agree (rest t A B)⟩, ⟨row4965 h.agree (rest t A B), row5005 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5062 h.agree (rest t A B), row5063 h.agree (rest t A B)⟩, ⟨row5065 h.agree (rest t A B), row5073 h.agree (rest t A B)⟩⟩, ⟨⟨row5226 h.agree (rest t A B), row5227 h.agree (rest t A B)⟩, ⟨row5233 h.agree (rest t A B), row5312 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row5313 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5314 h.agree (rest t A B)⟩, ⟨row5315 h.agree (rest t A B), row5394 h.agree (rest t A B)⟩⟩, ⟨⟨row5397 h.agree (rest t A B), row5415 h.agree (rest t A B)⟩, ⟨row5421 h.agree (rest t A B), row5528 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5529 h.agree (rest t A B), row5604 h.agree (rest t A B)⟩, ⟨row5613 h.agree (rest t A B), row5617 h.agree (rest t A B)⟩⟩, ⟨⟨row5706 h.agree (rest t A B), row5720 h.agree (rest t A B)⟩, ⟨row5721 h.agree (rest t A B), row5810 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5811 h.agree (rest t A B), row5813 h.agree (rest t A B)⟩, ⟨row5902 h.agree (rest t A B), row5905 h.agree (rest t A B)⟩⟩, ⟨⟨row5928 h.agree (rest t A B), row5929 h.agree (rest t A B)⟩, ⟨row5930 h.agree (rest t A B), row6042 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6043 h.agree (rest t A B), row6114 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6115 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6116 h.agree (rest t A B)⟩⟩, ⟨⟨row6117 h.agree (rest t A B), row6118 h.agree (rest t A B)⟩, ⟨row6119 h.agree (rest t A B), row6196 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6197 h.agree (rest t A B), row6198 h.agree (rest t A B)⟩, ⟨row6199 h.agree (rest t A B), row6203 h.agree (rest t A B)⟩⟩, ⟨⟨row6216 h.agree (rest t A B), row6219 h.agree (rest t A B)⟩, ⟨row6322 h.agree (rest t A B), row6323 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6400 h.agree (rest t A B), row6401 h.agree (rest t A B)⟩, ⟨row6403 h.agree (rest t A B), row6408 h.agree (rest t A B)⟩⟩, ⟨⟨row6484 h.agree (rest t A B), row6485 h.agree (rest t A B)⟩, ⟨row6586 h.agree (rest t A B), row6587 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6588 h.agree (rest t A B), row6676 h.agree (rest t A B)⟩, ⟨row6677 h.agree (rest t A B), row6678 h.agree (rest t A B)⟩⟩, ⟨⟨row6679 h.agree (rest t A B), row6710 h.agree (rest t A B)⟩, ⟨row6800 h.agree (rest t A B), row6801 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6870 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6871 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6882 h.agree (rest t A B), row6883 h.agree (rest t A B)⟩⟩, ⟨⟨row6961 h.agree (rest t A B), row6967 h.agree (rest t A B)⟩, ⟨row6990 h.agree (rest t A B), row7070 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7071 h.agree (rest t A B), row7175 h.agree (rest t A B)⟩, ⟨row7194 h.agree (rest t A B), row7195 h.agree (rest t A B)⟩⟩, ⟨⟨row7266 h.agree (rest t A B), row7267 h.agree (rest t A B)⟩, ⟨row7279 h.agree (rest t A B), row7379 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7402 h.agree (rest t A B), row7403 h.agree (rest t A B)⟩, ⟨row7478 h.agree (rest t A B), row7479 h.agree (rest t A B)⟩⟩, ⟨⟨row7503 h.agree (rest t A B), row7641 h.agree (rest t A B)⟩, ⟨row7647 h.agree (rest t A B), row7664 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7730 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7731 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7732 h.agree (rest t A B), row7734 h.agree (rest t A B)⟩⟩, ⟨⟨row7741 h.agree (rest t A B), row7742 h.agree (rest t A B)⟩, ⟨row7755 h.agree (rest t A B), row7757 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7838 h.agree (rest t A B), row7840 h.agree (rest t A B)⟩, ⟨row7843 h.agree (rest t A B), row7845 h.agree (rest t A B)⟩⟩, ⟨⟨row7849 h.agree (rest t A B), row7934 h.agree (rest t A B)⟩, ⟨row7935 h.agree (rest t A B), row7937 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7939 h.agree (rest t A B), row8036 h.agree (rest t A B)⟩, ⟨row8037 h.agree (rest t A B), row8038 h.agree (rest t A B)⟩⟩, ⟨⟨row8039 h.agree (rest t A B), row8108 h.agree (rest t A B)⟩, ⟨row8109 h.agree (rest t A B), row8110 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8112 h.agree (rest t A B), row8113 h.agree (rest t A B)⟩, ⟨row8196 h.agree (rest t A B), row8197 h.agree (rest t A B)⟩⟩, ⟨⟨row8217 h.agree (rest t A B), row8298 h.agree (rest t A B)⟩, ⟨row8299 h.agree (rest t A B), row8303 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8318 h.agree (rest t A B), row8319 h.agree (rest t A B)⟩, ⟨row8400 h.agree (rest t A B), row8401 h.agree (rest t A B)⟩⟩, ⟨⟨row8402 h.agree (rest t A B), row8403 h.agree (rest t A B)⟩, ⟨row8405 h.agree (rest t A B), row8427 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row8428 h.agree (rest t A B), row8486 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8487 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9256 h.agree (rest t A B)⟩⟩, ⟨⟨row9257 h.agree (rest t A B), row9328 h.agree (rest t A B)⟩, ⟨row9330 h.agree (rest t A B), row9331 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9360 h.agree (rest t A B), row9424 h.agree (rest t A B)⟩, ⟨row9426 h.agree (rest t A B), row9427 h.agree (rest t A B)⟩⟩, ⟨⟨row9502 h.agree (rest t A B), row9503 h.agree (rest t A B)⟩, ⟨row9524 h.agree (rest t A B), row9594 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9595 h.agree (rest t A B), row9599 h.agree (rest t A B)⟩, ⟨row9602 h.agree (rest t A B), row9690 h.agree (rest t A B)⟩⟩, ⟨⟨row9691 h.agree (rest t A B), row9700 h.agree (rest t A B)⟩, ⟨row9722 h.agree (rest t A B), row9723 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9816 h.agree (rest t A B), row9817 h.agree (rest t A B)⟩, ⟨row9818 h.agree (rest t A B), row9819 h.agree (rest t A B)⟩⟩, ⟨⟨row9830 h.agree (rest t A B), row9924 h.agree (rest t A B)⟩, ⟨row9930 h.agree (rest t A B), row9932 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9946 h.agree (rest t A B), row9947 h.agree (rest t A B)⟩, ⟨row10022 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10023 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row10025 h.agree (rest t A B), row10099 h.agree (rest t A B)⟩, ⟨row10189 h.agree (rest t A B), row10265 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10353 h.agree (rest t A B), row10447 h.agree (rest t A B)⟩, ⟨row10449 h.agree (rest t A B), row10559 h.agree (rest t A B)⟩⟩, ⟨⟨row10677 h.agree (rest t A B), row10745 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10747 h.agree (rest t A B), row10748 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10751 h.agree (rest t A B), row10759 h.agree (rest t A B)⟩, ⟨row10835 h.agree (rest t A B), row10837 h.agree (rest t A B)⟩⟩, ⟨⟨row10844 h.agree (rest t A B), row10845 h.agree (rest t A B)⟩, ⟨row10923 h.agree (rest t A B), row10925 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10930 h.agree (rest t A B), row10934 h.agree (rest t A B)⟩, ⟨row10935 h.agree (rest t A B), row10939 h.agree (rest t A B)⟩⟩, ⟨⟨row10951 h.agree (rest t A B), row11063 h.agree (rest t A B)⟩, ⟨row11067 h.agree (rest t A B), row11069 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row11078 h.agree (rest t A B), row11079 h.agree (rest t A B)⟩, ⟨row11081 h.agree (rest t A B), row11153 h.agree (rest t A B)⟩⟩, ⟨⟨row11157 h.agree (rest t A B), row11176 h.agree (rest t A B)⟩, ⟨row11177 h.agree (rest t A B), row11258 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11259 h.agree (rest t A B), row11339 h.agree (rest t A B)⟩, ⟨row11341 h.agree (rest t A B), row11374 h.agree (rest t A B)⟩⟩, ⟨⟨row11375 h.agree (rest t A B), row11470 h.agree (rest t A B)⟩, ⟨row11471 h.agree (rest t A B), row11540 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row11541 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11542 h.agree (rest t A B)⟩, ⟨row11543 h.agree (rest t A B), row11614 h.agree (rest t A B)⟩⟩, ⟨⟨row11615 h.agree (rest t A B), row11617 h.agree (rest t A B)⟩, ⟨row11710 h.agree (rest t A B), row11711 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11712 h.agree (rest t A B), row11788 h.agree (rest t A B)⟩, ⟨row11789 h.agree (rest t A B), row11809 h.agree (rest t A B)⟩⟩, ⟨⟨row11880 h.agree (rest t A B), row11889 h.agree (rest t A B)⟩, ⟨row11890 h.agree (rest t A B), row11974 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11976 h.agree (rest t A B), row11978 h.agree (rest t A B)⟩, ⟨row11985 h.agree (rest t A B), row11986 h.agree (rest t A B)⟩⟩, ⟨⟨row12003 h.agree (rest t A B), row12006 h.agree (rest t A B)⟩, ⟨row12102 h.agree (rest t A B), row12104 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12116 h.agree (rest t A B), row12117 h.agree (rest t A B)⟩, ⟨row12210 h.agree (rest t A B), row12216 h.agree (rest t A B)⟩⟩, ⟨⟨row12217 h.agree (rest t A B), row12221 h.agree (rest t A B)⟩, ⟨row12232 h.agree (rest t A B), row12308 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row12309 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13032 h.agree (rest t A B)⟩, ⟨row13033 h.agree (rest t A B), row13034 h.agree (rest t A B)⟩⟩, ⟨⟨row13035 h.agree (rest t A B), row13036 h.agree (rest t A B)⟩, ⟨row13063 h.agree (rest t A B), row13120 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13122 h.agree (rest t A B), row13124 h.agree (rest t A B)⟩, ⟨row13130 h.agree (rest t A B), row13131 h.agree (rest t A B)⟩⟩, ⟨⟨row13177 h.agree (rest t A B), row13208 h.agree (rest t A B)⟩, ⟨row13209 h.agree (rest t A B), row13210 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row13214 h.agree (rest t A B), row13215 h.agree (rest t A B)⟩, ⟨row13216 h.agree (rest t A B), row13221 h.agree (rest t A B)⟩⟩, ⟨⟨row13225 h.agree (rest t A B), row13234 h.agree (rest t A B)⟩, ⟨row13352 h.agree (rest t A B), row13354 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13355 h.agree (rest t A B), row13356 h.agree (rest t A B)⟩, ⟨row13366 h.agree (rest t A B), row13377 h.agree (rest t A B)⟩⟩, ⟨⟨row13462 h.agree (rest t A B), row13463 h.agree (rest t A B)⟩, ⟨row13481 h.agree (rest t A B), row13534 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13535 h.agree (rest t A B), row13536 h.agree (rest t A B)⟩, ⟨row13537 h.agree (rest t A B), row13551 h.agree (rest t A B)⟩⟩, ⟨⟨row13626 h.agree (rest t A B), row13658 h.agree (rest t A B)⟩, ⟨row13659 h.agree (rest t A B), row13661 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13756 h.agree (rest t A B), row13757 h.agree (rest t A B)⟩, ⟨row13793 h.agree (rest t A B), row13826 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13827 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13833 h.agree (rest t A B)⟩, ⟨row13834 h.agree (rest t A B), row13835 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13908 h.agree (rest t A B), row13909 h.agree (rest t A B)⟩, ⟨row13911 h.agree (rest t A B), row13999 h.agree (rest t A B)⟩⟩, ⟨⟨row14000 h.agree (rest t A B), row14001 h.agree (rest t A B)⟩, ⟨row14087 h.agree (rest t A B), row14088 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14089 h.agree (rest t A B), row14172 h.agree (rest t A B)⟩, ⟨row14173 h.agree (rest t A B), row14175 h.agree (rest t A B)⟩⟩, ⟨⟨row14176 h.agree (rest t A B), row14191 h.agree (rest t A B)⟩, ⟨row14283 h.agree (rest t A B), row14285 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14287 h.agree (rest t A B), row14289 h.agree (rest t A B)⟩, ⟨row14298 h.agree (rest t A B), row14302 h.agree (rest t A B)⟩⟩, ⟨⟨row14390 h.agree (rest t A B), row14391 h.agree (rest t A B)⟩, ⟨row14401 h.agree (rest t A B), row14407 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14495 h.agree (rest t A B), row14496 h.agree (rest t A B)⟩, ⟨row14497 h.agree (rest t A B), row14520 h.agree (rest t A B)⟩⟩, ⟨⟨row14521 h.agree (rest t A B), row14590 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14591 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17393 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row17397 h.agree (rest t A B), row17416 h.agree (rest t A B)⟩, ⟨row17417 h.agree (rest t A B), row17485 h.agree (rest t A B)⟩⟩, ⟨⟨row17486 h.agree (rest t A B), row17487 h.agree (rest t A B)⟩, ⟨row17544 h.agree (rest t A B), row17551 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17641 h.agree (rest t A B), row17642 h.agree (rest t A B)⟩, ⟨row17663 h.agree (rest t A B), row17771 h.agree (rest t A B)⟩⟩, ⟨⟨row17774 h.agree (rest t A B), row17775 h.agree (rest t A B)⟩, ⟨row17868 h.agree (rest t A B), row17869 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17972 h.agree (rest t A B), row17991 h.agree (rest t A B)⟩, ⟨row18096 h.agree (rest t A B), row18099 h.agree (rest t A B)⟩⟩, ⟨⟨row18188 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18189 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19625 h.agree (rest t A B), row19626 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19646 h.agree (rest t A B), row19714 h.agree (rest t A B)⟩, ⟨row19715 h.agree (rest t A B), row19716 h.agree (rest t A B)⟩⟩, ⟨⟨row19774 h.agree (rest t A B), row19778 h.agree (rest t A B)⟩, ⟨row19779 h.agree (rest t A B), row19782 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19870 h.agree (rest t A B), row19872 h.agree (rest t A B)⟩, ⟨row19878 h.agree (rest t A B), row19879 h.agree (rest t A B)⟩⟩, ⟨⟨row19890 h.agree (rest t A B), row20000 h.agree (rest t A B)⟩, ⟨row20001 h.agree (rest t A B), row20002 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20098 h.agree (rest t A B), row20099 h.agree (rest t A B)⟩, ⟨row20220 h.agree (rest t A B), row20221 h.agree (rest t A B)⟩⟩, ⟨⟨row20301 h.agree (rest t A B), row20326 h.agree (rest t A B)⟩, ⟨row20418 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20419 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row21154 h.agree (rest t A B), row21180 h.agree (rest t A B)⟩, ⟨row21182 h.agree (rest t A B), row21183 h.agree (rest t A B)⟩⟩, ⟨⟨row21248 h.agree (rest t A B), row21249 h.agree (rest t A B)⟩, ⟨row21268 h.agree (rest t A B), row21270 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21271 h.agree (rest t A B), row21356 h.agree (rest t A B)⟩, ⟨row21357 h.agree (rest t A B), row21359 h.agree (rest t A B)⟩⟩, ⟨⟨row21442 h.agree (rest t A B), row21444 h.agree (rest t A B)⟩, ⟨row21449 h.agree (rest t A B), row21452 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row21540 h.agree (rest t A B), row21542 h.agree (rest t A B)⟩, ⟨row21545 h.agree (rest t A B), row21550 h.agree (rest t A B)⟩⟩, ⟨⟨row21561 h.agree (rest t A B), row21563 h.agree (rest t A B)⟩, ⟨row21640 h.agree (rest t A B), row21641 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21649 h.agree (rest t A B), row21650 h.agree (rest t A B)⟩, ⟨row21651 h.agree (rest t A B), row21740 h.agree (rest t A B)⟩⟩, ⟨⟨row21742 h.agree (rest t A B), row21743 h.agree (rest t A B)⟩, ⟨row21744 h.agree (rest t A B), row21745 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21838 h.agree (rest t A B), row21839 h.agree (rest t A B)⟩, ⟨row21840 h.agree (rest t A B), row21841 h.agree (rest t A B)⟩⟩, ⟨⟨row21920 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21921 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c21922 h, c21924 h⟩⟩⟩, ⟨⟨⟨c21926 h, c21927 h⟩, ⟨c21929, c21930⟩⟩, ⟨⟨c21933, c21934⟩, ⟨c21937, c21939⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c21941, c21942 h⟩, ⟨c21943, c21944⟩⟩, ⟨⟨c21948, c21952⟩, ⟨c21953 h, c21954⟩⟩⟩, ⟨⟨⟨c21955 h, c21956⟩, ⟨c21957 h, c21958 h⟩⟩, ⟨⟨c21959, c21960⟩, ⟨c21961, c21964⟩⟩⟩⟩, ⟨⟨⟨⟨c21965, c21968⟩, ⟨c21970, c21972⟩⟩, ⟨⟨c21973 h, c21974⟩, ⟨c21975, c21978⟩⟩⟩, ⟨⟨⟨c21979, c21984 h⟩, ⟨c21986 h, c21987⟩⟩, ⟨⟨c21996 h, c21998 h⟩, ⟨c22000 h, c22001 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c22003, c22007⟩, ⟨c22016 h, c22017⟩⟩, ⟨⟨c22018, c22022⟩, ⟨c22026, c22028⟩⟩⟩, ⟨⟨⟨c22030, c22031 h⟩, ⟨c22032 h, c22033⟩⟩, ⟨⟨c22034, c22035⟩, ⟨c22038, c22039⟩⟩⟩⟩, ⟨⟨⟨⟨c22043 h, c22045 h⟩, ⟨c22046, c22047 h⟩⟩, ⟨⟨c22049, c22053⟩, ⟨c22058 h, c22060 h⟩⟩⟩, ⟨⟨⟨c22061, c22073 h⟩, ⟨c22074, c22075⟩⟩, ⟨⟨c22077, c22078⟩, ⟨c22079, c22082 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c22083 h, c22084 h⟩, ⟨c22085, c22086⟩⟩, ⟨⟨c22088, c22090⟩, ⟨c22093 h, c22094 h⟩⟩⟩, ⟨⟨⟨c22095 h, c22144⟩, ⟨c22151, c22180⟩⟩, ⟨⟨c22188 h, c22190⟩, ⟨c22191, c22193⟩⟩⟩⟩, ⟨⟨⟨⟨c22194, c22195⟩, ⟨c22198 h, c22199 h⟩⟩, ⟨⟨c22200 h, c22201⟩, ⟨c22202, c22204⟩⟩⟩, ⟨⟨⟨c22206, c22209 h⟩, ⟨c22210 h, c22211 h⟩⟩, ⟨⟨c22213, c22220⟩, ⟨c22249, c22257 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c22259, c22260⟩, ⟨c22262, c22267⟩⟩, ⟨⟨c22268, c22271 h⟩, ⟨c22273, c22275⟩⟩⟩, ⟨⟨⟨c22276, c22277 h⟩, ⟨c22278, c22279⟩⟩, ⟨⟨c22281, c22282⟩, ⟨c22283, c22285⟩⟩⟩⟩, ⟨⟨⟨⟨c22286, c22287⟩, ⟨c22288, c22289⟩⟩, ⟨⟨c22290, c22291⟩, ⟨c22292, c22294⟩⟩⟩, ⟨⟨⟨c22295, c22296⟩, ⟨c22298, c22300⟩⟩, ⟨c22303 h, c22304 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39857
