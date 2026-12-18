import Section6Pilot.Attach39856
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch08
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39856
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39856 Attach39856 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 690 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 693 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 696 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 699 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 702 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 703 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4
  | 704 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5
  | 705 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 708 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 714 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩
  | 717 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩
  | 720 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩
  | 723 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩
  | 726 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩
  | 727 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 3
  | 728 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 5
  | 729 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩
  | 732 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩
  | 744 => endFull t B A {0,1,2} {3,5,6} 4 3
  | 746 => endC2 t B A {0,1,2} {3,5,6} 4 3 0
  | 747 => endC2 t B A {0,1,2} {3,5,6} 4 3 1
  | 751 => ordFull t B {0,1,2} {3,5,6} 4 5
  | 752 => ordFull t B {0,1,2} {3,5,6} 4 6
  | 753 => ordFull t A {3,5,6} {0,1,2} 4 0
  | 754 => ordFull t B {3,5,6} {0,1,2} 4 0
  | 755 => endFull t A B {0,1,2} {4,5,6} 3 4
  | 762 => ordFull t A {0,1,2} {4,5,6} 3 5
  | 763 => ordFull t A {0,1,2} {4,5,6} 3 6
  | 773 => ordFull t A {4,5,6} {0,1,2} 3 0
  | 774 => ordFull t B {4,5,6} {0,1,2} 3 0
  | 775 => ordFull t A {0,3,5} {1,2,6} 4 6
  | 776 => ordFull t B {0,3,5} {1,2,6} 4 6
  | 786 => ordFull t B {1,2,6} {0,3,5} 4 0
  | 787 => endFull t B A {1,2,6} {0,3,5} 4 3
  | 794 => ordFull t B {1,2,6} {0,3,5} 4 5
  | 795 => ordFull t A {0,4,5} {1,2,6} 3 6
  | 796 => ordFull t B {0,4,5} {1,2,6} 3 6
  | 806 => ordFull t B {1,2,6} {0,4,5} 3 0
  | 807 => endFull t B A {1,2,6} {0,4,5} 3 4
  | 808 => endC1 t A {1,2,6} {0,4,5} 3 4
  | 809 => endC2 t B A {1,2,6} {0,4,5} 3 4 1
  | 810 => endC2 t B A {1,2,6} {0,4,5} 3 4 2
  | 811 => endC2 t B A {1,2,6} {0,4,5} 3 4 6
  | 812 => False
  | 813 => endC3b t B A {1,2,6} {0,4,5} 3 4
  | 814 => ordFull t B {1,2,6} {0,4,5} 3 5
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39856.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach39856.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach39856.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach39856.val Selector.valuation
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

private theorem aux690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 690 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 690 (by decide)]
  rfl

private theorem aux693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 693 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 693 (by decide)]
  rfl

private theorem aux696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 696 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 696 (by decide)]
  rfl

private theorem aux699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 699 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

private theorem aux702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 702 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 702 (by decide)]
  rfl

private theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

private theorem aux704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 704 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 704 (by decide)]
  rfl

private theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 714 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 714 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 720 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 720 (by decide)]
  rfl

private theorem aux723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 723 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 723 (by decide)]
  rfl

private theorem aux726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 726 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 726 (by decide)]
  rfl

private theorem aux727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 727 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 3 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 727 (by decide)]
  rfl

private theorem aux728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 728 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 5 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 728 (by decide)]
  rfl

private theorem aux729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 729 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 729 (by decide)]
  rfl

private theorem aux732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 732 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩ := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 732 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ endFull t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ endC2 t B A {0,1,2} {3,5,6} 4 3 0 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ endC2 t B A {0,1,2} {3,5,6} 4 3 1 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ ordFull t B {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ ordFull t B {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ ordFull t A {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ ordFull t B {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ endFull t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ ordFull t A {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ ordFull t A {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ ordFull t B {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ ordFull t A {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ ordFull t B {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 786 ↔ ordFull t B {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 786 (by decide)]
  rfl

private theorem aux787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 787 ↔ endFull t B A {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 787 (by decide)]
  rfl

private theorem aux794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 794 ↔ ordFull t B {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 794 (by decide)]
  rfl

private theorem aux795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 795 ↔ ordFull t A {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 795 (by decide)]
  rfl

private theorem aux796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 796 ↔ ordFull t B {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 796 (by decide)]
  rfl

private theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ ordFull t B {1,2,6} {0,4,5} 3 0 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

private theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ endFull t B A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

private theorem aux808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 808 ↔ endC1 t A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 808 (by decide)]
  rfl

private theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ endC2 t B A {1,2,6} {0,4,5} 3 4 1 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

private theorem aux810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 810 ↔ endC2 t B A {1,2,6} {0,4,5} 3 4 2 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 810 (by decide)]
  rfl

private theorem aux811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 811 ↔ endC2 t B A {1,2,6} {0,4,5} 3 4 6 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 811 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ False := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 813 ↔ endC3b t B A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 813 (by decide)]
  rfl

private theorem aux814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 814 ↔ ordFull t B {1,2,6} {0,4,5} 3 5 := by
  unfold v Attach39856.val Selector.valuation
  rw [Membership.selector 814 (by decide)]
  rfl

private theorem c276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 149 → ¬ v t A B 232 → ¬ v t A B 154 → ¬ v t A B 150 → ¬ v t A B 153 → ¬ v t A B 5 → ¬ v t A B 30 → False := by
  intro hp
  have hm : ps[29] ∈ family G t B := (Membership.right 29 (by decide)).mp hp
  have hsub : ∀ s ∈ ([5, 112] : List Nat), Joint.decode s ∈ ps[29] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[29] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([5, 112] : List Nat), s ∈ raw[29] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 29 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[29].card = raw[29].length := by
    have hok := matched.2 29 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([5, 112] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[29].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := ps.length) (offY := 0) h.agree checked matched h.crit
    h.flip.sep h.flip.cut h.flip.ha h.flip.hb outB outA (by decide) (by decide) hm [5, 112] hsub hbud [232, 154, 150, 153, 5, 30]
    (by decide +kernel) (by decide +kernel)

private theorem c25233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 690 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux690.mpr h3)

private theorem c25252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat false 25 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 690 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux690.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 121 → ¬ v t A B 127 → ¬ v t A B 122 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 121 → ¬ v t A B 127 → ¬ v t A B 120 → ¬ v t A B 693 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux693.mpr h3)

private theorem c25266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c25271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 182 → False := by
  intro p deny
  exact deny ((litPat true 62 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 693 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux693.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 121 → ¬ v t A B 122 → ¬ v t A B 124 → ¬ v t A B 696 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux696.mpr h3)

private theorem c25283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 140 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux696.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 699 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux699.mpr h3)

private theorem c25299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 699 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux699.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 702 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux702.mpr h3)

private theorem c25312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c25314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 31 → False := by
  intro p deny
  exact deny ((litPat false 30 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat false 65 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux702.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 703 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux703.mp p).1)

private theorem c25323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 704 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux704.mp p).1)

private theorem c25325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 702 → ¬ v t A B 703 → ¬ v t A B 704 → ¬ v t A B 124 → False := by
  intro p n0 n1 nb
  rcases (aux702.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux703.mpr hp)
  · exact n1 (aux704.mpr hq)

private theorem c25326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 123 → ¬ v t A B 125 → ¬ v t A B 126 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 123 → ¬ v t A B 125 → ¬ v t A B 120 → ¬ v t A B 705 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux705.mpr h3)

private theorem c25330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 705 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux705.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 123 → ¬ v t A B 126 → ¬ v t A B 124 → ¬ v t A B 708 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux708.mpr h3)

private theorem c25348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 185 → False := by
  intro p deny
  exact deny ((litPat true 65 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux708.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c25357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 38 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,6,1,2⟩) h (by decide) (by decide) ((litPat false 37 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 157 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,6,1,2⟩) h.flip (by decide) (by decide) ((litPat true 37 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 40 → ¬ v t A B 65 → ¬ v t A B 43 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide)
    ((litPat false 39 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 64 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 42 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 40 → ¬ v t A B 43 → ¬ v t A B 47 → ¬ v t A B 714 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 39 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 42 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 46 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux714.mpr h3)

private theorem c25381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat false 67 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c25385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 714 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux714.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c25392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 159 → ¬ v t A B 184 → ¬ v t A B 162 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 39 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 64 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 42 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 159 → ¬ v t A B 184 → ¬ v t A B 156 → ¬ v t A B 717 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 39 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 64 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 36 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux717.mpr h3)

private theorem c25394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 162 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 202 → False := by
  intro p deny
  exact deny ((litPat true 82 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 201 → False := by
  intro p deny
  exact deny ((litPat true 81 [0, 1, 2, 0, 3, 4, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 198 → False := by
  intro p deny
  exact deny ((litPat true 78 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 197 → False := by
  intro p deny
  exact deny ((litPat true 77 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux717.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 159 → ¬ v t A B 162 → ¬ v t A B 166 → ¬ v t A B 720 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 39 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 42 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 46 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux720.mpr h3)

private theorem c25409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 184 → False := by
  intro p deny
  exact deny ((litPat true 64 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c25412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 187 → False := by
  intro p deny
  exact deny ((litPat true 67 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c25416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 720 → ¬ v t A B 161 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux720.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c25423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 41 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((litPat false 40 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 160 → ¬ v t A B 186 → False := by
  intro p deny
  exact deny ((litPat true 66 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((litPat true 40 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 48 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,6,1,2⟩) h (by decide) (by decide) ((litPat false 47 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 167 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,6,1,2⟩) h.flip (by decide) (by decide) ((litPat true 47 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 50 → ¬ v t A B 61 → ¬ v t A B 53 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide)
    ((litPat false 49 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 60 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 52 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 50 → ¬ v t A B 61 → ¬ v t A B 47 → ¬ v t A B 723 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 49 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 60 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 46 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux723.mpr h3)

private theorem c25435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat false 94 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 723 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat false 90 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux723.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 50 → ¬ v t A B 53 → ¬ v t A B 37 → ¬ v t A B 726 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 49 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 52 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 36 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux726.mpr h3)

private theorem c25451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux726.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c25457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux727.mp p).1)

private theorem c25458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 727 → ¬ v t A B 156 → ¬ v t A B 159 → ¬ v t A B 162 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 70 9) (fun q => TradeIndex.armTest ⟨3,5,4,0⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [156, 159, 162] (by decide +kernel) (aux727.mp p).2

private theorem c25459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux728.mp p).1)

private theorem c25460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 728 → ¬ v t A B 156 → ¬ v t A B 166 → ¬ v t A B 176 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 70 33) (fun q => TradeIndex.armTest ⟨3,5,4,0⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [156, 166, 176] (by decide +kernel) (aux728.mp p).2

private theorem c25461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 726 → ¬ v t A B 727 → ¬ v t A B 728 → ¬ v t A B 156 → False := by
  intro p n0 n1 nb
  rcases (aux726.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 36 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux727.mpr hp)
  · exact n1 (aux728.mpr hq)

private theorem c25462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 169 → ¬ v t A B 180 → ¬ v t A B 172 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 49 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 60 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 52 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c25463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 169 → ¬ v t A B 180 → ¬ v t A B 166 → ¬ v t A B 729 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 49 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 60 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 46 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux729.mpr h3)

private theorem c25465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 215 → False := by
  intro p deny
  exact deny ((litPat true 95 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c25466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 214 → False := by
  intro p deny
  exact deny ((litPat true 94 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c25469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 211 → False := by
  intro p deny
  exact deny ((litPat true 91 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c25470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 729 → ¬ v t A B 210 → False := by
  intro p deny
  exact deny ((litPat true 90 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux729.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c25478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 169 → ¬ v t A B 172 → ¬ v t A B 156 → ¬ v t A B 732 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 49 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 52 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 36 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux732.mpr h3)

private theorem c25482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c25486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 732 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux732.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c25493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 51 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat false 61 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((litPat false 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 170 → ¬ v t A B 181 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((litPat true 50 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c25499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 5 → ¬ v t A B 8 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c25503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 47 → ¬ v t A B 65 → ¬ v t A B 53 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 46 64 52 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c25504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 166 → ¬ v t A B 184 → ¬ v t A B 172 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 46 64 52 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c25552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 744 → ¬ v t A B 128 → False := by
  intro p deny
  have mem := (aux744.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 746 → ¬ v t A B 5 → ¬ v t A B 41 → ¬ v t A B 67 → False := by
  intro p
  have hw := (aux746.mp p).2.2
  rw [show insert (4 : V) (({3,5,6} : Finset V).erase 3) = Joint.decode 112 by decide,
      show ({0,1,2} : Finset V).erase 0 = Joint.decode 6 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 6 8)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 41, 67] (by decide +kernel) hw

private theorem c25559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 747 → ¬ v t A B 5 → ¬ v t A B 30 → False := by
  intro p
  have hw := (aux747.mp p).2.2
  rw [show insert (4 : V) (({3,5,6} : Finset V).erase 3) = Joint.decode 112 by decide,
      show ({0,1,2} : Finset V).erase 1 = Joint.decode 5 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 5 8)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 30] (by decide +kernel) hw

private theorem c25585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux751.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux752.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 120 → ¬ v t A B 744 → ¬ v t A B 751 → ¬ v t A B 752 → ¬ v t A B 128 → False := by
  intro p na744 na751 na752 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39856 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 39856 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na744 (aux744.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39856 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na751 (aux751.mpr hand)
    · exact na752 (aux752.mpr hand)

private theorem c25599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := (aux753.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 61 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux753.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux753.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux753.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 64 → False := by
  intro p deny
  have mem := ((aux753.mp p).2.1 6 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide,
      show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 63 (by decide) [0, 1, 1, 2, 3, 2, 4] rfl {3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 1 → ¬ v t A B 753 → ¬ v t A B 62 → False := by
  intro p na753 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 61 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na753 (aux753.mpr hand)

private theorem c25608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 1 → ¬ v t A B 753 → ¬ v t A B 25 → False := by
  intro p na753 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 24 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na753 (aux753.mpr hand)

private theorem c25609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 1 → ¬ v t A B 753 → ¬ v t A B 12 → False := by
  intro p na753 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na753 (aux753.mpr hand)

private theorem c25610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 181 → False := by
  intro p deny
  have mem := (aux754.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 61 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 128 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 122 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 183 → False := by
  intro p deny
  have mem := ((aux754.mp p).2.1 6 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide,
      show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 63 (by decide) [0, 1, 1, 2, 3, 2, 4] rfl {3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 120 → ¬ v t A B 754 → ¬ v t A B 181 → False := by
  intro p na754 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 61 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na754 (aux754.mpr hand)

private theorem c25619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 120 → ¬ v t A B 754 → ¬ v t A B 144 → False := by
  intro p na754 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 24 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na754 (aux754.mpr hand)

private theorem c25620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 120 → ¬ v t A B 754 → ¬ v t A B 131 → False := by
  intro p na754 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na754 (aux754.mpr hand)

private theorem c25621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux755.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 30 → False := by
  intro p deny
  have mem := ((aux762.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 30 → False := by
  intro p deny
  have mem := ((aux763.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 5 → ¬ v t A B 755 → ¬ v t A B 762 → ¬ v t A B 763 → ¬ v t A B 9 → False := by
  intro p na755 na762 na763 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39856 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 39856 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na755 (aux755.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 39856 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na762 (aux762.mpr hand)
    · exact na763 (aux763.mpr hand)

private theorem c25715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 67 → False := by
  intro p deny
  have mem := (aux773.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 66 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux773.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux773.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 773 → ¬ v t A B 68 → False := by
  intro p deny
  have mem := ((aux773.mp p).2.1 6 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide,
      show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 67 (by decide) [0, 1, 1, 2, 3, 3, 4] rfl {4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 5 → ¬ v t A B 773 → ¬ v t A B 67 → False := by
  intro p na773 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 66 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na773 (aux773.mpr hand)

private theorem c25724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 5 → ¬ v t A B 773 → ¬ v t A B 30 → False := by
  intro p na773 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na773 (aux773.mpr hand)

private theorem c25725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 5 → ¬ v t A B 773 → ¬ v t A B 17 → False := by
  intro p na773 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na773 (aux773.mpr hand)

private theorem c25726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 186 → False := by
  intro p deny
  have mem := (aux774.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 128 → False := by
  intro p deny
  have mem := ((aux774.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := ((aux774.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := ((aux774.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 774 → ¬ v t A B 187 → False := by
  intro p deny
  have mem := ((aux774.mp p).2.1 6 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide,
      show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 67 (by decide) [0, 1, 1, 2, 3, 3, 4] rfl {4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 124 → ¬ v t A B 774 → ¬ v t A B 186 → False := by
  intro p na774 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 66 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na774 (aux774.mpr hand)

private theorem c25735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 124 → ¬ v t A B 774 → ¬ v t A B 149 → False := by
  intro p na774 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na774 (aux774.mpr hand)

private theorem c25736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 124 → ¬ v t A B 774 → ¬ v t A B 136 → False := by
  intro p na774 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 39856 3 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na774 (aux774.mpr hand)

private theorem c25737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 39 → False := by
  intro p deny
  have mem := (aux775.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 38 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux775.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 60 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 64 → False := by
  intro p deny
  have mem := ((aux775.mp p).2.1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 63 (by decide) [0, 1, 1, 2, 3, 2, 4] rfl {3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := ((aux775.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := ((aux775.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 42 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 37 → ¬ v t A B 775 → ¬ v t A B 75 → False := by
  intro p na775 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 36 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth false 74 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na775 (aux775.mpr hand)

private theorem c25746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 37 → ¬ v t A B 775 → ¬ v t A B 74 → False := by
  intro p na775 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 36 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth false 73 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na775 (aux775.mpr hand)

private theorem c25747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 37 → ¬ v t A B 775 → ¬ v t A B 39 → False := by
  intro p na775 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 36 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth false 38 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na775 (aux775.mpr hand)

private theorem c25748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 158 → False := by
  intro p deny
  have mem := (aux776.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 38 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 180 → False := by
  intro p deny
  have mem := ((aux776.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth true 60 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 183 → False := by
  intro p deny
  have mem := ((aux776.mp p).2.1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 63 (by decide) [0, 1, 1, 2, 3, 2, 4] rfl {3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := ((aux776.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 162 → False := by
  intro p deny
  have mem := ((aux776.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 42 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 156 → ¬ v t A B 776 → ¬ v t A B 194 → False := by
  intro p na776 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 36 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth true 74 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na776 (aux776.mpr hand)

private theorem c25757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 156 → ¬ v t A B 776 → ¬ v t A B 193 → False := by
  intro p na776 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 36 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth true 73 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na776 (aux776.mpr hand)

private theorem c25758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 156 → ¬ v t A B 776 → ¬ v t A B 158 → False := by
  intro p na776 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 36 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth true 38 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na776 (aux776.mpr hand)

private theorem c25807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := ((aux786.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 74 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 193 → False := by
  intro p deny
  have mem := ((aux786.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 73 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 787 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := (aux787.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := ((aux794.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 74 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 794 → ¬ v t A B 193 → False := by
  intro p deny
  have mem := ((aux794.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 73 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 156 → ¬ v t A B 786 → ¬ v t A B 787 → ¬ v t A B 794 → ¬ v t A B 176 → False := by
  intro p na786 na787 na794 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 36 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth true 56 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39856 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39856 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na787 (aux787.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39856 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na786 (aux786.mpr hand)
    · exact na794 (aux794.mpr hand)

private theorem c25853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 49 → False := by
  intro p deny
  have mem := (aux795.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 48 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux795.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth false 64 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 68 → False := by
  intro p deny
  have mem := ((aux795.mp p).2.1 0 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 67 (by decide) [0, 1, 1, 2, 3, 3, 4] rfl {4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 57 → False := by
  intro p deny
  have mem := ((aux795.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 56 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 60 → False := by
  intro p deny
  have mem := ((aux795.mp p).2.1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 59 (by decide) [0, 1, 1, 2, 3, 0, 4] rfl {0,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 795 → ¬ v t A B 53 → False := by
  intro p deny
  have mem := ((aux795.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 52 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 47 → ¬ v t A B 795 → ¬ v t A B 88 → False := by
  intro p na795 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 46 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth false 87 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na795 (aux795.mpr hand)

private theorem c25862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 47 → ¬ v t A B 795 → ¬ v t A B 87 → False := by
  intro p na795 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 46 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth false 86 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na795 (aux795.mpr hand)

private theorem c25863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 47 → ¬ v t A B 795 → ¬ v t A B 49 → False := by
  intro p na795 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 46 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth false 48 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na795 (aux795.mpr hand)

private theorem c25864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := (aux796.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 48 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 184 → False := by
  intro p deny
  have mem := ((aux796.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 64 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 187 → False := by
  intro p deny
  have mem := ((aux796.mp p).2.1 0 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 67 (by decide) [0, 1, 1, 2, 3, 3, 4] rfl {4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := ((aux796.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 796 → ¬ v t A B 172 → False := by
  intro p deny
  have mem := ((aux796.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 52 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 166 → ¬ v t A B 796 → ¬ v t A B 207 → False := by
  intro p na796 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 46 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na796 (aux796.mpr hand)

private theorem c25873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 166 → ¬ v t A B 796 → ¬ v t A B 206 → False := by
  intro p na796 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 46 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth true 86 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na796 (aux796.mpr hand)

private theorem c25874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 166 → ¬ v t A B 796 → ¬ v t A B 168 → False := by
  intro p na796 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 46 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth true 48 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39856 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39856 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na796 (aux796.mpr hand)

private theorem c25923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 206 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 86 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 806 → ¬ v t A B 187 → False := by
  intro p deny
  have mem := ((aux806.mp p).2.1 6 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 67 (by decide) [0, 1, 1, 2, 3, 3, 4] rfl {1,2} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := (aux807.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 56 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 808 → ¬ v t A B 37 → False := by
  intro p deny
  have mem := aux808.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = {0,3,5} by decide] at mem
  exact deny ((litBoth false 36 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 809 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := (aux809.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 810 → ¬ v t A B 37 → ¬ v t A B 74 → False := by
  intro p
  have hw := (aux810.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 2 = Joint.decode 66 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 66 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [37, 74] (by decide +kernel) hw

private theorem c25940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 811 → ¬ v t A B 37 → ¬ v t A B 38 → ¬ v t A B 39 → False := by
  intro p
  have hw := (aux811.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 6 = Joint.decode 6 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 6 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [37, 38, 39] (by decide +kernel) hw

private theorem c25941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 220 → False := by
  intro p; exact (aux812.mp p).elim

private theorem c25942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 207 → False := by
  intro p; exact (aux812.mp p).elim

private theorem c25944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 206 → False := by
  intro p; exact (aux812.mp p).elim

private theorem c25945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 179 → False := by
  intro p; exact (aux812.mp p).elim

private theorem c25946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 168 → False := by
  intro p; exact (aux812.mp p).elim

private theorem c25948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 220 → False := by
  intro p deny
  have mem := ((aux813.mp p).1 1 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 100 (by decide) [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux813.mp p).1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 219 → False := by
  intro p deny
  have mem := ((aux813.mp p).1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 99 (by decide) [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 206 → False := by
  intro p deny
  have mem := ((aux813.mp p).1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 86 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 179 → False := by
  intro p deny
  have mem := ((aux813.mp p).1 6 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 59 (by decide) [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := ((aux813.mp p).1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 48 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 223 → False := by
  intro p deny
  have mem := (aux813.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litSingle true 103 (by decide) [0, 1, 2, 3, 4, 0, 5] rfl {0,5} (by unfold matchesSingle; decide +kernel)).mpr mem)

private theorem c25955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 813 → ¬ v t A B 209 → False := by
  intro p deny
  exact deny ((litSingle true 89 (by decide) [0, 1, 2, 3, 0, 0, 4] rfl {0,4,5} (by unfold matchesSingle; decide +kernel)).mpr (aux813.mp p).2.2.1)

private theorem c25957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 807 → ¬ v t A B 808 → ¬ v t A B 809 → ¬ v t A B 810 → ¬ v t A B 811 → ¬ v t A B 812 → ¬ v t A B 813 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux807.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux808.mpr h1)
  · have hcases : ∀ d ∈ ({1,2,6} : Finset V), d = 1 ∨ d = 2 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux809.mpr h2)
    · exact n2b (aux810.mpr h2)
    · exact n2c (aux811.mpr h2)
  · exact n3b (aux813.mpr h3)

private theorem c25958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 172 → False := by
  intro p deny
  have mem := (aux814.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 52 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux814.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth true 87 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 206 → False := by
  intro p deny
  have mem := ((aux814.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 86 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 814 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := ((aux814.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 48 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c25967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 166 → ¬ v t A B 806 → ¬ v t A B 807 → ¬ v t A B 814 → ¬ v t A B 176 → False := by
  intro p na806 na807 na814 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 46 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth true 56 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39856 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39856 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na807 (aux807.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39856 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na806 (aux806.mpr hand)
    · exact na814 (aux814.mpr hand)

private theorem c25968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39856) : v t A B 166 → ¬ v t A B 806 → ¬ v t A B 807 → ¬ v t A B 814 → ¬ v t A B 172 → False := by
  intro p na806 na807 na814 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 46 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth true 52 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39856 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39856 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na807 (aux807.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39856 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na806 (aux806.mpr hand)
    · exact na814 (aux814.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39856 i j = true) : False := by
  have agree : Realizes G t 39856 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39856 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39856.unsat (v t A B) (show R39856.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 16 (by decide), no 19 (by decide)⟩, ⟨no 20 (by decide), no 21 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 24 (by decide), no 25 (by decide)⟩, ⟨no 28 (by decide), no 29 (by decide)⟩⟩, ⟨⟨no 30 (by decide), no 32 (by decide)⟩, ⟨no 33 (by decide), no 34 (by decide)⟩⟩⟩, ⟨⟨⟨no 36 (by decide), no 38 (by decide)⟩, ⟨no 39 (by decide), no 41 (by decide)⟩⟩, ⟨⟨no 42 (by decide), no 46 (by decide)⟩, ⟨no 48 (by decide), no 49 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 51 (by decide), no 52 (by decide)⟩, ⟨no 56 (by decide), no 59 (by decide)⟩⟩, ⟨⟨no 60 (by decide), no 61 (by decide)⟩, ⟨no 62 (by decide), no 63 (by decide)⟩⟩⟩, ⟨⟨⟨no 64 (by decide), no 65 (by decide)⟩, ⟨no 66 (by decide), no 67 (by decide)⟩⟩, ⟨⟨no 73 (by decide), no 74 (by decide)⟩, ⟨no 77 (by decide), no 78 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 81 (by decide), no 82 (by decide)⟩, ⟨no 86 (by decide), no 87 (by decide)⟩⟩, ⟨⟨no 89 (by decide), no 90 (by decide)⟩, ⟨no 91 (by decide), no 94 (by decide)⟩⟩⟩, ⟨⟨⟨no 95 (by decide), no 99 (by decide)⟩, ⟨no 100 (by decide), no 103 (by decide)⟩⟩, ⟨⟨no 112 (by decide), c276 h⟩, ⟨row553 h.agree (rest t A B), row554 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row556 h.agree (rest t A B), row558 h.agree (rest t A B)⟩, ⟨row559 h.agree (rest t A B), row564 h.agree (rest t A B)⟩⟩, ⟨⟨row591 h.agree (rest t A B), row651 h.agree (rest t A B)⟩, ⟨row652 h.agree (rest t A B), row654 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row663 h.agree (rest t A B), row664 h.agree (rest t A B)⟩, ⟨row675 h.agree (rest t A B), row678 h.agree (rest t A B)⟩⟩, ⟨⟨row681 h.agree (rest t A B), row682 h.agree (rest t A B)⟩, ⟨row757 h.agree (rest t A B), row758 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row759 h.agree (rest t A B), row760 h.agree (rest t A B)⟩, ⟨row769 h.agree (rest t A B), row770 h.agree (rest t A B)⟩⟩, ⟨⟨row781 h.agree (rest t A B), row788 h.agree (rest t A B)⟩, ⟨row863 h.agree (rest t A B), row865 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row866 h.agree (rest t A B), row867 h.agree (rest t A B)⟩, ⟨row868 h.agree (rest t A B), row869 h.agree (rest t A B)⟩⟩, ⟨⟨row871 h.agree (rest t A B), row873 h.agree (rest t A B)⟩, ⟨row875 h.agree (rest t A B), row881 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row885 h.agree (rest t A B), row892 h.agree (rest t A B)⟩, ⟨row918 h.agree (rest t A B), row1009 h.agree (rest t A B)⟩⟩, ⟨⟨row1010 h.agree (rest t A B), row1011 h.agree (rest t A B)⟩, ⟨row1012 h.agree (rest t A B), row1018 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1024 h.agree (rest t A B), row1072 h.agree (rest t A B)⟩, ⟨row1073 h.agree (rest t A B), row1170 h.agree (rest t A B)⟩⟩, ⟨⟨row1171 h.agree (rest t A B), row1172 h.agree (rest t A B)⟩, ⟨row1175 h.agree (rest t A B), row1176 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1195 h.agree (rest t A B), row1197 h.agree (rest t A B)⟩, ⟨row1198 h.agree (rest t A B), row1278 h.agree (rest t A B)⟩⟩, ⟨⟨row1279 h.agree (rest t A B), row1280 h.agree (rest t A B)⟩, ⟨row1283 h.agree (rest t A B), row1284 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1303 h.agree (rest t A B), row1306 h.agree (rest t A B)⟩, ⟨row1385 h.agree (rest t A B), row1386 h.agree (rest t A B)⟩⟩, ⟨⟨row1387 h.agree (rest t A B), row1389 h.agree (rest t A B)⟩, ⟨row1390 h.agree (rest t A B), row1391 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1395 h.agree (rest t A B), row1398 h.agree (rest t A B)⟩, ⟨row1419 h.agree (rest t A B), row1420 h.agree (rest t A B)⟩⟩, ⟨⟨row1485 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1486 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1487 h.agree (rest t A B), row1488 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1489 h.agree (rest t A B), row1490 h.agree (rest t A B)⟩, ⟨row1491 h.agree (rest t A B), row1492 h.agree (rest t A B)⟩⟩, ⟨⟨row1495 h.agree (rest t A B), row1496 h.agree (rest t A B)⟩, ⟨row1526 h.agree (rest t A B), row1585 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1586 h.agree (rest t A B), row1587 h.agree (rest t A B)⟩, ⟨row1588 h.agree (rest t A B), row1590 h.agree (rest t A B)⟩⟩, ⟨⟨row1609 h.agree (rest t A B), row1610 h.agree (rest t A B)⟩, ⟨row1691 h.agree (rest t A B), row1692 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1693 h.agree (rest t A B), row1694 h.agree (rest t A B)⟩, ⟨row1696 h.agree (rest t A B), row1706 h.agree (rest t A B)⟩⟩, ⟨⟨row1715 h.agree (rest t A B), row1716 h.agree (rest t A B)⟩, ⟨row1720 h.agree (rest t A B), row1798 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1800 h.agree (rest t A B), row1801 h.agree (rest t A B)⟩, ⟨row1802 h.agree (rest t A B), row1803 h.agree (rest t A B)⟩⟩, ⟨⟨row1804 h.agree (rest t A B), row1807 h.agree (rest t A B)⟩, ⟨row1809 h.agree (rest t A B), row1815 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1818 h.agree (rest t A B), row1819 h.agree (rest t A B)⟩, ⟨row1849 h.agree (rest t A B), row1850 h.agree (rest t A B)⟩⟩, ⟨⟨row1943 h.agree (rest t A B), row1944 h.agree (rest t A B)⟩, ⟨row1945 h.agree (rest t A B), row1946 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1949 h.agree (rest t A B), row1950 h.agree (rest t A B)⟩, ⟨row1951 h.agree (rest t A B), row1955 h.agree (rest t A B)⟩⟩, ⟨⟨row1956 h.agree (rest t A B), row1958 h.agree (rest t A B)⟩, ⟨row1965 h.agree (rest t A B), row1966 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2006 h.agree (rest t A B), row2103 h.agree (rest t A B)⟩, ⟨row2104 h.agree (rest t A B), row2109 h.agree (rest t A B)⟩⟩, ⟨⟨row2110 h.agree (rest t A B), row2127 h.agree (rest t A B)⟩, ⟨row2128 h.agree (rest t A B), row2132 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2211 h.agree (rest t A B), row2212 h.agree (rest t A B)⟩, ⟨row2214 h.agree (rest t A B), row2216 h.agree (rest t A B)⟩⟩, ⟨⟨row2217 h.agree (rest t A B), row2218 h.agree (rest t A B)⟩, ⟨row2234 h.agree (rest t A B), row2235 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2236 h.agree (rest t A B), row2240 h.agree (rest t A B)⟩, ⟨row2319 h.agree (rest t A B), row2320 h.agree (rest t A B)⟩⟩, ⟨⟨row2321 h.agree (rest t A B), row2322 h.agree (rest t A B)⟩, ⟨row2323 h.agree (rest t A B), row2324 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2328 h.agree (rest t A B), row2330 h.agree (rest t A B)⟩, ⟨row2353 h.agree (rest t A B), row2354 h.agree (rest t A B)⟩⟩, ⟨⟨row2419 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2420 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3319 h.agree (rest t A B), row3323 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3324 h.agree (rest t A B), row3326 h.agree (rest t A B)⟩, ⟨row3405 h.agree (rest t A B), row3408 h.agree (rest t A B)⟩⟩, ⟨⟨row3429 h.agree (rest t A B), row3543 h.agree (rest t A B)⟩, ⟨row3544 h.agree (rest t A B), row3562 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3630 h.agree (rest t A B), row3633 h.agree (rest t A B)⟩, ⟨row3637 h.agree (rest t A B), row3735 h.agree (rest t A B)⟩⟩, ⟨⟨row3736 h.agree (rest t A B), row3741 h.agree (rest t A B)⟩, ⟨row3746 h.agree (rest t A B), row3846 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3853 h.agree (rest t A B), row3855 h.agree (rest t A B)⟩, ⟨row3856 h.agree (rest t A B), row3957 h.agree (rest t A B)⟩⟩, ⟨⟨row3959 h.agree (rest t A B), row3960 h.agree (rest t A B)⟩, ⟨row3962 h.agree (rest t A B), row4110 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4113 h.agree (rest t A B), row4121 h.agree (rest t A B)⟩, ⟨row4122 h.agree (rest t A B), row4215 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4216 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4221 h.agree (rest t A B)⟩, ⟨row4222 h.agree (rest t A B), row4223 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4306 h.agree (rest t A B), row4307 h.agree (rest t A B)⟩, ⟨row4313 h.agree (rest t A B), row4315 h.agree (rest t A B)⟩⟩, ⟨⟨row4332 h.agree (rest t A B), row4441 h.agree (rest t A B)⟩, ⟨row4442 h.agree (rest t A B), row4447 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row4449 h.agree (rest t A B), row4528 h.agree (rest t A B)⟩, ⟨row4529 h.agree (rest t A B), row4531 h.agree (rest t A B)⟩⟩, ⟨⟨row4537 h.agree (rest t A B), row4540 h.agree (rest t A B)⟩, ⟨row4633 h.agree (rest t A B), row4634 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4638 h.agree (rest t A B), row4743 h.agree (rest t A B)⟩, ⟨row4752 h.agree (rest t A B), row4753 h.agree (rest t A B)⟩⟩, ⟨⟨row4754 h.agree (rest t A B), row4856 h.agree (rest t A B)⟩, ⟨row4857 h.agree (rest t A B), row4860 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5009 h.agree (rest t A B), row5012 h.agree (rest t A B)⟩, ⟨row5019 h.agree (rest t A B), row5020 h.agree (rest t A B)⟩⟩, ⟨⟨row5113 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5114 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5124 h.agree (rest t A B), row5232 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5334 h.agree (rest t A B), row5460 h.agree (rest t A B)⟩, ⟨row5552 h.agree (rest t A B), row5698 h.agree (rest t A B)⟩⟩, ⟨⟨row5792 h.agree (rest t A B), row6018 h.agree (rest t A B)⟩, ⟨row6110 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6111 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6112 h.agree (rest t A B), row6114 h.agree (rest t A B)⟩, ⟨row6118 h.agree (rest t A B), row6121 h.agree (rest t A B)⟩⟩, ⟨⟨row6122 h.agree (rest t A B), row6197 h.agree (rest t A B)⟩, ⟨row6198 h.agree (rest t A B), row6200 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6201 h.agree (rest t A B), row6205 h.agree (rest t A B)⟩, ⟨row6206 h.agree (rest t A B), row6217 h.agree (rest t A B)⟩⟩, ⟨⟨row6219 h.agree (rest t A B), row6335 h.agree (rest t A B)⟩, ⟨row6336 h.agree (rest t A B), row6341 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6342 h.agree (rest t A B), row6344 h.agree (rest t A B)⟩, ⟨row6421 h.agree (rest t A B), row6422 h.agree (rest t A B)⟩⟩, ⟨⟨row6424 h.agree (rest t A B), row6425 h.agree (rest t A B)⟩, ⟨row6426 h.agree (rest t A B), row6430 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6527 h.agree (rest t A B), row6528 h.agree (rest t A B)⟩, ⟨row6531 h.agree (rest t A B), row6532 h.agree (rest t A B)⟩⟩, ⟨⟨row6535 h.agree (rest t A B), row6536 h.agree (rest t A B)⟩, ⟨row6537 h.agree (rest t A B), row6637 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6638 h.agree (rest t A B), row6645 h.agree (rest t A B)⟩, ⟨row6646 h.agree (rest t A B), row6749 h.agree (rest t A B)⟩⟩, ⟨⟨row6750 h.agree (rest t A B), row6751 h.agree (rest t A B)⟩, ⟨row6752 h.agree (rest t A B), row6761 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6764 h.agree (rest t A B), row6771 h.agree (rest t A B)⟩, ⟨row6772 h.agree (rest t A B), row6901 h.agree (rest t A B)⟩⟩, ⟨⟨row6902 h.agree (rest t A B), row6904 h.agree (rest t A B)⟩, ⟨row6913 h.agree (rest t A B), row6914 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7007 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7008 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7009 h.agree (rest t A B), row7010 h.agree (rest t A B)⟩⟩, ⟨⟨row7012 h.agree (rest t A B), row7020 h.agree (rest t A B)⟩, ⟨row7095 h.agree (rest t A B), row7096 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7098 h.agree (rest t A B), row7101 h.agree (rest t A B)⟩, ⟨row7113 h.agree (rest t A B), row7115 h.agree (rest t A B)⟩⟩, ⟨⟨row7143 h.agree (rest t A B), row7233 h.agree (rest t A B)⟩, ⟨row7234 h.agree (rest t A B), row7240 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7319 h.agree (rest t A B), row7320 h.agree (rest t A B)⟩, ⟨row7321 h.agree (rest t A B), row7325 h.agree (rest t A B)⟩⟩, ⟨⟨row7327 h.agree (rest t A B), row7328 h.agree (rest t A B)⟩, ⟨row7349 h.agree (rest t A B), row7425 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7426 h.agree (rest t A B), row7428 h.agree (rest t A B)⟩, ⟨row7429 h.agree (rest t A B), row7430 h.agree (rest t A B)⟩⟩, ⟨⟨row7536 h.agree (rest t A B), row7543 h.agree (rest t A B)⟩, ⟨row7544 h.agree (rest t A B), row7647 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7648 h.agree (rest t A B), row7649 h.agree (rest t A B)⟩, ⟨row7654 h.agree (rest t A B), row7659 h.agree (rest t A B)⟩⟩, ⟨⟨row7660 h.agree (rest t A B), row7800 h.agree (rest t A B)⟩, ⟨row7811 h.agree (rest t A B), row7812 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7905 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7906 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7915 h.agree (rest t A B), row7916 h.agree (rest t A B)⟩⟩, ⟨⟨row7921 h.agree (rest t A B), row7993 h.agree (rest t A B)⟩, ⟨row7994 h.agree (rest t A B), row7996 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row7999 h.agree (rest t A B), row8000 h.agree (rest t A B)⟩, ⟨row8021 h.agree (rest t A B), row8022 h.agree (rest t A B)⟩⟩, ⟨⟨row8123 h.agree (rest t A B), row8124 h.agree (rest t A B)⟩, ⟨row8135 h.agree (rest t A B), row8231 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8232 h.agree (rest t A B), row8233 h.agree (rest t A B)⟩, ⟨row8234 h.agree (rest t A B), row8251 h.agree (rest t A B)⟩⟩, ⟨⟨row8252 h.agree (rest t A B), row8343 h.agree (rest t A B)⟩, ⟨row8344 h.agree (rest t A B), row8347 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8350 h.agree (rest t A B), row8358 h.agree (rest t A B)⟩, ⟨row8469 h.agree (rest t A B), row8470 h.agree (rest t A B)⟩⟩, ⟨⟨row8471 h.agree (rest t A B), row8472 h.agree (rest t A B)⟩, ⟨row8490 h.agree (rest t A B), row8582 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8584 h.agree (rest t A B), row8587 h.agree (rest t A B)⟩, ⟨row8593 h.agree (rest t A B), row8602 h.agree (rest t A B)⟩⟩, ⟨⟨row8779 h.agree (rest t A B), row8780 h.agree (rest t A B)⟩, ⟨row8785 h.agree (rest t A B), row8792 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8808 h.agree (rest t A B), row8901 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8902 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8904 h.agree (rest t A B)⟩⟩, ⟨⟨row8906 h.agree (rest t A B), row8907 h.agree (rest t A B)⟩, ⟨row8908 h.agree (rest t A B), row8911 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8913 h.agree (rest t A B), row8915 h.agree (rest t A B)⟩, ⟨row8925 h.agree (rest t A B), row8947 h.agree (rest t A B)⟩⟩, ⟨⟨row8948 h.agree (rest t A B), row9014 h.agree (rest t A B)⟩, ⟨row9015 h.agree (rest t A B), row9016 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9017 h.agree (rest t A B), row9018 h.agree (rest t A B)⟩, ⟨row9019 h.agree (rest t A B), row9023 h.agree (rest t A B)⟩⟩, ⟨⟨row9042 h.agree (rest t A B), row9052 h.agree (rest t A B)⟩, ⟨row9123 h.agree (rest t A B), row9124 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9126 h.agree (rest t A B), row9127 h.agree (rest t A B)⟩, ⟨row9129 h.agree (rest t A B), row9132 h.agree (rest t A B)⟩⟩, ⟨⟨row9133 h.agree (rest t A B), row9134 h.agree (rest t A B)⟩, ⟨row9135 h.agree (rest t A B), row9136 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9161 h.agree (rest t A B), row9162 h.agree (rest t A B)⟩, ⟨row9233 h.agree (rest t A B), row9234 h.agree (rest t A B)⟩⟩, ⟨⟨row9235 h.agree (rest t A B), row9236 h.agree (rest t A B)⟩, ⟨row9249 h.agree (rest t A B), row9250 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9252 h.agree (rest t A B), row9253 h.agree (rest t A B)⟩, ⟨row9319 h.agree (rest t A B), row9320 h.agree (rest t A B)⟩⟩, ⟨⟨row9323 h.agree (rest t A B), row9327 h.agree (rest t A B)⟩, ⟨row9328 h.agree (rest t A B), row9329 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9330 h.agree (rest t A B), row9332 h.agree (rest t A B)⟩, ⟨row9415 h.agree (rest t A B), row9416 h.agree (rest t A B)⟩⟩, ⟨⟨row9417 h.agree (rest t A B), row9418 h.agree (rest t A B)⟩, ⟨row9420 h.agree (rest t A B), row9424 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9425 h.agree (rest t A B), row9426 h.agree (rest t A B)⟩, ⟨row9431 h.agree (rest t A B), row9435 h.agree (rest t A B)⟩⟩, ⟨⟨row9453 h.agree (rest t A B), row9531 h.agree (rest t A B)⟩, ⟨row9532 h.agree (rest t A B), row9534 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9535 h.agree (rest t A B), row9536 h.agree (rest t A B)⟩, ⟨row9541 h.agree (rest t A B), row9542 h.agree (rest t A B)⟩⟩, ⟨⟨row9568 h.agree (rest t A B), row9647 h.agree (rest t A B)⟩, ⟨row9648 h.agree (rest t A B), row9649 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9650 h.agree (rest t A B), row9652 h.agree (rest t A B)⟩, ⟨row9660 h.agree (rest t A B), row9662 h.agree (rest t A B)⟩⟩, ⟨⟨row9677 h.agree (rest t A B), row9767 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9768 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10631 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10632 h.agree (rest t A B), row10633 h.agree (rest t A B)⟩, ⟨row10634 h.agree (rest t A B), row10713 h.agree (rest t A B)⟩⟩, ⟨⟨row10714 h.agree (rest t A B), row10718 h.agree (rest t A B)⟩, ⟨row10744 h.agree (rest t A B), row10819 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10820 h.agree (rest t A B), row10823 h.agree (rest t A B)⟩, ⟨row10824 h.agree (rest t A B), row10911 h.agree (rest t A B)⟩⟩, ⟨⟨row10912 h.agree (rest t A B), row10914 h.agree (rest t A B)⟩, ⟨row10928 h.agree (rest t A B), row11013 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row11014 h.agree (rest t A B), row11016 h.agree (rest t A B)⟩, ⟨row11018 h.agree (rest t A B), row11046 h.agree (rest t A B)⟩⟩, ⟨⟨row11118 h.agree (rest t A B), row11120 h.agree (rest t A B)⟩, ⟨row11126 h.agree (rest t A B), row11136 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11141 h.agree (rest t A B), row11147 h.agree (rest t A B)⟩, ⟨row11250 h.agree (rest t A B), row11251 h.agree (rest t A B)⟩⟩, ⟨⟨row11252 h.agree (rest t A B), row11262 h.agree (rest t A B)⟩, ⟨row11264 h.agree (rest t A B), row11272 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11382 h.agree (rest t A B), row11390 h.agree (rest t A B)⟩, ⟨row11393 h.agree (rest t A B), row11399 h.agree (rest t A B)⟩⟩, ⟨⟨row11400 h.agree (rest t A B), row11485 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11486 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12344 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12345 h.agree (rest t A B), row12347 h.agree (rest t A B)⟩, ⟨row12348 h.agree (rest t A B), row12442 h.agree (rest t A B)⟩⟩, ⟨⟨row12443 h.agree (rest t A B), row12444 h.agree (rest t A B)⟩, ⟨row12446 h.agree (rest t A B), row12448 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12547 h.agree (rest t A B), row12550 h.agree (rest t A B)⟩, ⟨row12553 h.agree (rest t A B), row12557 h.agree (rest t A B)⟩⟩, ⟨⟨row12560 h.agree (rest t A B), row12564 h.agree (rest t A B)⟩, ⟨row12707 h.agree (rest t A B), row12708 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12710 h.agree (rest t A B), row12720 h.agree (rest t A B)⟩, ⟨row12817 h.agree (rest t A B), row12854 h.agree (rest t A B)⟩⟩, ⟨⟨row12915 h.agree (rest t A B), row12918 h.agree (rest t A B)⟩, ⟨row12928 h.agree (rest t A B), row13031 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13088 h.agree (rest t A B), row13171 h.agree (rest t A B)⟩, ⟨row13176 h.agree (rest t A B), row13275 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13276 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13279 h.agree (rest t A B)⟩, ⟨row13280 h.agree (rest t A B), row13357 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13358 h.agree (rest t A B), row13360 h.agree (rest t A B)⟩, ⟨row13467 h.agree (rest t A B), row13468 h.agree (rest t A B)⟩⟩, ⟨⟨row13557 h.agree (rest t A B), row13558 h.agree (rest t A B)⟩, ⟨row13574 h.agree (rest t A B), row13659 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13660 h.agree (rest t A B), row13664 h.agree (rest t A B)⟩, ⟨row13766 h.agree (rest t A B), row13768 h.agree (rest t A B)⟩⟩, ⟨⟨row13773 h.agree (rest t A B), row13895 h.agree (rest t A B)⟩, ⟨row13908 h.agree (rest t A B), row13910 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14035 h.agree (rest t A B), row14046 h.agree (rest t A B)⟩, ⟨row14131 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14132 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row14989 h.agree (rest t A B), row14990 h.agree (rest t A B)⟩, ⟨row14993 h.agree (rest t A B), row15020 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15087 h.agree (rest t A B), row15093 h.agree (rest t A B)⟩, ⟨row15094 h.agree (rest t A B), row15111 h.agree (rest t A B)⟩⟩, ⟨⟨row15140 h.agree (rest t A B), row15193 h.agree (rest t A B)⟩, ⟨row15196 h.agree (rest t A B), row15197 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15199 h.agree (rest t A B), row15203 h.agree (rest t A B)⟩, ⟨row15205 h.agree (rest t A B), row15210 h.agree (rest t A B)⟩⟩, ⟨⟨row15215 h.agree (rest t A B), row15353 h.agree (rest t A B)⟩, ⟨row15355 h.agree (rest t A B), row15356 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15374 h.agree (rest t A B), row15377 h.agree (rest t A B)⟩, ⟨row15461 h.agree (rest t A B), row15463 h.agree (rest t A B)⟩⟩, ⟨⟨row15465 h.agree (rest t A B), row15469 h.agree (rest t A B)⟩, ⟨row15471 h.agree (rest t A B), row15477 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15481 h.agree (rest t A B), row15499 h.agree (rest t A B)⟩, ⟨row15500 h.agree (rest t A B), row15516 h.agree (rest t A B)⟩⟩, ⟨⟨row15561 h.agree (rest t A B), row15563 h.agree (rest t A B)⟩, ⟨row15564 h.agree (rest t A B), row15565 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15582 h.agree (rest t A B), row15669 h.agree (rest t A B)⟩, ⟨row15671 h.agree (rest t A B), row15675 h.agree (rest t A B)⟩⟩, ⟨⟨row15681 h.agree (rest t A B), row15691 h.agree (rest t A B)⟩, ⟨row15699 h.agree (rest t A B), row15731 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15733 h.agree (rest t A B), row15734 h.agree (rest t A B)⟩, ⟨row15815 h.agree (rest t A B), row15821 h.agree (rest t A B)⟩⟩, ⟨⟨row15822 h.agree (rest t A B), row15868 h.agree (rest t A B)⟩, ⟨row15921 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15922 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row15923 h.agree (rest t A B), row15925 h.agree (rest t A B)⟩, ⟨row15926 h.agree (rest t A B), row15929 h.agree (rest t A B)⟩⟩, ⟨⟨row15930 h.agree (rest t A B), row15953 h.agree (rest t A B)⟩, ⟨row16009 h.agree (rest t A B), row16011 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16012 h.agree (rest t A B), row16013 h.agree (rest t A B)⟩, ⟨row16015 h.agree (rest t A B), row16016 h.agree (rest t A B)⟩⟩, ⟨⟨row16037 h.agree (rest t A B), row16115 h.agree (rest t A B)⟩, ⟨row16116 h.agree (rest t A B), row16117 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16118 h.agree (rest t A B), row16119 h.agree (rest t A B)⟩, ⟨row16120 h.agree (rest t A B), row16122 h.agree (rest t A B)⟩⟩, ⟨⟨row16221 h.agree (rest t A B), row16222 h.agree (rest t A B)⟩, ⟨row16223 h.agree (rest t A B), row16224 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16225 h.agree (rest t A B), row16226 h.agree (rest t A B)⟩, ⟨row16228 h.agree (rest t A B), row16327 h.agree (rest t A B)⟩⟩, ⟨⟨row16330 h.agree (rest t A B), row16331 h.agree (rest t A B)⟩, ⟨row16333 h.agree (rest t A B), row16335 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16345 h.agree (rest t A B), row16349 h.agree (rest t A B)⟩, ⟨row16366 h.agree (rest t A B), row16443 h.agree (rest t A B)⟩⟩, ⟨⟨row16447 h.agree (rest t A B), row16450 h.agree (rest t A B)⟩, ⟨row16453 h.agree (rest t A B), row16459 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16460 h.agree (rest t A B), row16465 h.agree (rest t A B)⟩, ⟨row16469 h.agree (rest t A B), row16473 h.agree (rest t A B)⟩⟩, ⟨⟨row16563 h.agree (rest t A B), row16564 h.agree (rest t A B)⟩, ⟨row16568 h.agree (rest t A B), row16569 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16570 h.agree (rest t A B), row16571 h.agree (rest t A B)⟩, ⟨row16574 h.agree (rest t A B), row16575 h.agree (rest t A B)⟩⟩, ⟨⟨row16589 h.agree (rest t A B), row16596 h.agree (rest t A B)⟩, ⟨row16683 h.agree (rest t A B), row16684 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16685 h.agree (rest t A B), row16686 h.agree (rest t A B)⟩, ⟨row16690 h.agree (rest t A B), row16695 h.agree (rest t A B)⟩⟩, ⟨⟨row16696 h.agree (rest t A B), row16698 h.agree (rest t A B)⟩, ⟨row16699 h.agree (rest t A B), row16703 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16713 h.agree (rest t A B), row16741 h.agree (rest t A B)⟩, ⟨row16799 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16800 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row22584 h.agree (rest t A B), row22591 h.agree (rest t A B)⟩, ⟨row22666 h.agree (rest t A B), row22679 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22752 h.agree (rest t A B), row22771 h.agree (rest t A B)⟩, ⟨row22874 h.agree (rest t A B), row22875 h.agree (rest t A B)⟩⟩, ⟨⟨row23006 h.agree (rest t A B), row23015 h.agree (rest t A B)⟩, ⟨row23112 h.agree (rest t A B), row23117 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23224 h.agree (rest t A B), row23226 h.agree (rest t A B)⟩, ⟨row23228 h.agree (rest t A B), row23231 h.agree (rest t A B)⟩⟩, ⟨⟨row23330 h.agree (rest t A B), row23351 h.agree (rest t A B)⟩, ⟨row23392 h.agree (rest t A B), row23467 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row23468 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23482 h.agree (rest t A B)⟩, ⟨row23564 h.agree (rest t A B), row23642 h.agree (rest t A B)⟩⟩, ⟨⟨row23754 h.agree (rest t A B), row23904 h.agree (rest t A B)⟩, ⟨row24010 h.agree (rest t A B), row24132 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24290 h.agree (rest t A B), row24366 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24367 h.agree (rest t A B), row24369 h.agree (rest t A B)⟩⟩, ⟨⟨row24427 h.agree (rest t A B), row24428 h.agree (rest t A B)⟩, ⟨row24477 h.agree (rest t A B), row24478 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24513 h.agree (rest t A B), row24589 h.agree (rest t A B)⟩, ⟨row24603 h.agree (rest t A B), row24604 h.agree (rest t A B)⟩⟩, ⟨⟨row24684 h.agree (rest t A B), row24687 h.agree (rest t A B)⟩, ⟨row24689 h.agree (rest t A B), row24693 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24711 h.agree (rest t A B), row24799 h.agree (rest t A B)⟩, ⟨row24802 h.agree (rest t A B), row24817 h.agree (rest t A B)⟩⟩, ⟨⟨row24919 h.agree (rest t A B), row24920 h.agree (rest t A B)⟩, ⟨row24925 h.agree (rest t A B), row25035 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25045 h.agree (rest t A B), row25048 h.agree (rest t A B)⟩, ⟨row25121 h.agree (rest t A B), row25127 h.agree (rest t A B)⟩⟩, ⟨⟨row25159 h.agree (rest t A B), row25160 h.agree (rest t A B)⟩, ⟨row25231 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row25232 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c25233 h, c25249 h⟩, ⟨c25252, c25253⟩⟩, ⟨⟨c25256, c25257⟩, ⟨c25264 h, c25265 h⟩⟩⟩, ⟨⟨⟨c25266, c25270⟩, ⟨c25271, c25272⟩⟩, ⟨⟨c25280 h, c25283⟩, ⟨c25284, c25287⟩⟩⟩⟩, ⟨⟨⟨⟨c25288, c25295 h⟩, ⟨c25296 h, c25299⟩⟩, ⟨⟨c25300, c25303⟩, ⟨c25304, c25311 h⟩⟩⟩, ⟨⟨⟨c25312, c25313⟩, ⟨c25314, c25317⟩⟩, ⟨⟨c25321, c25323⟩, ⟨c25325, c25326 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25327 h, c25330⟩, ⟨c25331, c25334⟩⟩, ⟨⟨c25335, c25342 h⟩, ⟨c25348, c25357 h⟩⟩⟩, ⟨⟨⟨c25359 h, c25361 h⟩, ⟨c25377 h, c25381⟩⟩, ⟨⟨c25385, c25392 h⟩, ⟨c25393 h, c25394⟩⟩⟩⟩, ⟨⟨⟨⟨c25395, c25396⟩, ⟨c25399, c25400⟩⟩, ⟨⟨c25408 h, c25409⟩, ⟨c25412, c25416⟩⟩⟩, ⟨⟨⟨c25423 h, c25425 h⟩, ⟨c25427 h, c25429 h⟩⟩, ⟨⟨c25431 h, c25432 h⟩, ⟨c25435, c25439⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c25447 h, c25451⟩, ⟨c25457, c25458 h⟩⟩, ⟨⟨c25459, c25460 h⟩, ⟨c25461, c25462 h⟩⟩⟩, ⟨⟨⟨c25463 h, c25465⟩, ⟨c25466, c25469⟩⟩, ⟨⟨c25470, c25478 h⟩, ⟨c25482, c25486⟩⟩⟩⟩, ⟨⟨⟨⟨c25493 h, c25495 h⟩, ⟨c25499 h, c25503 h⟩⟩, ⟨⟨c25504 h, c25552⟩, ⟨c25556 h, c25559 h⟩⟩⟩, ⟨⟨⟨c25585, c25593⟩, ⟨c25596 h, c25599⟩⟩, ⟨⟨c25600, c25602⟩, ⟨c25604, c25605⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25607 h, c25608 h⟩, ⟨c25609 h, c25610⟩⟩, ⟨⟨c25611, c25613⟩, ⟨c25615, c25616⟩⟩⟩, ⟨⟨⟨c25618 h, c25619 h⟩, ⟨c25620 h, c25621⟩⟩, ⟨⟨c25652, c25660⟩, ⟨c25665 h, c25715⟩⟩⟩⟩, ⟨⟨⟨⟨c25716, c25720⟩, ⟨c25721, c25723 h⟩⟩, ⟨⟨c25724 h, c25725 h⟩, ⟨c25726, c25727⟩⟩⟩, ⟨⟨⟨c25729, c25731⟩, ⟨c25732, c25734 h⟩⟩, ⟨⟨c25735 h, c25736 h⟩, ⟨c25737, c25738⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c25739, c25740⟩, ⟨c25742, c25745 h⟩⟩, ⟨⟨c25746 h, c25747 h⟩, ⟨c25748, c25749⟩⟩⟩, ⟨⟨⟨c25750, c25751⟩, ⟨c25753, c25756 h⟩⟩, ⟨⟨c25757 h, c25758 h⟩, ⟨c25807, c25809⟩⟩⟩⟩, ⟨⟨⟨⟨c25814, c25843⟩, ⟨c25845, c25851 h⟩⟩, ⟨⟨c25853, c25854⟩, ⟨c25855, c25856⟩⟩⟩, ⟨⟨⟨c25857, c25858⟩, ⟨c25861 h, c25862 h⟩⟩, ⟨⟨c25863 h, c25864⟩, ⟨c25865, c25866⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c25867, c25869⟩, ⟨c25872 h, c25873 h⟩⟩, ⟨⟨c25874 h, c25923⟩, ⟨c25925, c25928⟩⟩⟩, ⟨⟨⟨c25930, c25931⟩, ⟨c25933, c25937 h⟩⟩, ⟨⟨c25940 h, c25941⟩, ⟨c25942, c25944⟩⟩⟩⟩, ⟨⟨⟨⟨c25945, c25946⟩, ⟨c25948, c25949⟩⟩, ⟨⟨c25950, c25951⟩, ⟨c25952, c25953⟩⟩⟩, ⟨⟨⟨c25954, c25955⟩, ⟨c25957, c25958⟩⟩, ⟨⟨c25959, c25961⟩, ⟨c25963, c25967 h⟩⟩⟩⟩⟩⟩, c25968 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39856
