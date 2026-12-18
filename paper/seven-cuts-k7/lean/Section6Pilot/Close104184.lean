import Section6Pilot.Attach104184
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104184
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104184 Attach104184 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 607 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 608 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3
  | 609 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5
  | 610 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 611 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4
  | 612 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6
  | 613 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 614 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3
  | 615 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5
  | 616 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 617 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4
  | 618 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6
  | 619 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 622 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 625 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 628 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 629 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4
  | 630 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5
  | 640 => endFull t B A {0,1,2} {3,5,6} 4 3
  | 641 => endC1 t A {0,1,2} {3,5,6} 4 3
  | 642 => endC2 t B A {0,1,2} {3,5,6} 4 3 0
  | 643 => endC2 t B A {0,1,2} {3,5,6} 4 3 1
  | 644 => endC2 t B A {0,1,2} {3,5,6} 4 3 2
  | 645 => False
  | 646 => endC3b t B A {0,1,2} {3,5,6} 4 3
  | 647 => ordFull t B {0,1,2} {3,5,6} 4 5
  | 648 => ordFull t B {0,1,2} {3,5,6} 4 6
  | 649 => ordFull t A {3,5,6} {0,1,2} 4 2
  | 650 => ordFull t B {3,5,6} {0,1,2} 4 2
  | 660 => endFull t B A {0,1,2} {4,5,6} 3 4
  | 667 => ordFull t B {0,1,2} {4,5,6} 3 5
  | 668 => ordFull t B {0,1,2} {4,5,6} 3 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104184.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104184.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104184.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104184.val Selector.valuation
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

private theorem aux607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 607 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 607 (by decide)]
  rfl

private theorem aux608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 608 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 608 (by decide)]
  rfl

private theorem aux609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 609 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 609 (by decide)]
  rfl

private theorem aux610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 610 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 610 (by decide)]
  rfl

private theorem aux611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 611 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 611 (by decide)]
  rfl

private theorem aux612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 612 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 612 (by decide)]
  rfl

private theorem aux613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 613 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 613 (by decide)]
  rfl

private theorem aux614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 614 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 614 (by decide)]
  rfl

private theorem aux615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 615 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 615 (by decide)]
  rfl

private theorem aux616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 616 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 616 (by decide)]
  rfl

private theorem aux617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 617 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 617 (by decide)]
  rfl

private theorem aux618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 618 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 618 (by decide)]
  rfl

private theorem aux619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 619 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 619 (by decide)]
  rfl

private theorem aux622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 622 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 622 (by decide)]
  rfl

private theorem aux625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 625 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 625 (by decide)]
  rfl

private theorem aux628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 628 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 628 (by decide)]
  rfl

private theorem aux629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 629 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 629 (by decide)]
  rfl

private theorem aux630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 630 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 630 (by decide)]
  rfl

private theorem aux640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 640 ↔ endFull t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 640 (by decide)]
  rfl

private theorem aux641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 641 ↔ endC1 t A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 641 (by decide)]
  rfl

private theorem aux642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 642 ↔ endC2 t B A {0,1,2} {3,5,6} 4 3 0 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 642 (by decide)]
  rfl

private theorem aux643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 643 ↔ endC2 t B A {0,1,2} {3,5,6} 4 3 1 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 643 (by decide)]
  rfl

private theorem aux644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 644 ↔ endC2 t B A {0,1,2} {3,5,6} 4 3 2 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 644 (by decide)]
  rfl

private theorem aux645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 645 ↔ False := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 645 (by decide)]
  rfl

private theorem aux646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 646 ↔ endC3b t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 646 (by decide)]
  rfl

private theorem aux647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 647 ↔ ordFull t B {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 647 (by decide)]
  rfl

private theorem aux648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 648 ↔ ordFull t B {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 648 (by decide)]
  rfl

private theorem aux649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 649 ↔ ordFull t A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 649 (by decide)]
  rfl

private theorem aux650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 650 ↔ ordFull t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 650 (by decide)]
  rfl

private theorem aux660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 660 ↔ endFull t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 660 (by decide)]
  rfl

private theorem aux667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 667 ↔ ordFull t B {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 667 (by decide)]
  rfl

private theorem aux668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 668 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach104184.val Selector.valuation
  rw [Membership.selector 668 (by decide)]
  rfl

private theorem c18421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 607 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux607.mpr h3)

private theorem c18423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 607 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux607.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 607 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux607.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 607 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux607.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 608 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux608.mp p).1)

private theorem c18433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 608 → ¬ v t A B 80 → ¬ v t A B 83 → ¬ v t A B 86 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 72) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [80, 83, 86] (by decide +kernel) (aux608.mp p).2

private theorem c18434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 609 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux609.mp p).1)

private theorem c18435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 609 → ¬ v t A B 80 → ¬ v t A B 84 → ¬ v t A B 88 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [80, 84, 88] (by decide +kernel) (aux609.mp p).2

private theorem c18436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 607 → ¬ v t A B 608 → ¬ v t A B 609 → ¬ v t A B 80 → False := by
  intro p n0 n1 nb
  rcases (aux607.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux608.mpr hp)
  · exact n1 (aux609.mpr hq)

private theorem c18437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 610 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux610.mpr h3)

private theorem c18441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux610.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux610.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 611 → ¬ v t A B 83 → ¬ v t A B 84 → ¬ v t A B 85 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 48) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [83, 84, 85] (by decide +kernel) (aux611.mp p).2

private theorem c18450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 612 → ¬ v t A B 80 → ¬ v t A B 84 → ¬ v t A B 88 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [80, 84, 88] (by decide +kernel) (aux612.mp p).2

private theorem c18451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 611 → ¬ v t A B 612 → ¬ v t A B 84 → False := by
  intro p n0 n1 nb
  rcases (aux610.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux611.mpr hp)
  · exact n1 (aux612.mpr hq)

private theorem c18452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 81 → ¬ v t A B 87 → ¬ v t A B 82 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 81 → ¬ v t A B 87 → ¬ v t A B 80 → ¬ v t A B 613 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux613.mpr h3)

private theorem c18454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 613 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux613.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 614 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 7 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 72) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 4, 7] (by decide +kernel) (aux614.mp p).2

private theorem c18466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 615 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux615.mp p).2

private theorem c18467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 613 → ¬ v t A B 614 → ¬ v t A B 615 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux613.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux614.mpr hp)
  · exact n1 (aux615.mpr hq)

private theorem c18468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 81 → ¬ v t A B 82 → ¬ v t A B 84 → ¬ v t A B 616 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux616.mpr h3)

private theorem c18469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c18474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 617 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux617.mp p).1)

private theorem c18479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 617 → ¬ v t A B 4 → ¬ v t A B 5 → ¬ v t A B 6 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 48) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [4, 5, 6] (by decide +kernel) (aux617.mp p).2

private theorem c18480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux618.mp p).1)

private theorem c18481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 618 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux618.mp p).2

private theorem c18482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 617 → ¬ v t A B 618 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux616.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux617.mpr hp)
  · exact n1 (aux618.mpr hq)

private theorem c18483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 619 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux619.mpr h3)

private theorem c18486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 619 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux619.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 619 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux619.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 622 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux622.mpr h3)

private theorem c18501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 622 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux622.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 622 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux622.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 622 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux622.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 622 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux622.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 83 → ¬ v t A B 85 → ¬ v t A B 86 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 83 → ¬ v t A B 85 → ¬ v t A B 80 → ¬ v t A B 625 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux625.mpr h3)

private theorem c18517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux625.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux625.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 83 → ¬ v t A B 86 → ¬ v t A B 84 → ¬ v t A B 628 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux628.mpr h3)

private theorem c18531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 628 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux628.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 628 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux628.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 628 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux628.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 629 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,5,3,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux629.mp p).1)

private theorem c18542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.armFace ⟨4,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux630.mp p).1)

private theorem c18544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 628 → ¬ v t A B 629 → ¬ v t A B 630 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux628.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux629.mpr hp)
  · exact n1 (aux630.mpr hq)

private theorem c18546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 11 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,1⟩) h (by decide) (by decide) ((litPat false 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 90 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,1⟩) h.flip (by decide) (by decide) ((litPat true 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 12 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((litPat false 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 91 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat true 18 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((litPat true 11 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 640 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := (aux640.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 641 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := aux641.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({3,5,6} : Finset V).erase 3) = {4,5,6} by decide] at mem
  exact deny ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 642 → ¬ v t A B 5 → ¬ v t A B 48 → False := by
  intro p
  have hw := (aux642.mp p).2.2
  rw [show insert (4 : V) (({3,5,6} : Finset V).erase 3) = Joint.decode 112 by decide,
      show ({0,1,2} : Finset V).erase 0 = Joint.decode 6 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 6 8)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 48] (by decide +kernel) hw

private theorem c18614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 643 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := (aux643.mp p).2.1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 644 → ¬ v t A B 5 → ¬ v t A B 24 → False := by
  intro p
  have hw := (aux644.mp p).2.2
  rw [show insert (4 : V) (({3,5,6} : Finset V).erase 3) = Joint.decode 112 by decide,
      show ({0,1,2} : Finset V).erase 2 = Joint.decode 3 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 112 3 8)
    (fun q => Joint.decode 112 ∈ q ∧ (∃ s ∈ q, Joint.decode 3 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 112).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [5, 24] (by decide +kernel) hw

private theorem c18622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 113 → False := by
  intro p; exact (aux645.mp p).elim

private theorem c18629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 646 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux646.mp p).1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 640 → ¬ v t A B 641 → ¬ v t A B 642 → ¬ v t A B 643 → ¬ v t A B 644 → ¬ v t A B 645 → ¬ v t A B 646 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux640.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux641.mpr h1)
  · have hcases : ∀ d ∈ ({0,1,2} : Finset V), d = 0 ∨ d = 1 ∨ d = 2 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux642.mpr h2)
    · exact n2b (aux643.mpr h2)
    · exact n2c (aux644.mpr h2)
  · exact n3b (aux646.mpr h3)

private theorem c18639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux647.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := ((aux648.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 80 → ¬ v t A B 640 → ¬ v t A B 647 → ¬ v t A B 648 → ¬ v t A B 88 → False := by
  intro p na640 na647 na648 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104184 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 104184 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na640 (aux640.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104184 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na647 (aux647.mpr hand)
    · exact na648 (aux648.mpr hand)

private theorem c18655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux649.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux649.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux649.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux649.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 1 → ¬ v t A B 649 → ¬ v t A B 44 → False := by
  intro p na649 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na649 (aux649.mpr hand)

private theorem c18664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 1 → ¬ v t A B 649 → ¬ v t A B 34 → False := by
  intro p na649 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na649 (aux649.mpr hand)

private theorem c18665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 1 → ¬ v t A B 649 → ¬ v t A B 19 → False := by
  intro p na649 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na649 (aux649.mpr hand)

private theorem c18666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := (aux650.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := ((aux650.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux650.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 80 → ¬ v t A B 650 → ¬ v t A B 123 → False := by
  intro p na650 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na650 (aux650.mpr hand)

private theorem c18675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 80 → ¬ v t A B 650 → ¬ v t A B 113 → False := by
  intro p na650 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na650 (aux650.mpr hand)

private theorem c18676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 80 → ¬ v t A B 650 → ¬ v t A B 98 → False := by
  intro p na650 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na650 (aux650.mpr hand)

private theorem c18724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := (aux660.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 667 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := ((aux667.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 667 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := ((aux667.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 667 → ¬ v t A B 103 → False := by
  intro p deny
  have mem := ((aux667.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 668 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := ((aux668.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 668 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := ((aux668.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 668 → ¬ v t A B 103 → False := by
  intro p deny
  have mem := ((aux668.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c18768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 84 → ¬ v t A B 660 → ¬ v t A B 667 → ¬ v t A B 668 → ¬ v t A B 88 → False := by
  intro p na660 na667 na668 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104184 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104184 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na660 (aux660.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104184 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na667 (aux667.mpr hand)
    · exact na668 (aux668.mpr hand)

private theorem c18771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 5 → ¬ v t A B 48 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true) j hj)

private theorem c18772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 5 → ¬ v t A B 38 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true) j hj)

private theorem c18773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 5 → ¬ v t A B 24 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true) j hj)

private theorem c18774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 84 → ¬ v t A B 127 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true) j hj)

private theorem c18775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 84 → ¬ v t A B 117 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true) j hj)

private theorem c18776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104184) : v t A B 84 → ¬ v t A B 103 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104184 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104184 3 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104184 i j = true) : False := by
  have agree : Realizes G t 104184 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104184 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104184.unsat (v t A B) (show R104184.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 5 (by decide), no 6 (by decide)⟩, ⟨no 7 (by decide), no 8 (by decide)⟩⟩⟩, ⟨⟨⟨no 13 (by decide), no 18 (by decide)⟩, ⟨no 19 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 27 (by decide), no 33 (by decide)⟩, ⟨no 36 (by decide), no 37 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 38 (by decide), no 41 (by decide)⟩, ⟨no 43 (by decide), no 44 (by decide)⟩⟩, ⟨⟨no 45 (by decide), no 46 (by decide)⟩, ⟨no 47 (by decide), no 48 (by decide)⟩⟩⟩, ⟨⟨⟨no 49 (by decide), no 50 (by decide)⟩, ⟨no 51 (by decide), no 53 (by decide)⟩⟩, ⟨⟨no 56 (by decide), no 59 (by decide)⟩, ⟨no 63 (by decide), row379 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row381 h.agree (rest t A B), row382 h.agree (rest t A B)⟩, ⟨row383 h.agree (rest t A B), row386 h.agree (rest t A B)⟩⟩, ⟨⟨row449 h.agree (rest t A B), row450 h.agree (rest t A B)⟩, ⟨row451 h.agree (rest t A B), row452 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row453 h.agree (rest t A B), row454 h.agree (rest t A B)⟩, ⟨row471 h.agree (rest t A B), row521 h.agree (rest t A B)⟩⟩, ⟨⟨row522 h.agree (rest t A B), row523 h.agree (rest t A B)⟩, ⟨row524 h.agree (rest t A B), row525 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row527 h.agree (rest t A B), row528 h.agree (rest t A B)⟩, ⟨row539 h.agree (rest t A B), row609 h.agree (rest t A B)⟩⟩, ⟨⟨row610 h.agree (rest t A B), row612 h.agree (rest t A B)⟩, ⟨row643 h.agree (rest t A B), row648 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row692 h.agree (rest t A B), row694 h.agree (rest t A B)⟩, ⟨row701 h.agree (rest t A B), row707 h.agree (rest t A B)⟩⟩, ⟨⟨row708 h.agree (rest t A B), row713 h.agree (rest t A B)⟩, ⟨row825 h.agree (rest t A B), row826 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row827 h.agree (rest t A B), row828 h.agree (rest t A B)⟩, ⟨row829 h.agree (rest t A B), row831 h.agree (rest t A B)⟩⟩, ⟨⟨row832 h.agree (rest t A B), row869 h.agree (rest t A B)⟩, ⟨row909 h.agree (rest t A B), row910 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row911 h.agree (rest t A B), row912 h.agree (rest t A B)⟩, ⟨row915 h.agree (rest t A B), row916 h.agree (rest t A B)⟩⟩, ⟨⟨row925 h.agree (rest t A B), row1003 h.agree (rest t A B)⟩, ⟨row1004 h.agree (rest t A B), row1011 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1014 h.agree (rest t A B), row1061 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1062 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1063 h.agree (rest t A B)⟩⟩, ⟨⟨row1064 h.agree (rest t A B), row1065 h.agree (rest t A B)⟩, ⟨row1066 h.agree (rest t A B), row1067 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1068 h.agree (rest t A B), row1072 h.agree (rest t A B)⟩, ⟨row1073 h.agree (rest t A B), row1075 h.agree (rest t A B)⟩⟩, ⟨⟨row1145 h.agree (rest t A B), row1146 h.agree (rest t A B)⟩, ⟨row1147 h.agree (rest t A B), row1148 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1149 h.agree (rest t A B), row1150 h.agree (rest t A B)⟩, ⟨row1223 h.agree (rest t A B), row1224 h.agree (rest t A B)⟩⟩, ⟨⟨row1227 h.agree (rest t A B), row1228 h.agree (rest t A B)⟩, ⟨row1293 h.agree (rest t A B), row1294 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1295 h.agree (rest t A B), row1296 h.agree (rest t A B)⟩, ⟨row1311 h.agree (rest t A B), row1312 h.agree (rest t A B)⟩⟩, ⟨⟨row1369 h.agree (rest t A B), row1370 h.agree (rest t A B)⟩, ⟨row1372 h.agree (rest t A B), row1376 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1377 h.agree (rest t A B), row1379 h.agree (rest t A B)⟩, ⟨row1383 h.agree (rest t A B), row1384 h.agree (rest t A B)⟩⟩, ⟨⟨row1385 h.agree (rest t A B), row1391 h.agree (rest t A B)⟩, ⟨row1397 h.agree (rest t A B), row1491 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1492 h.agree (rest t A B), row1497 h.agree (rest t A B)⟩, ⟨row1498 h.agree (rest t A B), row1569 h.agree (rest t A B)⟩⟩, ⟨⟨row1570 h.agree (rest t A B), row1571 h.agree (rest t A B)⟩, ⟨row1572 h.agree (rest t A B), row1575 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1576 h.agree (rest t A B), row1595 h.agree (rest t A B)⟩, ⟨row1596 h.agree (rest t A B), row1675 h.agree (rest t A B)⟩⟩, ⟨⟨row1676 h.agree (rest t A B), row1697 h.agree (rest t A B)⟩, ⟨row1698 h.agree (rest t A B), row1739 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1740 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2386 h.agree (rest t A B)⟩, ⟨row2388 h.agree (rest t A B), row2414 h.agree (rest t A B)⟩⟩, ⟨⟨row2462 h.agree (rest t A B), row2492 h.agree (rest t A B)⟩, ⟨row2536 h.agree (rest t A B), row2550 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2628 h.agree (rest t A B), row2634 h.agree (rest t A B)⟩, ⟨row2696 h.agree (rest t A B), row2700 h.agree (rest t A B)⟩⟩, ⟨⟨row2778 h.agree (rest t A B), row2782 h.agree (rest t A B)⟩, ⟨row2872 h.agree (rest t A B), row2894 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2994 h.agree (rest t A B), row3000 h.agree (rest t A B)⟩, ⟨row3082 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3083 h.agree (rest t A B)⟩⟩, ⟨⟨row3149 h.agree (rest t A B), row3233 h.agree (rest t A B)⟩, ⟨row3311 h.agree (rest t A B), row3387 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3467 h.agree (rest t A B), row3557 h.agree (rest t A B)⟩, ⟨row3677 h.agree (rest t A B), row3755 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4403 h.agree (rest t A B), row4404 h.agree (rest t A B)⟩, ⟨row4471 h.agree (rest t A B), row4472 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4484 h.agree (rest t A B), row4571 h.agree (rest t A B)⟩, ⟨row4572 h.agree (rest t A B), row4639 h.agree (rest t A B)⟩⟩, ⟨⟨row4640 h.agree (rest t A B), row4660 h.agree (rest t A B)⟩, ⟨row4704 h.agree (rest t A B), row4705 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4706 h.agree (rest t A B), row4708 h.agree (rest t A B)⟩, ⟨row4712 h.agree (rest t A B), row4783 h.agree (rest t A B)⟩⟩, ⟨⟨row4784 h.agree (rest t A B), row4830 h.agree (rest t A B)⟩, ⟨row4873 h.agree (rest t A B), row4880 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4882 h.agree (rest t A B), row4890 h.agree (rest t A B)⟩, ⟨row4981 h.agree (rest t A B), row4982 h.agree (rest t A B)⟩⟩, ⟨⟨row4986 h.agree (rest t A B), row5030 h.agree (rest t A B)⟩, ⟨row5073 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5074 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5076 h.agree (rest t A B), row5136 h.agree (rest t A B)⟩, ⟨row5138 h.agree (rest t A B), row5214 h.agree (rest t A B)⟩⟩, ⟨⟨row5282 h.agree (rest t A B), row5378 h.agree (rest t A B)⟩, ⟨row5382 h.agree (rest t A B), row5454 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5550 h.agree (rest t A B), row5554 h.agree (rest t A B)⟩, ⟨row5640 h.agree (rest t A B), row5724 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row5726 h.agree (rest t A B), row5786 h.agree (rest t A B)⟩, ⟨row5788 h.agree (rest t A B), row5792 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5868 h.agree (rest t A B), row5930 h.agree (rest t A B)⟩, ⟨row5932 h.agree (rest t A B), row5936 h.agree (rest t A B)⟩⟩, ⟨⟨row6026 h.agree (rest t A B), row6028 h.agree (rest t A B)⟩, ⟨row6034 h.agree (rest t A B), row6094 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6156 h.agree (rest t A B), row6162 h.agree (rest t A B)⟩, ⟨row6172 h.agree (rest t A B), row6180 h.agree (rest t A B)⟩⟩, ⟨⟨row6260 h.agree (rest t A B), row6262 h.agree (rest t A B)⟩, ⟨row6340 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6343 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6344 h.agree (rest t A B), row6345 h.agree (rest t A B)⟩, ⟨row6346 h.agree (rest t A B), row6355 h.agree (rest t A B)⟩⟩, ⟨⟨row6409 h.agree (rest t A B), row6410 h.agree (rest t A B)⟩, ⟨row6411 h.agree (rest t A B), row6412 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6424 h.agree (rest t A B), row6493 h.agree (rest t A B)⟩, ⟨row6495 h.agree (rest t A B), row6496 h.agree (rest t A B)⟩⟩, ⟨⟨row6565 h.agree (rest t A B), row6566 h.agree (rest t A B)⟩, ⟨row6567 h.agree (rest t A B), row6572 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6639 h.agree (rest t A B), row6640 h.agree (rest t A B)⟩, ⟨row6641 h.agree (rest t A B), row6642 h.agree (rest t A B)⟩⟩, ⟨⟨row6651 h.agree (rest t A B), row6652 h.agree (rest t A B)⟩, ⟨row6719 h.agree (rest t A B), row6731 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6732 h.agree (rest t A B), row6733 h.agree (rest t A B)⟩, ⟨row6734 h.agree (rest t A B), row6737 h.agree (rest t A B)⟩⟩, ⟨⟨row6738 h.agree (rest t A B), row6821 h.agree (rest t A B)⟩, ⟨row6822 h.agree (rest t A B), row6823 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row6826 h.agree (rest t A B), row6828 h.agree (rest t A B)⟩, ⟨row6833 h.agree (rest t A B), row6845 h.agree (rest t A B)⟩⟩, ⟨⟨row6899 h.agree (rest t A B), row6901 h.agree (rest t A B)⟩, ⟨row6902 h.agree (rest t A B), row6903 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6916 h.agree (rest t A B), row6924 h.agree (rest t A B)⟩, ⟨row6927 h.agree (rest t A B), row6928 h.agree (rest t A B)⟩⟩, ⟨⟨row7003 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7004 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7667 h.agree (rest t A B), row7668 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7729 h.agree (rest t A B), row7731 h.agree (rest t A B)⟩, ⟨row7735 h.agree (rest t A B), row7736 h.agree (rest t A B)⟩⟩, ⟨⟨row7835 h.agree (rest t A B), row7836 h.agree (rest t A B)⟩, ⟨row7909 h.agree (rest t A B), row7911 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7913 h.agree (rest t A B), row7914 h.agree (rest t A B)⟩, ⟨row7989 h.agree (rest t A B), row7990 h.agree (rest t A B)⟩⟩, ⟨⟨row7993 h.agree (rest t A B), row8001 h.agree (rest t A B)⟩, ⟨row8081 h.agree (rest t A B), row8082 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8115 h.agree (rest t A B), row8116 h.agree (rest t A B)⟩, ⟨row8161 h.agree (rest t A B), row8162 h.agree (rest t A B)⟩⟩, ⟨⟨row8164 h.agree (rest t A B), row8167 h.agree (rest t A B)⟩, ⟨row8169 h.agree (rest t A B), row8185 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8302 h.agree (rest t A B), row8303 h.agree (rest t A B)⟩, ⟨row8349 h.agree (rest t A B), row8350 h.agree (rest t A B)⟩⟩, ⟨⟨row8383 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8384 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8395 h.agree (rest t A B), row8396 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8449 h.agree (rest t A B), row8450 h.agree (rest t A B)⟩, ⟨row8563 h.agree (rest t A B), row8564 h.agree (rest t A B)⟩⟩, ⟨⟨row8615 h.agree (rest t A B), row8616 h.agree (rest t A B)⟩, ⟨row8699 h.agree (rest t A B), row8702 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8773 h.agree (rest t A B), row8774 h.agree (rest t A B)⟩, ⟨row8875 h.agree (rest t A B), row8882 h.agree (rest t A B)⟩⟩, ⟨⟨row8993 h.agree (rest t A B), row8994 h.agree (rest t A B)⟩, ⟨row9079 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9080 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9083 h.agree (rest t A B), row9084 h.agree (rest t A B)⟩, ⟨row9134 h.agree (rest t A B), row9135 h.agree (rest t A B)⟩⟩, ⟨⟨row9221 h.agree (rest t A B), row9222 h.agree (rest t A B)⟩, ⟨row9279 h.agree (rest t A B), row9280 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9358 h.agree (rest t A B), row9359 h.agree (rest t A B)⟩, ⟨row9423 h.agree (rest t A B), row9424 h.agree (rest t A B)⟩⟩, ⟨⟨row9518 h.agree (rest t A B), row9521 h.agree (rest t A B)⟩, ⟨row9639 h.agree (rest t A B), row9640 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9727 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9728 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9730 h.agree (rest t A B), row9733 h.agree (rest t A B)⟩⟩, ⟨⟨row9734 h.agree (rest t A B), row9740 h.agree (rest t A B)⟩, ⟨row9788 h.agree (rest t A B), row9791 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9877 h.agree (rest t A B), row9878 h.agree (rest t A B)⟩, ⟨row9880 h.agree (rest t A B), row9951 h.agree (rest t A B)⟩⟩, ⟨⟨row9958 h.agree (rest t A B), row10034 h.agree (rest t A B)⟩, ⟨row10035 h.agree (rest t A B), row10038 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10040 h.agree (rest t A B), row10120 h.agree (rest t A B)⟩, ⟨row10157 h.agree (rest t A B), row10202 h.agree (rest t A B)⟩⟩, ⟨⟨row10209 h.agree (rest t A B), row10220 h.agree (rest t A B)⟩, ⟨row10322 h.agree (rest t A B), row10357 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10395 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10396 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10398 h.agree (rest t A B), row10400 h.agree (rest t A B)⟩⟩, ⟨⟨row10411 h.agree (rest t A B), row10412 h.agree (rest t A B)⟩, ⟨row10467 h.agree (rest t A B), row10468 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10541 h.agree (rest t A B), row10542 h.agree (rest t A B)⟩, ⟨row10544 h.agree (rest t A B), row10603 h.agree (rest t A B)⟩⟩, ⟨⟨row10604 h.agree (rest t A B), row10700 h.agree (rest t A B)⟩, ⟨row10701 h.agree (rest t A B), row10779 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10780 h.agree (rest t A B), row10852 h.agree (rest t A B)⟩, ⟨row10869 h.agree (rest t A B), row10957 h.agree (rest t A B)⟩⟩, ⟨⟨row10972 h.agree (rest t A B), row11053 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11054 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11673 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row11674 h.agree (rest t A B), row11679 h.agree (rest t A B)⟩, ⟨row11680 h.agree (rest t A B), row11687 h.agree (rest t A B)⟩⟩, ⟨⟨row11751 h.agree (rest t A B), row11752 h.agree (rest t A B)⟩, ⟨row11755 h.agree (rest t A B), row11757 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11758 h.agree (rest t A B), row11765 h.agree (rest t A B)⟩, ⟨row11771 h.agree (rest t A B), row11849 h.agree (rest t A B)⟩⟩, ⟨⟨row11850 h.agree (rest t A B), row11853 h.agree (rest t A B)⟩, ⟨row11854 h.agree (rest t A B), row11855 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11927 h.agree (rest t A B), row11928 h.agree (rest t A B)⟩, ⟨row11931 h.agree (rest t A B), row11933 h.agree (rest t A B)⟩⟩, ⟨⟨row11934 h.agree (rest t A B), row12003 h.agree (rest t A B)⟩, ⟨row12004 h.agree (rest t A B), row12007 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12009 h.agree (rest t A B), row12077 h.agree (rest t A B)⟩, ⟨row12079 h.agree (rest t A B), row12085 h.agree (rest t A B)⟩⟩, ⟨⟨row12086 h.agree (rest t A B), row12087 h.agree (rest t A B)⟩, ⟨row12088 h.agree (rest t A B), row12089 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12174 h.agree (rest t A B), row12175 h.agree (rest t A B)⟩, ⟨row12176 h.agree (rest t A B), row12177 h.agree (rest t A B)⟩⟩, ⟨⟨row12179 h.agree (rest t A B), row12185 h.agree (rest t A B)⟩, ⟨row12240 h.agree (rest t A B), row12243 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12244 h.agree (rest t A B), row12246 h.agree (rest t A B)⟩, ⟨row12247 h.agree (rest t A B), row12255 h.agree (rest t A B)⟩⟩, ⟨⟨row12263 h.agree (rest t A B), row12267 h.agree (rest t A B)⟩, ⟨row12335 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12336 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row14060 h.agree (rest t A B), row14132 h.agree (rest t A B)⟩, ⟨row14200 h.agree (rest t A B), row14294 h.agree (rest t A B)⟩⟩, ⟨⟨row14358 h.agree (rest t A B), row14380 h.agree (rest t A B)⟩, ⟨row14452 h.agree (rest t A B), row14536 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14628 h.agree (rest t A B), row14724 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15983 h.agree (rest t A B), row15984 h.agree (rest t A B)⟩⟩, ⟨⟨row16041 h.agree (rest t A B), row16042 h.agree (rest t A B)⟩, ⟨row16117 h.agree (rest t A B), row16118 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16181 h.agree (rest t A B), row16184 h.agree (rest t A B)⟩, ⟨row16271 h.agree (rest t A B), row16272 h.agree (rest t A B)⟩⟩, ⟨⟨row16361 h.agree (rest t A B), row16362 h.agree (rest t A B)⟩, ⟨row16439 h.agree (rest t A B), row16440 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16537 h.agree (rest t A B), row16538 h.agree (rest t A B)⟩, ⟨row16607 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16608 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16609 h.agree (rest t A B), row16611 h.agree (rest t A B)⟩, ⟨row16669 h.agree (rest t A B), row16737 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16795 h.agree (rest t A B), row16869 h.agree (rest t A B)⟩, ⟨row16953 h.agree (rest t A B), row17045 h.agree (rest t A B)⟩⟩, ⟨⟨row17115 h.agree (rest t A B), row17205 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17791 h.agree (rest t A B), row17811 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17881 h.agree (rest t A B), row17889 h.agree (rest t A B)⟩, ⟨row17891 h.agree (rest t A B), row17969 h.agree (rest t A B)⟩⟩, ⟨⟨row17983 h.agree (rest t A B), row18041 h.agree (rest t A B)⟩, ⟨row18047 h.agree (rest t A B), row18133 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18137 h.agree (rest t A B), row18207 h.agree (rest t A B)⟩, ⟨row18227 h.agree (rest t A B), row18293 h.agree (rest t A B)⟩⟩, ⟨⟨row18355 h.agree (rest t A B), row18367 h.agree (rest t A B)⟩, ⟨row18419 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c18421 h⟩⟩⟩, ⟨⟨⟨c18422 h, c18423⟩, ⟨c18424, c18428⟩⟩, ⟨⟨c18432, c18433 h⟩, ⟨c18434, c18435 h⟩⟩⟩⟩, ⟨⟨⟨⟨c18436, c18437 h⟩, ⟨c18441, c18445⟩⟩, ⟨⟨c18448 h, c18450 h⟩, ⟨c18451, c18452 h⟩⟩⟩, ⟨⟨⟨c18453 h, c18454⟩, ⟨c18464 h, c18466 h⟩⟩, ⟨⟨c18467, c18468 h⟩, ⟨c18469, c18470⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c18472, c18473⟩, ⟨c18474, c18476⟩⟩, ⟨⟨c18478, c18479 h⟩, ⟨c18480, c18481 h⟩⟩⟩, ⟨⟨⟨c18482, c18483 h⟩, ⟨c18484 h, c18486⟩⟩, ⟨⟨c18490, c18499 h⟩, ⟨c18501, c18502⟩⟩⟩⟩, ⟨⟨⟨⟨c18505, c18506⟩, ⟨c18514 h, c18515 h⟩⟩, ⟨⟨c18517, c18521⟩, ⟨c18530 h, c18531⟩⟩⟩, ⟨⟨⟨c18532, c18536⟩, ⟨c18540, c18542⟩⟩, ⟨⟨c18544, c18546 h⟩, ⟨c18550 h, c18553 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c18555 h, c18608⟩, ⟨c18609, c18612 h⟩⟩, ⟨⟨c18614, c18618 h⟩, ⟨c18622, c18629⟩⟩⟩, ⟨⟨⟨c18635, c18639⟩, ⟨c18647, c18652 h⟩⟩, ⟨⟨c18655, c18656⟩, ⟨c18658, c18660⟩⟩⟩⟩, ⟨⟨⟨⟨c18663 h, c18664 h⟩, ⟨c18665 h, c18666⟩⟩, ⟨⟨c18667, c18669⟩, ⟨c18674 h, c18675 h⟩⟩⟩, ⟨⟨⟨c18676 h, c18724⟩, ⟨c18753, c18755⟩⟩, ⟨⟨c18757, c18761⟩, ⟨c18763, c18765⟩⟩⟩⟩⟩⟩, ⟨⟨⟨c18768 h, c18771 h⟩, ⟨c18772 h, c18773 h⟩⟩, ⟨⟨c18774 h, c18775 h⟩, c18776 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104184
