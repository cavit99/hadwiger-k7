import Section6Pilot.Attach106344
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch04
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106344
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106344 Attach106344 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 607 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 610 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 611 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4
  | 612 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6
  | 613 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 614 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3
  | 615 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5
  | 616 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 619 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 622 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 623 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4
  | 624 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5
  | 625 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 628 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 631 => endFull t A B {0,1,2} {3,5,6} 4 3
  | 638 => ordFull t A {0,1,2} {3,5,6} 4 5
  | 639 => ordFull t A {0,1,2} {3,5,6} 4 6
  | 640 => endFull t B A {0,1,2} {3,5,6} 4 3
  | 647 => ordFull t B {0,1,2} {3,5,6} 4 5
  | 648 => ordFull t B {0,1,2} {3,5,6} 4 6
  | 649 => ordFull t A {3,5,6} {0,1,2} 4 1
  | 650 => ordFull t B {3,5,6} {0,1,2} 4 1
  | 669 => ordFull t A {4,5,6} {0,1,2} 3 1
  | 670 => ordFull t B {4,5,6} {0,1,2} 3 1
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach106344.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach106344.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach106344.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach106344.val Selector.valuation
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
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 607 (by decide)]
  rfl

private theorem aux610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 610 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 610 (by decide)]
  rfl

private theorem aux611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 611 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 611 (by decide)]
  rfl

private theorem aux612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 612 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 612 (by decide)]
  rfl

private theorem aux613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 613 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 613 (by decide)]
  rfl

private theorem aux614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 614 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 614 (by decide)]
  rfl

private theorem aux615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 615 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 615 (by decide)]
  rfl

private theorem aux616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 616 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 616 (by decide)]
  rfl

private theorem aux619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 619 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 619 (by decide)]
  rfl

private theorem aux622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 622 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 622 (by decide)]
  rfl

private theorem aux623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 623 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 623 (by decide)]
  rfl

private theorem aux624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 624 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 624 (by decide)]
  rfl

private theorem aux625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 625 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 625 (by decide)]
  rfl

private theorem aux628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 628 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 628 (by decide)]
  rfl

private theorem aux631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 631 ↔ endFull t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 631 (by decide)]
  rfl

private theorem aux638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 638 ↔ ordFull t A {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 638 (by decide)]
  rfl

private theorem aux639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 639 ↔ ordFull t A {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 639 (by decide)]
  rfl

private theorem aux640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 640 ↔ endFull t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 640 (by decide)]
  rfl

private theorem aux647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 647 ↔ ordFull t B {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 647 (by decide)]
  rfl

private theorem aux648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 648 ↔ ordFull t B {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 648 (by decide)]
  rfl

private theorem aux649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 649 ↔ ordFull t A {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 649 (by decide)]
  rfl

private theorem aux650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 650 ↔ ordFull t B {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 650 (by decide)]
  rfl

private theorem aux669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 669 ↔ ordFull t A {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 669 (by decide)]
  rfl

private theorem aux670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 670 ↔ ordFull t B {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach106344.val Selector.valuation
  rw [Membership.selector 670 (by decide)]
  rfl

private theorem c19227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c19228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 607 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux607.mpr h3)

private theorem c19230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 607 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux607.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 607 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux607.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 610 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux610.mpr h3)

private theorem c19245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux610.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux610.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c19249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux610.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux610.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c19253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 611 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux611.mp p).1)

private theorem c19255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux612.mp p).1)

private theorem c19257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 611 → ¬ v t A B 612 → ¬ v t A B 84 → False := by
  intro p n0 n1 nb
  rcases (aux610.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux611.mpr hp)
  · exact n1 (aux612.mpr hq)

private theorem c19258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 81 → ¬ v t A B 87 → ¬ v t A B 82 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c19259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 81 → ¬ v t A B 87 → ¬ v t A B 80 → ¬ v t A B 613 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux613.mpr h3)

private theorem c19261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 613 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux613.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 613 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux613.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 614 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux614.mp p).1)

private theorem c19270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 614 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 7 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 72) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 4, 7] (by decide +kernel) (aux614.mp p).2

private theorem c19271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux615.mp p).1)

private theorem c19272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 615 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,5,4,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux615.mp p).2

private theorem c19273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 613 → ¬ v t A B 614 → ¬ v t A B 615 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux613.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux614.mpr hp)
  · exact n1 (aux615.mpr hq)

private theorem c19274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 81 → ¬ v t A B 82 → ¬ v t A B 84 → ¬ v t A B 616 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux616.mpr h3)

private theorem c19275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c19276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c19280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux616.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c19289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c19290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 619 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux619.mpr h3)

private theorem c19291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 619 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux619.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c19292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 619 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux619.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 619 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux619.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c19295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 619 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux619.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c19296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 619 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux619.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 619 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux619.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c19305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 622 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux622.mpr h3)

private theorem c19307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 622 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux622.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 622 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux622.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 623 → ¬ v t A B 81 → ¬ v t A B 84 → ¬ v t A B 87 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 80) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [81, 84, 87] (by decide +kernel) (aux623.mp p).2

private theorem c19318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 624 → ¬ v t A B 80 → ¬ v t A B 84 → ¬ v t A B 88 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [80, 84, 88] (by decide +kernel) (aux624.mp p).2

private theorem c19319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 622 → ¬ v t A B 623 → ¬ v t A B 624 → ¬ v t A B 84 → False := by
  intro p n0 n1 nb
  rcases (aux622.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux623.mpr hp)
  · exact n1 (aux624.mpr hq)

private theorem c19320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 83 → ¬ v t A B 85 → ¬ v t A B 86 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c19321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 83 → ¬ v t A B 85 → ¬ v t A B 80 → ¬ v t A B 625 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux625.mpr h3)

private theorem c19322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux625.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c19323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux625.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux625.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c19327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux625.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux625.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c19336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 83 → ¬ v t A B 86 → ¬ v t A B 84 → ¬ v t A B 628 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux628.mpr h3)

private theorem c19337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 628 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux628.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c19338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 628 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux628.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 628 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux628.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c19342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 628 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux628.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 24 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((litPat false 23 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c19353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 103 → ¬ v t A B 117 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((litPat true 23 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c19355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 29 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,2⟩) h (by decide) (by decide) ((litPat false 28 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c19357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 108 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,2⟩) h.flip (by decide) (by decide) ((litPat true 28 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c19360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 80 → ¬ v t A B 86 → ¬ v t A B 82 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c19362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 84 → ¬ v t A B 87 → ¬ v t A B 85 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c19363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 631 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux631.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 638 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux638.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux639.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 1 → ¬ v t A B 631 → ¬ v t A B 638 → ¬ v t A B 639 → ¬ v t A B 9 → False := by
  intro p na631 na638 na639 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106344 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106344 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na631 (aux631.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106344 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na638 (aux638.mpr hand)
    · exact na639 (aux639.mpr hand)

private theorem c19410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 640 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := (aux640.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 647 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux647.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 648 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux648.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 80 → ¬ v t A B 640 → ¬ v t A B 647 → ¬ v t A B 648 → ¬ v t A B 88 → False := by
  intro p na640 na647 na648 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106344 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106344 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na640 (aux640.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106344 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na647 (aux647.mpr hand)
    · exact na648 (aux648.mpr hand)

private theorem c19457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 34 → False := by
  intro p deny
  have mem := (aux649.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux649.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux649.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 649 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux649.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 1 → ¬ v t A B 649 → ¬ v t A B 44 → False := by
  intro p na649 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na649 (aux649.mpr hand)

private theorem c19466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 1 → ¬ v t A B 649 → ¬ v t A B 34 → False := by
  intro p na649 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na649 (aux649.mpr hand)

private theorem c19467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 1 → ¬ v t A B 649 → ¬ v t A B 12 → False := by
  intro p na649 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na649 (aux649.mpr hand)

private theorem c19468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 113 → False := by
  intro p deny
  have mem := (aux650.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := ((aux650.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux650.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 650 → ¬ v t A B 82 → False := by
  intro p deny
  have mem := ((aux650.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 80 → ¬ v t A B 650 → ¬ v t A B 123 → False := by
  intro p na650 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 43 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na650 (aux650.mpr hand)

private theorem c19477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 80 → ¬ v t A B 650 → ¬ v t A B 113 → False := by
  intro p na650 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na650 (aux650.mpr hand)

private theorem c19478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 80 → ¬ v t A B 650 → ¬ v t A B 91 → False := by
  intro p na650 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na650 (aux650.mpr hand)

private theorem c19573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := (aux669.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux669.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux669.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux669.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 5 → ¬ v t A B 669 → ¬ v t A B 48 → False := by
  intro p na669 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na669 (aux669.mpr hand)

private theorem c19582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 5 → ¬ v t A B 669 → ¬ v t A B 38 → False := by
  intro p na669 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na669 (aux669.mpr hand)

private theorem c19583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 5 → ¬ v t A B 669 → ¬ v t A B 17 → False := by
  intro p na669 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na669 (aux669.mpr hand)

private theorem c19584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := (aux670.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 88 → False := by
  intro p deny
  have mem := ((aux670.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux670.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux670.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {4,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 84 → ¬ v t A B 670 → ¬ v t A B 127 → False := by
  intro p na670 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 47 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na670 (aux670.mpr hand)

private theorem c19593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 84 → ¬ v t A B 670 → ¬ v t A B 117 → False := by
  intro p na670 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 37 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na670 (aux670.mpr hand)

private theorem c19594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106344) : v t A B 84 → ¬ v t A B 670 → ¬ v t A B 96 → False := by
  intro p na670 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106344 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106344 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na670 (aux670.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106344 i j = true) : False := by
  have agree : Realizes G t 106344 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106344 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R106344.unsat (v t A B) (show R106344.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 16 (by decide), no 19 (by decide)⟩, ⟨no 20 (by decide), no 33 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 37 (by decide), no 43 (by decide)⟩, ⟨no 44 (by decide), no 45 (by decide)⟩⟩, ⟨⟨no 46 (by decide), no 47 (by decide)⟩, ⟨no 48 (by decide), no 49 (by decide)⟩⟩⟩, ⟨⟨⟨no 50 (by decide), no 51 (by decide)⟩, ⟨row383 h.agree (rest t A B), row384 h.agree (rest t A B)⟩⟩, ⟨⟨row386 h.agree (rest t A B), row471 h.agree (rest t A B)⟩, ⟨row472 h.agree (rest t A B), row529 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row530 h.agree (rest t A B), row609 h.agree (rest t A B)⟩, ⟨row610 h.agree (rest t A B), row683 h.agree (rest t A B)⟩⟩, ⟨⟨row684 h.agree (rest t A B), row690 h.agree (rest t A B)⟩, ⟨row814 h.agree (rest t A B), row815 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row816 h.agree (rest t A B), row915 h.agree (rest t A B)⟩, ⟨row916 h.agree (rest t A B), row991 h.agree (rest t A B)⟩⟩, ⟨⟨row992 h.agree (rest t A B), row1053 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1054 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1055 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1056 h.agree (rest t A B), row1057 h.agree (rest t A B)⟩, ⟨row1058 h.agree (rest t A B), row1059 h.agree (rest t A B)⟩⟩, ⟨⟨row1143 h.agree (rest t A B), row1144 h.agree (rest t A B)⟩, ⟨row1201 h.agree (rest t A B), row1202 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1279 h.agree (rest t A B), row1280 h.agree (rest t A B)⟩, ⟨row1353 h.agree (rest t A B), row1354 h.agree (rest t A B)⟩⟩, ⟨⟨row1355 h.agree (rest t A B), row1356 h.agree (rest t A B)⟩, ⟨row1357 h.agree (rest t A B), row1361 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1371 h.agree (rest t A B), row1372 h.agree (rest t A B)⟩, ⟨row1373 h.agree (rest t A B), row1377 h.agree (rest t A B)⟩⟩, ⟨⟨row1485 h.agree (rest t A B), row1486 h.agree (rest t A B)⟩, ⟨row1585 h.agree (rest t A B), row1586 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1663 h.agree (rest t A B), row1664 h.agree (rest t A B)⟩, ⟨row1725 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1726 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2437 h.agree (rest t A B), row2503 h.agree (rest t A B)⟩, ⟨row2593 h.agree (rest t A B), row2653 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2757 h.agree (rest t A B), row2839 h.agree (rest t A B)⟩, ⟨row2933 h.agree (rest t A B), row3039 h.agree (rest t A B)⟩⟩, ⟨⟨row3133 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3143 h.agree (rest t A B)⟩, ⟨row3144 h.agree (rest t A B), row3205 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3237 h.agree (rest t A B), row3238 h.agree (rest t A B)⟩, ⟨row3310 h.agree (rest t A B), row3311 h.agree (rest t A B)⟩⟩, ⟨⟨row3312 h.agree (rest t A B), row3389 h.agree (rest t A B)⟩, ⟨row3409 h.agree (rest t A B), row3410 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3468 h.agree (rest t A B), row3475 h.agree (rest t A B)⟩, ⟨row3553 h.agree (rest t A B), row3573 h.agree (rest t A B)⟩⟩, ⟨⟨row3574 h.agree (rest t A B), row3636 h.agree (rest t A B)⟩, ⟨row3657 h.agree (rest t A B), row3778 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3779 h.agree (rest t A B), row3799 h.agree (rest t A B)⟩, ⟨row3800 h.agree (rest t A B), row3859 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3860 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3861 h.agree (rest t A B)⟩, ⟨row3862 h.agree (rest t A B), row3925 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3926 h.agree (rest t A B), row4019 h.agree (rest t A B)⟩, ⟨row4020 h.agree (rest t A B), row4081 h.agree (rest t A B)⟩⟩, ⟨⟨row4082 h.agree (rest t A B), row4159 h.agree (rest t A B)⟩, ⟨row4160 h.agree (rest t A B), row4225 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4226 h.agree (rest t A B), row4320 h.agree (rest t A B)⟩, ⟨row4339 h.agree (rest t A B), row4435 h.agree (rest t A B)⟩⟩, ⟨⟨row4436 h.agree (rest t A B), row4513 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4514 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4519 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row4520 h.agree (rest t A B), row4583 h.agree (rest t A B)⟩, ⟨row4584 h.agree (rest t A B), row4673 h.agree (rest t A B)⟩⟩, ⟨⟨row4675 h.agree (rest t A B), row4676 h.agree (rest t A B)⟩, ⟨row4735 h.agree (rest t A B), row4736 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4832 h.agree (rest t A B), row4835 h.agree (rest t A B)⟩, ⟨row4836 h.agree (rest t A B), row4921 h.agree (rest t A B)⟩⟩, ⟨⟨row4922 h.agree (rest t A B), row4993 h.agree (rest t A B)⟩, ⟨row4994 h.agree (rest t A B), row5011 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5015 h.agree (rest t A B), row5119 h.agree (rest t A B)⟩, ⟨row5120 h.agree (rest t A B), row5215 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row5216 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5225 h.agree (rest t A B)⟩, ⟨row5226 h.agree (rest t A B), row5285 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5286 h.agree (rest t A B), row5288 h.agree (rest t A B)⟩, ⟨row5290 h.agree (rest t A B), row5313 h.agree (rest t A B)⟩⟩, ⟨⟨row5317 h.agree (rest t A B), row5318 h.agree (rest t A B)⟩, ⟨row5391 h.agree (rest t A B), row5392 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5394 h.agree (rest t A B), row5471 h.agree (rest t A B)⟩, ⟨row5472 h.agree (rest t A B), row5489 h.agree (rest t A B)⟩⟩, ⟨⟨row5491 h.agree (rest t A B), row5492 h.agree (rest t A B)⟩, ⟨row5549 h.agree (rest t A B), row5550 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5554 h.agree (rest t A B), row5555 h.agree (rest t A B)⟩, ⟨row5556 h.agree (rest t A B), row5557 h.agree (rest t A B)⟩⟩, ⟨⟨row5558 h.agree (rest t A B), row5560 h.agree (rest t A B)⟩, ⟨row5635 h.agree (rest t A B), row5636 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5655 h.agree (rest t A B), row5656 h.agree (rest t A B)⟩, ⟨row5715 h.agree (rest t A B), row5717 h.agree (rest t A B)⟩⟩, ⟨⟨row5718 h.agree (rest t A B), row5719 h.agree (rest t A B)⟩, ⟨row5720 h.agree (rest t A B), row5723 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5733 h.agree (rest t A B), row5734 h.agree (rest t A B)⟩, ⟨row5735 h.agree (rest t A B), row5738 h.agree (rest t A B)⟩⟩, ⟨⟨row5739 h.agree (rest t A B), row5859 h.agree (rest t A B)⟩, ⟨row5860 h.agree (rest t A B), row5879 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5880 h.agree (rest t A B), row5941 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5942 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5943 h.agree (rest t A B)⟩⟩, ⟨⟨row5944 h.agree (rest t A B), row6005 h.agree (rest t A B)⟩, ⟨row6006 h.agree (rest t A B), row6099 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6101 h.agree (rest t A B), row6102 h.agree (rest t A B)⟩, ⟨row6163 h.agree (rest t A B), row6164 h.agree (rest t A B)⟩⟩, ⟨⟨row6233 h.agree (rest t A B), row6236 h.agree (rest t A B)⟩, ⟨row6241 h.agree (rest t A B), row6307 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6308 h.agree (rest t A B), row6399 h.agree (rest t A B)⟩, ⟨row6400 h.agree (rest t A B), row6417 h.agree (rest t A B)⟩⟩, ⟨⟨row6421 h.agree (rest t A B), row6515 h.agree (rest t A B)⟩, ⟨row6516 h.agree (rest t A B), row6595 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row6596 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6604 h.agree (rest t A B)⟩, ⟨row6605 h.agree (rest t A B), row6606 h.agree (rest t A B)⟩⟩, ⟨⟨row6680 h.agree (rest t A B), row6685 h.agree (rest t A B)⟩, ⟨row6686 h.agree (rest t A B), row6757 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6758 h.agree (rest t A B), row6764 h.agree (rest t A B)⟩, ⟨row6834 h.agree (rest t A B), row6835 h.agree (rest t A B)⟩⟩, ⟨⟨row6836 h.agree (rest t A B), row6893 h.agree (rest t A B)⟩, ⟨row6894 h.agree (rest t A B), row6975 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6986 h.agree (rest t A B), row7070 h.agree (rest t A B)⟩, ⟨row7077 h.agree (rest t A B), row7078 h.agree (rest t A B)⟩⟩, ⟨⟨row7080 h.agree (rest t A B), row7168 h.agree (rest t A B)⟩, ⟨row7186 h.agree (rest t A B), row7187 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7257 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7258 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7941 h.agree (rest t A B), row7942 h.agree (rest t A B)⟩⟩, ⟨⟨row8002 h.agree (rest t A B), row8021 h.agree (rest t A B)⟩, ⟨row8081 h.agree (rest t A B), row8082 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8146 h.agree (rest t A B), row8165 h.agree (rest t A B)⟩, ⟨row8249 h.agree (rest t A B), row8250 h.agree (rest t A B)⟩⟩, ⟨⟨row8333 h.agree (rest t A B), row8334 h.agree (rest t A B)⟩, ⟨row8429 h.agree (rest t A B), row8430 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row8525 h.agree (rest t A B), row8526 h.agree (rest t A B)⟩, ⟨row8611 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8612 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row8621 h.agree (rest t A B), row8622 h.agree (rest t A B)⟩, ⟨row8686 h.agree (rest t A B), row8701 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8702 h.agree (rest t A B), row8771 h.agree (rest t A B)⟩, ⟨row8772 h.agree (rest t A B), row8876 h.agree (rest t A B)⟩⟩, ⟨⟨row8887 h.agree (rest t A B), row8888 h.agree (rest t A B)⟩, ⟨row8945 h.agree (rest t A B), row8946 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8948 h.agree (rest t A B), row8951 h.agree (rest t A B)⟩, ⟨row8956 h.agree (rest t A B), row9027 h.agree (rest t A B)⟩⟩, ⟨⟨row9028 h.agree (rest t A B), row9075 h.agree (rest t A B)⟩, ⟨row9128 h.agree (rest t A B), row9129 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9130 h.agree (rest t A B), row9134 h.agree (rest t A B)⟩, ⟨row9145 h.agree (rest t A B), row9247 h.agree (rest t A B)⟩⟩, ⟨⟨row9249 h.agree (rest t A B), row9250 h.agree (rest t A B)⟩, ⟨row9295 h.agree (rest t A B), row9339 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9340 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9342 h.agree (rest t A B)⟩, ⟨row9402 h.agree (rest t A B), row9484 h.agree (rest t A B)⟩⟩, ⟨⟨row9548 h.agree (rest t A B), row9614 h.agree (rest t A B)⟩, ⟨row9682 h.agree (rest t A B), row9786 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9890 h.agree (rest t A B), row9972 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9973 h.agree (rest t A B), row9974 h.agree (rest t A B)⟩⟩, ⟨⟨row10031 h.agree (rest t A B), row10032 h.agree (rest t A B)⟩, ⟨row10051 h.agree (rest t A B), row10052 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10111 h.agree (rest t A B), row10112 h.agree (rest t A B)⟩, ⟨row10177 h.agree (rest t A B), row10178 h.agree (rest t A B)⟩⟩, ⟨⟨row10197 h.agree (rest t A B), row10198 h.agree (rest t A B)⟩, ⟨row10276 h.agree (rest t A B), row10279 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10280 h.agree (rest t A B), row10281 h.agree (rest t A B)⟩, ⟨row10282 h.agree (rest t A B), row10286 h.agree (rest t A B)⟩⟩, ⟨⟨row10365 h.agree (rest t A B), row10366 h.agree (rest t A B)⟩, ⟨row10385 h.agree (rest t A B), row10386 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10441 h.agree (rest t A B), row10443 h.agree (rest t A B)⟩, ⟨row10444 h.agree (rest t A B), row10449 h.agree (rest t A B)⟩⟩, ⟨⟨row10453 h.agree (rest t A B), row10454 h.agree (rest t A B)⟩, ⟨row10459 h.agree (rest t A B), row10465 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10555 h.agree (rest t A B), row10556 h.agree (rest t A B)⟩, ⟨row10585 h.agree (rest t A B), row10586 h.agree (rest t A B)⟩⟩, ⟨⟨row10643 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10644 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10653 h.agree (rest t A B), row10654 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10715 h.agree (rest t A B), row10716 h.agree (rest t A B)⟩, ⟨row10731 h.agree (rest t A B), row10732 h.agree (rest t A B)⟩⟩, ⟨⟨row10801 h.agree (rest t A B), row10802 h.agree (rest t A B)⟩, ⟨row10907 h.agree (rest t A B), row10908 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10919 h.agree (rest t A B), row10920 h.agree (rest t A B)⟩, ⟨row10977 h.agree (rest t A B), row10978 h.agree (rest t A B)⟩⟩, ⟨⟨row10981 h.agree (rest t A B), row10983 h.agree (rest t A B)⟩, ⟨row10984 h.agree (rest t A B), row10988 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11059 h.agree (rest t A B), row11060 h.agree (rest t A B)⟩, ⟨row11157 h.agree (rest t A B), row11159 h.agree (rest t A B)⟩⟩, ⟨⟨row11160 h.agree (rest t A B), row11162 h.agree (rest t A B)⟩, ⟨row11279 h.agree (rest t A B), row11280 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11371 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11372 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11373 h.agree (rest t A B), row11374 h.agree (rest t A B)⟩⟩, ⟨⟨row11431 h.agree (rest t A B), row11432 h.agree (rest t A B)⟩, ⟨row11513 h.agree (rest t A B), row11514 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11515 h.agree (rest t A B), row11579 h.agree (rest t A B)⟩, ⟨row11580 h.agree (rest t A B), row11647 h.agree (rest t A B)⟩⟩, ⟨⟨row11648 h.agree (rest t A B), row11713 h.agree (rest t A B)⟩, ⟨row11714 h.agree (rest t A B), row11817 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11818 h.agree (rest t A B), row11839 h.agree (rest t A B)⟩, ⟨row11919 h.agree (rest t A B), row11920 h.agree (rest t A B)⟩⟩, ⟨⟨row12003 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12004 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12005 h.agree (rest t A B), row12006 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row12007 h.agree (rest t A B), row12008 h.agree (rest t A B)⟩, ⟨row12071 h.agree (rest t A B), row12072 h.agree (rest t A B)⟩⟩, ⟨⟨row12073 h.agree (rest t A B), row12074 h.agree (rest t A B)⟩, ⟨row12147 h.agree (rest t A B), row12148 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12149 h.agree (rest t A B), row12150 h.agree (rest t A B)⟩, ⟨row12223 h.agree (rest t A B), row12224 h.agree (rest t A B)⟩⟩, ⟨⟨row12225 h.agree (rest t A B), row12226 h.agree (rest t A B)⟩, ⟨row12291 h.agree (rest t A B), row12292 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12379 h.agree (rest t A B), row12380 h.agree (rest t A B)⟩, ⟨row12389 h.agree (rest t A B), row12390 h.agree (rest t A B)⟩⟩, ⟨⟨row12395 h.agree (rest t A B), row12396 h.agree (rest t A B)⟩, ⟨row12467 h.agree (rest t A B), row12468 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12470 h.agree (rest t A B), row12478 h.agree (rest t A B)⟩, ⟨row12484 h.agree (rest t A B), row12557 h.agree (rest t A B)⟩⟩, ⟨⟨row12558 h.agree (rest t A B), row12559 h.agree (rest t A B)⟩, ⟨row12560 h.agree (rest t A B), row12586 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12637 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12638 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14579 h.agree (rest t A B), row14581 h.agree (rest t A B)⟩⟩, ⟨⟨row14599 h.agree (rest t A B), row14600 h.agree (rest t A B)⟩, ⟨row14651 h.agree (rest t A B), row14667 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14668 h.agree (rest t A B), row14717 h.agree (rest t A B)⟩, ⟨row14718 h.agree (rest t A B), row14797 h.agree (rest t A B)⟩⟩, ⟨⟨row14798 h.agree (rest t A B), row14799 h.agree (rest t A B)⟩, ⟨row14800 h.agree (rest t A B), row14909 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14910 h.agree (rest t A B), row15003 h.agree (rest t A B)⟩, ⟨row15004 h.agree (rest t A B), row15096 h.agree (rest t A B)⟩⟩, ⟨⟨row15103 h.agree (rest t A B), row15176 h.agree (rest t A B)⟩, ⟨row15197 h.agree (rest t A B), row15291 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row15292 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15295 h.agree (rest t A B)⟩, ⟨row15359 h.agree (rest t A B), row15407 h.agree (rest t A B)⟩⟩, ⟨⟨row15483 h.agree (rest t A B), row15563 h.agree (rest t A B)⟩, ⟨row15651 h.agree (rest t A B), row15729 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15829 h.agree (rest t A B), row15913 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15915 h.agree (rest t A B), row15917 h.agree (rest t A B)⟩⟩, ⟨⟨row15987 h.agree (rest t A B), row16055 h.agree (rest t A B)⟩, ⟨row16141 h.agree (rest t A B), row16251 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16323 h.agree (rest t A B), row16413 h.agree (rest t A B)⟩, ⟨row16497 h.agree (rest t A B), row16585 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16587 h.agree (rest t A B), row16588 h.agree (rest t A B)⟩, ⟨row16606 h.agree (rest t A B), row16659 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16660 h.agree (rest t A B), row16676 h.agree (rest t A B)⟩, ⟨row16725 h.agree (rest t A B), row16726 h.agree (rest t A B)⟩⟩, ⟨⟨row16805 h.agree (rest t A B), row16806 h.agree (rest t A B)⟩, ⟨row16917 h.agree (rest t A B), row16918 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17009 h.agree (rest t A B), row17010 h.agree (rest t A B)⟩, ⟨row17012 h.agree (rest t A B), row17104 h.agree (rest t A B)⟩⟩, ⟨⟨row17107 h.agree (rest t A B), row17110 h.agree (rest t A B)⟩, ⟨row17183 h.agree (rest t A B), row17184 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17299 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17300 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17301 h.agree (rest t A B), row17302 h.agree (rest t A B)⟩⟩, ⟨⟨row17367 h.agree (rest t A B), row17368 h.agree (rest t A B)⟩, ⟨row17415 h.agree (rest t A B), row17416 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17491 h.agree (rest t A B), row17492 h.agree (rest t A B)⟩, ⟨row17493 h.agree (rest t A B), row17571 h.agree (rest t A B)⟩⟩, ⟨⟨row17572 h.agree (rest t A B), row17657 h.agree (rest t A B)⟩, ⟨row17659 h.agree (rest t A B), row17660 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17730 h.agree (rest t A B), row17735 h.agree (rest t A B)⟩, ⟨row17737 h.agree (rest t A B), row17815 h.agree (rest t A B)⟩⟩, ⟨⟨row17816 h.agree (rest t A B), row17833 h.agree (rest t A B)⟩, ⟨row17837 h.agree (rest t A B), row17921 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row17922 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17923 h.agree (rest t A B)⟩, ⟨row17924 h.agree (rest t A B), row17995 h.agree (rest t A B)⟩⟩, ⟨⟨row17996 h.agree (rest t A B), row18063 h.agree (rest t A B)⟩, ⟨row18064 h.agree (rest t A B), row18149 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row18150 h.agree (rest t A B), row18259 h.agree (rest t A B)⟩, ⟨row18260 h.agree (rest t A B), row18329 h.agree (rest t A B)⟩⟩, ⟨⟨row18332 h.agree (rest t A B), row18414 h.agree (rest t A B)⟩, ⟨row18421 h.agree (rest t A B), row18483 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18484 h.agree (rest t A B), row18593 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18594 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18598 h.agree (rest t A B)⟩⟩, ⟨⟨row18600 h.agree (rest t A B), row18619 h.agree (rest t A B)⟩, ⟨row18689 h.agree (rest t A B), row18690 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18700 h.agree (rest t A B), row18770 h.agree (rest t A B)⟩, ⟨row18771 h.agree (rest t A B), row18772 h.agree (rest t A B)⟩⟩, ⟨⟨row18827 h.agree (rest t A B), row18828 h.agree (rest t A B)⟩, ⟨row18829 h.agree (rest t A B), row18830 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18919 h.agree (rest t A B), row18920 h.agree (rest t A B)⟩, ⟨row18921 h.agree (rest t A B), row18922 h.agree (rest t A B)⟩⟩, ⟨⟨row18998 h.agree (rest t A B), row18999 h.agree (rest t A B)⟩, ⟨row19000 h.agree (rest t A B), row19089 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19090 h.agree (rest t A B), row19095 h.agree (rest t A B)⟩, ⟨row19146 h.agree (rest t A B), row19153 h.agree (rest t A B)⟩⟩, ⟨⟨row19225 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19226 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c19227 h, c19228 h⟩⟩⟩, ⟨⟨⟨c19230, c19234⟩, ⟨c19243 h, c19245⟩⟩, ⟨⟨c19247, c19249⟩, ⟨c19251, c19253⟩⟩⟩⟩, ⟨⟨⟨⟨c19255, c19257⟩, ⟨c19258 h, c19259 h⟩⟩, ⟨⟨c19261, c19265⟩, ⟨c19269, c19270 h⟩⟩⟩, ⟨⟨⟨c19271, c19272 h⟩, ⟨c19273, c19274 h⟩⟩, ⟨⟨c19275, c19276⟩, ⟨c19278, c19280⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c19282, c19289 h⟩, ⟨c19290 h, c19291⟩⟩, ⟨⟨c19292, c19294⟩, ⟨c19295, c19296⟩⟩⟩, ⟨⟨⟨c19298, c19305 h⟩, ⟨c19307, c19311⟩⟩, ⟨⟨c19316 h, c19318 h⟩, ⟨c19319, c19320 h⟩⟩⟩⟩, ⟨⟨⟨⟨c19321 h, c19322⟩, ⟨c19323, c19325⟩⟩, ⟨⟨c19327, c19329⟩, ⟨c19336 h, c19337⟩⟩⟩, ⟨⟨⟨c19338, c19341⟩, ⟨c19342, c19351 h⟩⟩, ⟨⟨c19353 h, c19355 h⟩, ⟨c19357 h, c19360 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c19362 h, c19363⟩, ⟨c19392, c19400⟩⟩, ⟨⟨c19407 h, c19410⟩, ⟨c19439, c19447⟩⟩⟩, ⟨⟨⟨c19454 h, c19457⟩, ⟨c19458, c19460⟩⟩, ⟨⟨c19462, c19465 h⟩, ⟨c19466 h, c19467 h⟩⟩⟩⟩, ⟨⟨⟨⟨c19468, c19469⟩, ⟨c19471, c19473⟩⟩, ⟨⟨c19476 h, c19477 h⟩, ⟨c19478 h, c19573⟩⟩⟩, ⟨⟨⟨c19574, c19576⟩, ⟨c19578, c19581 h⟩⟩, ⟨⟨c19582 h, c19583 h⟩, ⟨c19584, c19585⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨c19587, c19589⟩, ⟨c19592 h, c19593 h⟩⟩, c19594 h⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106344
