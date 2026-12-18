import Section6Pilot.Attach40888
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch04
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble40888
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask40888 Attach40888 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 609 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 610 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3
  | 611 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5
  | 612 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 613 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4
  | 614 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6
  | 615 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 618 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 619 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4
  | 620 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6
  | 621 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 624 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 630 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 651 => ordFull t A {3,5,6} {0,1,2} 4 0
  | 652 => ordFull t B {3,5,6} {0,1,2} 4 0
  | 662 => endFull t B A {0,1,2} {4,5,6} 3 4
  | 669 => ordFull t B {0,1,2} {4,5,6} 3 5
  | 670 => ordFull t B {0,1,2} {4,5,6} 3 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach40888.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach40888.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach40888.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach40888.val Selector.valuation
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

private theorem aux609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 609 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 609 (by decide)]
  rfl

private theorem aux610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 610 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 610 (by decide)]
  rfl

private theorem aux611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 611 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 611 (by decide)]
  rfl

private theorem aux612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 612 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 612 (by decide)]
  rfl

private theorem aux613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 613 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 613 (by decide)]
  rfl

private theorem aux614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 614 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 614 (by decide)]
  rfl

private theorem aux615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 615 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 615 (by decide)]
  rfl

private theorem aux618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 618 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 618 (by decide)]
  rfl

private theorem aux619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 619 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 619 (by decide)]
  rfl

private theorem aux620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 620 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 620 (by decide)]
  rfl

private theorem aux621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 621 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 621 (by decide)]
  rfl

private theorem aux624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 624 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 624 (by decide)]
  rfl

private theorem aux630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 630 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 630 (by decide)]
  rfl

private theorem aux651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 651 ↔ ordFull t A {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 651 (by decide)]
  rfl

private theorem aux652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 652 ↔ ordFull t B {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 652 (by decide)]
  rfl

private theorem aux662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 662 ↔ endFull t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 662 (by decide)]
  rfl

private theorem aux669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 669 ↔ ordFull t B {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 669 (by decide)]
  rfl

private theorem aux670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 670 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach40888.val Selector.valuation
  rw [Membership.selector 670 (by decide)]
  rfl

private theorem c18774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 609 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux609.mpr h3)

private theorem c18776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 609 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux609.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux610.mp p).1)

private theorem c18787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 611 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux611.mp p).1)

private theorem c18789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 609 → ¬ v t A B 610 → ¬ v t A B 611 → ¬ v t A B 81 → False := by
  intro p n0 n1 nb
  rcases (aux609.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux610.mpr hp)
  · exact n1 (aux611.mpr hq)

private theorem c18790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 612 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux612.mpr h3)

private theorem c18791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat false 53 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c18796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat false 25 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 613 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux613.mp p).1)

private theorem c18801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 613 → ¬ v t A B 84 → ¬ v t A B 85 → ¬ v t A B 86 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 48) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [84, 85, 86] (by decide +kernel) (aux613.mp p).2

private theorem c18802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 614 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux614.mp p).1)

private theorem c18803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 614 → ¬ v t A B 81 → ¬ v t A B 85 → ¬ v t A B 89 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [81, 85, 89] (by decide +kernel) (aux614.mp p).2

private theorem c18804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 613 → ¬ v t A B 614 → ¬ v t A B 85 → False := by
  intro p n0 n1 nb
  rcases (aux612.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux613.mpr hp)
  · exact n1 (aux614.mpr hq)

private theorem c18805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 82 → ¬ v t A B 88 → ¬ v t A B 83 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 82 → ¬ v t A B 88 → ¬ v t A B 81 → ¬ v t A B 615 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux615.mpr h3)

private theorem c18807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux615.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 82 → ¬ v t A B 83 → ¬ v t A B 85 → ¬ v t A B 618 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux618.mpr h3)

private theorem c18822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat true 53 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 114 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c18827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 619 → ¬ v t A B 89 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux619.mp p).1)

private theorem c18833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 620 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.armFace ⟨4,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux620.mp p).1)

private theorem c18835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 619 → ¬ v t A B 620 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux618.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux619.mpr hp)
  · exact n1 (aux620.mpr hq)

private theorem c18836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 621 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux621.mpr h3)

private theorem c18838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 624 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux624.mpr h3)

private theorem c18854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat false 50 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 84 → ¬ v t A B 86 → ¬ v t A B 87 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 84 → ¬ v t A B 87 → ¬ v t A B 85 → ¬ v t A B 630 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux630.mpr h3)

private theorem c18885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 131 → False := by
  intro p deny
  exact deny ((litPat true 50 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux630.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux630.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 38 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((litPat false 37 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 118 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((litPat true 37 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 81 → ¬ v t A B 87 → ¬ v t A B 83 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c19008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 45 → False := by
  intro p deny
  have mem := (aux651.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 44 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux651.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux651.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 651 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux651.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 1 → ¬ v t A B 651 → ¬ v t A B 45 → False := by
  intro p na651 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 44 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na651 (aux651.mpr hand)

private theorem c19017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 1 → ¬ v t A B 651 → ¬ v t A B 25 → False := by
  intro p na651 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 24 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na651 (aux651.mpr hand)

private theorem c19018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 1 → ¬ v t A B 651 → ¬ v t A B 12 → False := by
  intro p na651 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na651 (aux651.mpr hand)

private theorem c19019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 652 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := (aux652.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 44 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 652 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux652.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 652 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := ((aux652.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 81 → ¬ v t A B 652 → ¬ v t A B 125 → False := by
  intro p na652 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 44 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na652 (aux652.mpr hand)

private theorem c19028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 81 → ¬ v t A B 652 → ¬ v t A B 105 → False := by
  intro p na652 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 24 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na652 (aux652.mpr hand)

private theorem c19029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 81 → ¬ v t A B 652 → ¬ v t A B 92 → False := by
  intro p na652 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na652 (aux652.mpr hand)

private theorem c19077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 662 → ¬ v t A B 89 → False := by
  intro p deny
  have mem := (aux662.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux669.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 49 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux669.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := ((aux669.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux670.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 49 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 110 → False := by
  intro p deny
  have mem := ((aux670.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := ((aux670.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 85 → ¬ v t A B 662 → ¬ v t A B 669 → ¬ v t A B 670 → ¬ v t A B 89 → False := by
  intro p na662 na669 na670 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 40888 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 40888 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na662 (aux662.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 40888 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na669 (aux669.mpr hand)
    · exact na670 (aux670.mpr hand)

private theorem c19124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 5 → ¬ v t A B 50 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 49 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true) j hj)

private theorem c19125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 5 → ¬ v t A B 30 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true) j hj)

private theorem c19126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 5 → ¬ v t A B 17 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true) j hj)

private theorem c19127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 85 → ¬ v t A B 130 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 49 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true) j hj)

private theorem c19128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 85 → ¬ v t A B 110 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true) j hj)

private theorem c19129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 40888) : v t A B 85 → ¬ v t A B 97 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 40888 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 40888 3 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 40888 i j = true) : False := by
  have agree : Realizes G t 40888 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 40888 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R40888.unsat (v t A B) (show R40888.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 16 (by decide), no 19 (by decide)⟩, ⟨no 20 (by decide), no 24 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 25 (by decide), no 28 (by decide)⟩, ⟨no 29 (by decide), no 32 (by decide)⟩⟩, ⟨⟨no 33 (by decide), no 44 (by decide)⟩, ⟨no 45 (by decide), no 47 (by decide)⟩⟩⟩, ⟨⟨⟨no 48 (by decide), no 49 (by decide)⟩, ⟨no 50 (by decide), no 53 (by decide)⟩⟩, ⟨⟨row382 h.agree (rest t A B), row383 h.agree (rest t A B)⟩, ⟨row384 h.agree (rest t A B), row385 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row387 h.agree (rest t A B), row391 h.agree (rest t A B)⟩, ⟨row393 h.agree (rest t A B), row395 h.agree (rest t A B)⟩⟩, ⟨⟨row397 h.agree (rest t A B), row456 h.agree (rest t A B)⟩, ⟨row457 h.agree (rest t A B), row466 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row467 h.agree (rest t A B), row534 h.agree (rest t A B)⟩, ⟨row535 h.agree (rest t A B), row544 h.agree (rest t A B)⟩⟩, ⟨⟨row545 h.agree (rest t A B), row612 h.agree (rest t A B)⟩, ⟨row613 h.agree (rest t A B), row618 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row619 h.agree (rest t A B), row632 h.agree (rest t A B)⟩, ⟨row633 h.agree (rest t A B), row648 h.agree (rest t A B)⟩⟩, ⟨⟨row649 h.agree (rest t A B), row701 h.agree (rest t A B)⟩, ⟨row702 h.agree (rest t A B), row703 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row709 h.agree (rest t A B), row712 h.agree (rest t A B)⟩, ⟨row714 h.agree (rest t A B), row720 h.agree (rest t A B)⟩⟩, ⟨⟨row721 h.agree (rest t A B), row725 h.agree (rest t A B)⟩, ⟨row838 h.agree (rest t A B), row839 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row840 h.agree (rest t A B), row841 h.agree (rest t A B)⟩, ⟨row864 h.agree (rest t A B), row865 h.agree (rest t A B)⟩⟩, ⟨⟨row933 h.agree (rest t A B), row934 h.agree (rest t A B)⟩, ⟨row935 h.agree (rest t A B), row958 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row959 h.agree (rest t A B), row1026 h.agree (rest t A B)⟩, ⟨row1027 h.agree (rest t A B), row1030 h.agree (rest t A B)⟩⟩, ⟨⟨row1031 h.agree (rest t A B), row1052 h.agree (rest t A B)⟩, ⟨row1053 h.agree (rest t A B), row1096 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row1097 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1099 h.agree (rest t A B)⟩, ⟨row1101 h.agree (rest t A B), row1102 h.agree (rest t A B)⟩⟩, ⟨⟨row1106 h.agree (rest t A B), row1182 h.agree (rest t A B)⟩, ⟨row1183 h.agree (rest t A B), row1196 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1268 h.agree (rest t A B), row1269 h.agree (rest t A B)⟩, ⟨row1282 h.agree (rest t A B), row1355 h.agree (rest t A B)⟩⟩, ⟨⟨row1361 h.agree (rest t A B), row1380 h.agree (rest t A B)⟩, ⟨row1381 h.agree (rest t A B), row1451 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1452 h.agree (rest t A B), row1459 h.agree (rest t A B)⟩, ⟨row1462 h.agree (rest t A B), row1475 h.agree (rest t A B)⟩⟩, ⟨⟨row1570 h.agree (rest t A B), row1571 h.agree (rest t A B)⟩, ⟨row1573 h.agree (rest t A B), row1582 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1646 h.agree (rest t A B), row1647 h.agree (rest t A B)⟩, ⟨row1649 h.agree (rest t A B), row1658 h.agree (rest t A B)⟩⟩, ⟨⟨row1724 h.agree (rest t A B), row1725 h.agree (rest t A B)⟩, ⟨row1774 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1775 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row2452 h.agree (rest t A B), row2453 h.agree (rest t A B)⟩, ⟨row2516 h.agree (rest t A B), row2522 h.agree (rest t A B)⟩⟩, ⟨⟨row2523 h.agree (rest t A B), row2538 h.agree (rest t A B)⟩, ⟨row2610 h.agree (rest t A B), row2611 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2680 h.agree (rest t A B), row2684 h.agree (rest t A B)⟩, ⟨row2685 h.agree (rest t A B), row2771 h.agree (rest t A B)⟩⟩, ⟨⟨row2774 h.agree (rest t A B), row2840 h.agree (rest t A B)⟩, ⟨row2841 h.agree (rest t A B), row2919 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2946 h.agree (rest t A B), row3062 h.agree (rest t A B)⟩, ⟨row3063 h.agree (rest t A B), row3156 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3157 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3158 h.agree (rest t A B)⟩, ⟨row3222 h.agree (rest t A B), row3228 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3244 h.agree (rest t A B), row3314 h.agree (rest t A B)⟩, ⟨row3316 h.agree (rest t A B), row3386 h.agree (rest t A B)⟩⟩, ⟨⟨row3390 h.agree (rest t A B), row3468 h.agree (rest t A B)⟩, ⟨row3546 h.agree (rest t A B), row3626 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3768 h.agree (rest t A B), row3862 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4602 h.agree (rest t A B), row4603 h.agree (rest t A B)⟩⟩, ⟨⟨row4679 h.agree (rest t A B), row4694 h.agree (rest t A B)⟩, ⟨row4695 h.agree (rest t A B), row4772 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4773 h.agree (rest t A B), row4834 h.agree (rest t A B)⟩, ⟨row4835 h.agree (rest t A B), row4897 h.agree (rest t A B)⟩⟩, ⟨⟨row4904 h.agree (rest t A B), row4992 h.agree (rest t A B)⟩, ⟨row4993 h.agree (rest t A B), row5082 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5083 h.agree (rest t A B), row5084 h.agree (rest t A B)⟩, ⟨row5094 h.agree (rest t A B), row5102 h.agree (rest t A B)⟩⟩, ⟨⟨row5122 h.agree (rest t A B), row5200 h.agree (rest t A B)⟩, ⟨row5201 h.agree (rest t A B), row5276 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row5277 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5278 h.agree (rest t A B)⟩, ⟨row5279 h.agree (rest t A B), row5370 h.agree (rest t A B)⟩⟩, ⟨⟨row5371 h.agree (rest t A B), row5448 h.agree (rest t A B)⟩, ⟨row5449 h.agree (rest t A B), row5510 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5511 h.agree (rest t A B), row5573 h.agree (rest t A B)⟩, ⟨row5580 h.agree (rest t A B), row5668 h.agree (rest t A B)⟩⟩, ⟨⟨row5669 h.agree (rest t A B), row5759 h.agree (rest t A B)⟩, ⟨row5760 h.agree (rest t A B), row5778 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5798 h.agree (rest t A B), row5876 h.agree (rest t A B)⟩, ⟨row5877 h.agree (rest t A B), row5952 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row5953 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5954 h.agree (rest t A B)⟩, ⟨row6012 h.agree (rest t A B), row6014 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6110 h.agree (rest t A B), row6166 h.agree (rest t A B)⟩, ⟨row6254 h.agree (rest t A B), row6324 h.agree (rest t A B)⟩⟩, ⟨⟨row6406 h.agree (rest t A B), row6428 h.agree (rest t A B)⟩, ⟨row6534 h.agree (rest t A B), row6536 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6620 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6623 h.agree (rest t A B)⟩, ⟨row6628 h.agree (rest t A B), row6629 h.agree (rest t A B)⟩⟩, ⟨⟨row6646 h.agree (rest t A B), row6647 h.agree (rest t A B)⟩, ⟨row6702 h.agree (rest t A B), row6703 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6706 h.agree (rest t A B), row6707 h.agree (rest t A B)⟩, ⟨row6718 h.agree (rest t A B), row6719 h.agree (rest t A B)⟩⟩, ⟨⟨row6790 h.agree (rest t A B), row6791 h.agree (rest t A B)⟩, ⟨row6800 h.agree (rest t A B), row6801 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6852 h.agree (rest t A B), row6853 h.agree (rest t A B)⟩, ⟨row6854 h.agree (rest t A B), row6855 h.agree (rest t A B)⟩⟩, ⟨⟨row6916 h.agree (rest t A B), row6917 h.agree (rest t A B)⟩, ⟨row6938 h.agree (rest t A B), row6985 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6992 h.agree (rest t A B), row6994 h.agree (rest t A B)⟩, ⟨row7008 h.agree (rest t A B), row7094 h.agree (rest t A B)⟩⟩, ⟨⟨row7095 h.agree (rest t A B), row7097 h.agree (rest t A B)⟩, ⟨row7102 h.agree (rest t A B), row7103 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7104 h.agree (rest t A B), row7171 h.agree (rest t A B)⟩, ⟨row7172 h.agree (rest t A B), row7173 h.agree (rest t A B)⟩⟩, ⟨⟨row7190 h.agree (rest t A B), row7196 h.agree (rest t A B)⟩, ⟨row7210 h.agree (rest t A B), row7282 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row7283 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7926 h.agree (rest t A B)⟩, ⟨row7927 h.agree (rest t A B), row7932 h.agree (rest t A B)⟩⟩, ⟨⟨row7933 h.agree (rest t A B), row7986 h.agree (rest t A B)⟩, ⟨row7987 h.agree (rest t A B), row7989 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7997 h.agree (rest t A B), row8002 h.agree (rest t A B)⟩, ⟨row8003 h.agree (rest t A B), row8062 h.agree (rest t A B)⟩⟩, ⟨⟨row8063 h.agree (rest t A B), row8073 h.agree (rest t A B)⟩, ⟨row8075 h.agree (rest t A B), row8144 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row8145 h.agree (rest t A B), row8151 h.agree (rest t A B)⟩, ⟨row8152 h.agree (rest t A B), row8153 h.agree (rest t A B)⟩⟩, ⟨⟨row8226 h.agree (rest t A B), row8227 h.agree (rest t A B)⟩, ⟨row8229 h.agree (rest t A B), row8232 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8233 h.agree (rest t A B), row8235 h.agree (rest t A B)⟩, ⟨row8237 h.agree (rest t A B), row8239 h.agree (rest t A B)⟩⟩, ⟨⟨row8302 h.agree (rest t A B), row8303 h.agree (rest t A B)⟩, ⟨row8305 h.agree (rest t A B), row8391 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8392 h.agree (rest t A B), row8399 h.agree (rest t A B)⟩, ⟨row8408 h.agree (rest t A B), row8409 h.agree (rest t A B)⟩⟩, ⟨⟨row8413 h.agree (rest t A B), row8506 h.agree (rest t A B)⟩, ⟨row8507 h.agree (rest t A B), row8509 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8511 h.agree (rest t A B), row8592 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8593 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8600 h.agree (rest t A B)⟩⟩, ⟨⟨row8601 h.agree (rest t A B), row8654 h.agree (rest t A B)⟩, ⟨row8655 h.agree (rest t A B), row8740 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8741 h.agree (rest t A B), row8743 h.agree (rest t A B)⟩, ⟨row8812 h.agree (rest t A B), row8813 h.agree (rest t A B)⟩⟩, ⟨⟨row8894 h.agree (rest t A B), row8901 h.agree (rest t A B)⟩, ⟨row8971 h.agree (rest t A B), row8973 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9022 h.agree (rest t A B), row9060 h.agree (rest t A B)⟩, ⟨row9077 h.agree (rest t A B), row9176 h.agree (rest t A B)⟩⟩, ⟨⟨row9177 h.agree (rest t A B), row9179 h.agree (rest t A B)⟩, ⟨row9260 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9261 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row9983 h.agree (rest t A B), row10047 h.agree (rest t A B)⟩, ⟨row10049 h.agree (rest t A B), row10143 h.agree (rest t A B)⟩⟩, ⟨⟨row10205 h.agree (rest t A B), row10269 h.agree (rest t A B)⟩, ⟨row10275 h.agree (rest t A B), row10357 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10449 h.agree (rest t A B), row10457 h.agree (rest t A B)⟩, ⟨row10469 h.agree (rest t A B), row10541 h.agree (rest t A B)⟩⟩, ⟨⟨row10543 h.agree (rest t A B), row10611 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10615 h.agree (rest t A B), row10679 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10681 h.agree (rest t A B), row10775 h.agree (rest t A B)⟩, ⟨row10837 h.agree (rest t A B), row10901 h.agree (rest t A B)⟩⟩, ⟨⟨row10907 h.agree (rest t A B), row10989 h.agree (rest t A B)⟩, ⟨row11081 h.agree (rest t A B), row11089 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11101 h.agree (rest t A B), row11173 h.agree (rest t A B)⟩, ⟨row11175 h.agree (rest t A B), row11243 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11246 h.agree (rest t A B), row11247 h.agree (rest t A B)⟩, ⟨row11310 h.agree (rest t A B), row11311 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11388 h.agree (rest t A B), row11412 h.agree (rest t A B)⟩, ⟨row11413 h.agree (rest t A B), row11490 h.agree (rest t A B)⟩⟩, ⟨⟨row11491 h.agree (rest t A B), row11571 h.agree (rest t A B)⟩, ⟨row11574 h.agree (rest t A B), row11636 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11637 h.agree (rest t A B), row11717 h.agree (rest t A B)⟩, ⟨row11718 h.agree (rest t A B), row11723 h.agree (rest t A B)⟩⟩, ⟨⟨row11725 h.agree (rest t A B), row11739 h.agree (rest t A B)⟩, ⟨row11810 h.agree (rest t A B), row11811 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11813 h.agree (rest t A B), row11888 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11889 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11890 h.agree (rest t A B)⟩⟩, ⟨⟨row11891 h.agree (rest t A B), row11892 h.agree (rest t A B)⟩, ⟨row11893 h.agree (rest t A B), row11958 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11959 h.agree (rest t A B), row11960 h.agree (rest t A B)⟩, ⟨row11961 h.agree (rest t A B), row11974 h.agree (rest t A B)⟩⟩, ⟨⟨row11978 h.agree (rest t A B), row11979 h.agree (rest t A B)⟩, ⟨row12047 h.agree (rest t A B), row12052 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12054 h.agree (rest t A B), row12055 h.agree (rest t A B)⟩, ⟨row12057 h.agree (rest t A B), row12117 h.agree (rest t A B)⟩⟩, ⟨⟨row12126 h.agree (rest t A B), row12127 h.agree (rest t A B)⟩, ⟨row12128 h.agree (rest t A B), row12131 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12196 h.agree (rest t A B), row12197 h.agree (rest t A B)⟩, ⟨row12214 h.agree (rest t A B), row12246 h.agree (rest t A B)⟩⟩, ⟨⟨row12247 h.agree (rest t A B), row12284 h.agree (rest t A B)⟩, ⟨row12287 h.agree (rest t A B), row12289 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row12292 h.agree (rest t A B), row12294 h.agree (rest t A B)⟩, ⟨row12296 h.agree (rest t A B), row12309 h.agree (rest t A B)⟩⟩, ⟨⟨row12372 h.agree (rest t A B), row12384 h.agree (rest t A B)⟩, ⟨row12385 h.agree (rest t A B), row12387 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12389 h.agree (rest t A B), row12393 h.agree (rest t A B)⟩, ⟨row12397 h.agree (rest t A B), row12457 h.agree (rest t A B)⟩⟩, ⟨⟨row12458 h.agree (rest t A B), row12479 h.agree (rest t A B)⟩, ⟨row12540 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12541 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row14329 h.agree (rest t A B), row14330 h.agree (rest t A B)⟩, ⟨row14331 h.agree (rest t A B), row14398 h.agree (rest t A B)⟩⟩, ⟨⟨row14456 h.agree (rest t A B), row14532 h.agree (rest t A B)⟩, ⟨row14630 h.agree (rest t A B), row14704 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14778 h.agree (rest t A B), row14841 h.agree (rest t A B)⟩, ⟨row14849 h.agree (rest t A B), row14878 h.agree (rest t A B)⟩⟩, ⟨⟨row14952 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15638 h.agree (rest t A B)⟩, ⟨row15708 h.agree (rest t A B), row15764 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15778 h.agree (rest t A B), row15848 h.agree (rest t A B)⟩, ⟨row15868 h.agree (rest t A B), row15964 h.agree (rest t A B)⟩⟩, ⟨⟨row16052 h.agree (rest t A B), row16054 h.agree (rest t A B)⟩, ⟨row16132 h.agree (rest t A B), row16134 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16204 h.agree (rest t A B), row16210 h.agree (rest t A B)⟩, ⟨row16316 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16320 h.agree (rest t A B)⟩⟩, ⟨⟨row16321 h.agree (rest t A B), row16384 h.agree (rest t A B)⟩, ⟨row16385 h.agree (rest t A B), row16434 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16435 h.agree (rest t A B), row16524 h.agree (rest t A B)⟩, ⟨row16525 h.agree (rest t A B), row16526 h.agree (rest t A B)⟩⟩, ⟨⟨row16610 h.agree (rest t A B), row16611 h.agree (rest t A B)⟩, ⟨row16682 h.agree (rest t A B), row16683 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16743 h.agree (rest t A B), row16750 h.agree (rest t A B)⟩, ⟨row16764 h.agree (rest t A B), row16827 h.agree (rest t A B)⟩⟩, ⟨⟨row16828 h.agree (rest t A B), row16844 h.agree (rest t A B)⟩, ⟨row16862 h.agree (rest t A B), row16910 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16911 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16912 h.agree (rest t A B)⟩, ⟨row16913 h.agree (rest t A B), row16914 h.agree (rest t A B)⟩⟩, ⟨⟨row16972 h.agree (rest t A B), row16973 h.agree (rest t A B)⟩, ⟨row17036 h.agree (rest t A B), row17037 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17132 h.agree (rest t A B), row17133 h.agree (rest t A B)⟩, ⟨row17222 h.agree (rest t A B), row17223 h.agree (rest t A B)⟩⟩, ⟨⟨row17294 h.agree (rest t A B), row17295 h.agree (rest t A B)⟩, ⟨row17368 h.agree (rest t A B), row17373 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17442 h.agree (rest t A B), row17455 h.agree (rest t A B)⟩, ⟨row17530 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17531 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17532 h.agree (rest t A B), row17533 h.agree (rest t A B)⟩, ⟨row17592 h.agree (rest t A B), row17593 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17656 h.agree (rest t A B), row17657 h.agree (rest t A B)⟩, ⟨row17752 h.agree (rest t A B), row17753 h.agree (rest t A B)⟩⟩, ⟨⟨row17842 h.agree (rest t A B), row17843 h.agree (rest t A B)⟩, ⟨row17914 h.agree (rest t A B), row17915 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17990 h.agree (rest t A B), row17997 h.agree (rest t A B)⟩, ⟨row18068 h.agree (rest t A B), row18087 h.agree (rest t A B)⟩⟩, ⟨⟨row18150 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18151 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18160 h.agree (rest t A B), row18250 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18326 h.agree (rest t A B), row18392 h.agree (rest t A B)⟩, ⟨row18488 h.agree (rest t A B), row18566 h.agree (rest t A B)⟩⟩, ⟨⟨row18660 h.agree (rest t A B), row18712 h.agree (rest t A B)⟩, ⟨row18772 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c18774 h⟩⟩⟩⟩, ⟨⟨⟨⟨c18775 h, c18776⟩, ⟨c18785, c18787⟩⟩, ⟨⟨c18789, c18790 h⟩, ⟨c18791, c18792⟩⟩⟩, ⟨⟨⟨c18793, c18794⟩, ⟨c18795, c18796⟩⟩, ⟨⟨c18797, c18798⟩, ⟨c18800, c18801 h⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c18802, c18803 h⟩, ⟨c18804, c18805 h⟩⟩, ⟨⟨c18806 h, c18807⟩, ⟨c18821 h, c18822⟩⟩⟩, ⟨⟨⟨c18823, c18824⟩, ⟨c18825, c18826⟩⟩, ⟨⟨c18827, c18828⟩, ⟨c18829, c18831⟩⟩⟩⟩, ⟨⟨⟨⟨c18833, c18835⟩, ⟨c18836 h, c18837 h⟩⟩, ⟨⟨c18838, c18840⟩, ⟨c18841, c18844⟩⟩⟩, ⟨⟨⟨c18845, c18852 h⟩, ⟨c18854, c18858⟩⟩, ⟨⟨c18867 h, c18883 h⟩, ⟨c18885, c18889⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c18906 h, c18908 h⟩, ⟨c18911 h, c19008⟩⟩, ⟨⟨c19009, c19011⟩, ⟨c19013, c19016 h⟩⟩⟩, ⟨⟨⟨c19017 h, c19018 h⟩, ⟨c19019, c19022⟩⟩, ⟨⟨c19024, c19027 h⟩, ⟨c19028 h, c19029 h⟩⟩⟩⟩, ⟨⟨⟨⟨c19077, c19106⟩, ⟨c19108, c19110⟩⟩, ⟨⟨c19114, c19116⟩, ⟨c19118, c19121 h⟩⟩⟩, ⟨⟨⟨c19124 h, c19125 h⟩, ⟨c19126 h, c19127 h⟩⟩, ⟨c19128 h, c19129 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble40888
