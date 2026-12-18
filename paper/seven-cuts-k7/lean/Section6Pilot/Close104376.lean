import Section6Pilot.Attach104376
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch02
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104376
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104376 Attach104376 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 603 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 606 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 612 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 615 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 618 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 621 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 624 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 625 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4
  | 626 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5
  | 645 => ordFull t A {3,5,6} {0,1,2} 4 0
  | 646 => ordFull t B {3,5,6} {0,1,2} 4 0
  | 656 => endFull t B A {0,1,2} {4,5,6} 3 4
  | 663 => ordFull t B {0,1,2} {4,5,6} 3 5
  | 664 => ordFull t B {0,1,2} {4,5,6} 3 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104376.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104376.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104376.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104376.val Selector.valuation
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

private theorem aux603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 603 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 603 (by decide)]
  rfl

private theorem aux606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 606 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 606 (by decide)]
  rfl

private theorem aux612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 612 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 612 (by decide)]
  rfl

private theorem aux615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 615 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 615 (by decide)]
  rfl

private theorem aux618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 618 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 618 (by decide)]
  rfl

private theorem aux621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 621 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 621 (by decide)]
  rfl

private theorem aux624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 624 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 624 (by decide)]
  rfl

private theorem aux625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 625 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 625 (by decide)]
  rfl

private theorem aux626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 626 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 626 (by decide)]
  rfl

private theorem aux645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 645 ↔ ordFull t A {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 645 (by decide)]
  rfl

private theorem aux646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 646 ↔ ordFull t B {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 646 (by decide)]
  rfl

private theorem aux656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 656 ↔ endFull t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 656 (by decide)]
  rfl

private theorem aux663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 663 ↔ ordFull t B {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 663 (by decide)]
  rfl

private theorem aux664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 664 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach104376.val Selector.valuation
  rw [Membership.selector 664 (by decide)]
  rfl

private theorem c18947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 603 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux603.mpr h3)

private theorem c18949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 603 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux603.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 603 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux603.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 603 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux603.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 606 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux606.mpr h3)

private theorem c18965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 606 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux606.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 606 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux606.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 606 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux606.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c18971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 606 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux606.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 79 → ¬ v t A B 85 → ¬ v t A B 80 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 79 → ¬ v t A B 80 → ¬ v t A B 82 → ¬ v t A B 612 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux612.mpr h3)

private theorem c18996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c18998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c19000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux612.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c19009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c19010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 615 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux615.mpr h3)

private theorem c19011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux615.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c19014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux615.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c19018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux615.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c19025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 618 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux618.mpr h3)

private theorem c19027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c19031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 45 → False := by
  intro p deny
  exact deny ((litPat false 44 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c19040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 81 → ¬ v t A B 83 → ¬ v t A B 84 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c19041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 81 → ¬ v t A B 83 → ¬ v t A B 78 → ¬ v t A B 621 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux621.mpr h3)

private theorem c19042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c19056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 81 → ¬ v t A B 84 → ¬ v t A B 82 → ¬ v t A B 624 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux624.mpr h3)

private theorem c19058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c19059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c19062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 44 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c19063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c19067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 625 → ¬ v t A B 2 → ¬ v t A B 5 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 80) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [2, 5, 8] (by decide +kernel) (aux625.mp p).2

private theorem c19069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 626 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,5,3,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux626.mp p).2

private theorem c19070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 625 → ¬ v t A B 626 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux624.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux625.mpr hp)
  · exact n1 (aux626.mpr hq)

private theorem c19071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 37 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((litPat false 36 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c19073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 114 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((litPat true 36 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c19076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 78 → ¬ v t A B 84 → ¬ v t A B 80 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c19173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 42 → False := by
  intro p deny
  have mem := (aux645.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 41 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux645.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux645.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 645 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux645.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 1 → ¬ v t A B 645 → ¬ v t A B 42 → False := by
  intro p na645 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 41 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na645 (aux645.mpr hand)

private theorem c19182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 1 → ¬ v t A B 645 → ¬ v t A B 27 → False := by
  intro p na645 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 26 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na645 (aux645.mpr hand)

private theorem c19183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 1 → ¬ v t A B 645 → ¬ v t A B 12 → False := by
  intro p na645 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na645 (aux645.mpr hand)

private theorem c19184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 646 → ¬ v t A B 119 → False := by
  intro p deny
  have mem := (aux646.mp p).1
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 41 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 646 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux646.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 646 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := ((aux646.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 646 → ¬ v t A B 80 → False := by
  intro p deny
  have mem := ((aux646.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 78 → ¬ v t A B 646 → ¬ v t A B 119 → False := by
  intro p na646 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 41 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na646 (aux646.mpr hand)

private theorem c19193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 78 → ¬ v t A B 646 → ¬ v t A B 104 → False := by
  intro p na646 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 26 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na646 (aux646.mpr hand)

private theorem c19194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 78 → ¬ v t A B 646 → ¬ v t A B 89 → False := by
  intro p na646 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 4 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na646 (aux646.mpr hand)

private theorem c19242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 656 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := (aux656.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 663 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux663.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 663 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux663.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 663 → ¬ v t A B 94 → False := by
  intro p deny
  have mem := ((aux663.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 664 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux664.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 45 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 664 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux664.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 664 → ¬ v t A B 94 → False := by
  intro p deny
  have mem := ((aux664.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 82 → ¬ v t A B 656 → ¬ v t A B 663 → ¬ v t A B 664 → ¬ v t A B 86 → False := by
  intro p na656 na663 na664 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104376 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 104376 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na656 (aux656.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 104376 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na663 (aux663.mpr hand)
    · exact na664 (aux664.mpr hand)

private theorem c19289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 5 → ¬ v t A B 46 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 45 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true) j hj)

private theorem c19290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 5 → ¬ v t A B 31 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true) j hj)

private theorem c19291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 5 → ¬ v t A B 17 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true) j hj)

private theorem c19292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 82 → ¬ v t A B 123 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 45 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true) j hj)

private theorem c19293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 82 → ¬ v t A B 108 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true) j hj)

private theorem c19294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104376) : v t A B 82 → ¬ v t A B 94 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104376 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104376 3 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104376 i j = true) : False := by
  have agree : Realizes G t 104376 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104376 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104376.unsat (v t A B) (show R104376.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 16 (by decide), no 19 (by decide)⟩, ⟨no 20 (by decide), no 26 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 27 (by decide), no 28 (by decide)⟩, ⟨no 29 (by decide), no 30 (by decide)⟩⟩, ⟨⟨no 31 (by decide), no 41 (by decide)⟩, ⟨no 42 (by decide), no 44 (by decide)⟩⟩⟩, ⟨⟨⟨no 45 (by decide), no 46 (by decide)⟩, ⟨no 48 (by decide), row381 h.agree (rest t A B)⟩⟩, ⟨⟨row382 h.agree (rest t A B), row383 h.agree (rest t A B)⟩, ⟨row384 h.agree (rest t A B), row449 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row450 h.agree (rest t A B), row523 h.agree (rest t A B)⟩, ⟨row524 h.agree (rest t A B), row597 h.agree (rest t A B)⟩⟩, ⟨⟨row598 h.agree (rest t A B), row698 h.agree (rest t A B)⟩, ⟨row707 h.agree (rest t A B), row709 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row714 h.agree (rest t A B), row831 h.agree (rest t A B)⟩, ⟨row833 h.agree (rest t A B), row834 h.agree (rest t A B)⟩⟩, ⟨⟨row927 h.agree (rest t A B), row929 h.agree (rest t A B)⟩, ⟨row930 h.agree (rest t A B), row1023 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1024 h.agree (rest t A B), row1101 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1102 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1104 h.agree (rest t A B)⟩⟩, ⟨⟨row1106 h.agree (rest t A B), row1107 h.agree (rest t A B)⟩, ⟨row1124 h.agree (rest t A B), row1187 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1188 h.agree (rest t A B), row1271 h.agree (rest t A B)⟩, ⟨row1272 h.agree (rest t A B), row1356 h.agree (rest t A B)⟩⟩, ⟨⟨row1365 h.agree (rest t A B), row1366 h.agree (rest t A B)⟩, ⟨row1463 h.agree (rest t A B), row1464 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1575 h.agree (rest t A B), row1576 h.agree (rest t A B)⟩, ⟨row1649 h.agree (rest t A B), row1650 h.agree (rest t A B)⟩⟩, ⟨⟨row1723 h.agree (rest t A B), row1724 h.agree (rest t A B)⟩, ⟨row1775 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1776 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row3149 h.agree (rest t A B), row3150 h.agree (rest t A B)⟩, ⟨row3211 h.agree (rest t A B), row3225 h.agree (rest t A B)⟩⟩, ⟨⟨row3226 h.agree (rest t A B), row3293 h.agree (rest t A B)⟩, ⟨row3294 h.agree (rest t A B), row3379 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3380 h.agree (rest t A B), row3449 h.agree (rest t A B)⟩, ⟨row3450 h.agree (rest t A B), row3541 h.agree (rest t A B)⟩⟩, ⟨⟨row3542 h.agree (rest t A B), row3617 h.agree (rest t A B)⟩, ⟨row3618 h.agree (rest t A B), row3751 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3752 h.agree (rest t A B), row3781 h.agree (rest t A B)⟩, ⟨row3782 h.agree (rest t A B), row3839 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3840 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4585 h.agree (rest t A B)⟩, ⟨row4586 h.agree (rest t A B), row4657 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4658 h.agree (rest t A B), row4745 h.agree (rest t A B)⟩, ⟨row4746 h.agree (rest t A B), row4748 h.agree (rest t A B)⟩⟩, ⟨⟨row4805 h.agree (rest t A B), row4806 h.agree (rest t A B)⟩, ⟨row4861 h.agree (rest t A B), row4862 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4869 h.agree (rest t A B), row4945 h.agree (rest t A B)⟩, ⟨row4946 h.agree (rest t A B), row5063 h.agree (rest t A B)⟩⟩, ⟨⟨row5064 h.agree (rest t A B), row5161 h.agree (rest t A B)⟩, ⟨row5162 h.agree (rest t A B), row5239 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row5240 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5241 h.agree (rest t A B)⟩, ⟨row5242 h.agree (rest t A B), row5243 h.agree (rest t A B)⟩⟩, ⟨⟨row5301 h.agree (rest t A B), row5309 h.agree (rest t A B)⟩, ⟨row5310 h.agree (rest t A B), row5325 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5351 h.agree (rest t A B), row5403 h.agree (rest t A B)⟩, ⟨row5404 h.agree (rest t A B), row5406 h.agree (rest t A B)⟩⟩, ⟨⟨row5407 h.agree (rest t A B), row5467 h.agree (rest t A B)⟩, ⟨row5468 h.agree (rest t A B), row5491 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row5527 h.agree (rest t A B), row5528 h.agree (rest t A B)⟩, ⟨row5529 h.agree (rest t A B), row5535 h.agree (rest t A B)⟩⟩, ⟨⟨row5619 h.agree (rest t A B), row5620 h.agree (rest t A B)⟩, ⟨row5641 h.agree (rest t A B), row5713 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5714 h.agree (rest t A B), row5817 h.agree (rest t A B)⟩, ⟨row5818 h.agree (rest t A B), row5829 h.agree (rest t A B)⟩⟩, ⟨⟨row5885 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5886 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5887 h.agree (rest t A B), row5888 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5947 h.agree (rest t A B), row5948 h.agree (rest t A B)⟩, ⟨row6049 h.agree (rest t A B), row6050 h.agree (rest t A B)⟩⟩, ⟨⟨row6131 h.agree (rest t A B), row6132 h.agree (rest t A B)⟩, ⟨row6225 h.agree (rest t A B), row6233 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6234 h.agree (rest t A B), row6295 h.agree (rest t A B)⟩, ⟨row6296 h.agree (rest t A B), row6311 h.agree (rest t A B)⟩⟩, ⟨⟨row6365 h.agree (rest t A B), row6389 h.agree (rest t A B)⟩, ⟨row6390 h.agree (rest t A B), row6475 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6476 h.agree (rest t A B), row6485 h.agree (rest t A B)⟩, ⟨row6545 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6546 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row7901 h.agree (rest t A B), row7902 h.agree (rest t A B)⟩, ⟨row7904 h.agree (rest t A B), row7953 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7964 h.agree (rest t A B), row7975 h.agree (rest t A B)⟩, ⟨row7976 h.agree (rest t A B), row8044 h.agree (rest t A B)⟩⟩, ⟨⟨row8045 h.agree (rest t A B), row8046 h.agree (rest t A B)⟩, ⟨row8111 h.agree (rest t A B), row8129 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8130 h.agree (rest t A B), row8201 h.agree (rest t A B)⟩, ⟨row8202 h.agree (rest t A B), row8205 h.agree (rest t A B)⟩⟩, ⟨⟨row8209 h.agree (rest t A B), row8210 h.agree (rest t A B)⟩, ⟨row8279 h.agree (rest t A B), row8293 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8294 h.agree (rest t A B), row8367 h.agree (rest t A B)⟩, ⟨row8369 h.agree (rest t A B), row8370 h.agree (rest t A B)⟩⟩, ⟨⟨row8381 h.agree (rest t A B), row8389 h.agree (rest t A B)⟩, ⟨row8390 h.agree (rest t A B), row8503 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8504 h.agree (rest t A B), row8505 h.agree (rest t A B)⟩, ⟨row8533 h.agree (rest t A B), row8534 h.agree (rest t A B)⟩⟩, ⟨⟨row8591 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8592 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10037 h.agree (rest t A B), row10038 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10105 h.agree (rest t A B), row10106 h.agree (rest t A B)⟩, ⟨row10147 h.agree (rest t A B), row10199 h.agree (rest t A B)⟩⟩, ⟨⟨row10200 h.agree (rest t A B), row10263 h.agree (rest t A B)⟩, ⟨row10264 h.agree (rest t A B), row10287 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10323 h.agree (rest t A B), row10327 h.agree (rest t A B)⟩, ⟨row10328 h.agree (rest t A B), row10415 h.agree (rest t A B)⟩⟩, ⟨⟨row10416 h.agree (rest t A B), row10437 h.agree (rest t A B)⟩, ⟨row10509 h.agree (rest t A B), row10519 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10520 h.agree (rest t A B), row10613 h.agree (rest t A B)⟩, ⟨row10614 h.agree (rest t A B), row10625 h.agree (rest t A B)⟩⟩, ⟨⟨row10681 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10682 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10687 h.agree (rest t A B), row10688 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10759 h.agree (rest t A B), row10760 h.agree (rest t A B)⟩, ⟨row10847 h.agree (rest t A B), row10848 h.agree (rest t A B)⟩⟩, ⟨⟨row10907 h.agree (rest t A B), row10908 h.agree (rest t A B)⟩, ⟨row10965 h.agree (rest t A B), row10966 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10969 h.agree (rest t A B), row11047 h.agree (rest t A B)⟩, ⟨row11048 h.agree (rest t A B), row11165 h.agree (rest t A B)⟩⟩, ⟨⟨row11170 h.agree (rest t A B), row11263 h.agree (rest t A B)⟩, ⟨row11264 h.agree (rest t A B), row11341 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row11342 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11343 h.agree (rest t A B)⟩, ⟨row11344 h.agree (rest t A B), row11403 h.agree (rest t A B)⟩⟩, ⟨⟨row11404 h.agree (rest t A B), row11413 h.agree (rest t A B)⟩, ⟨row11479 h.agree (rest t A B), row11480 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11561 h.agree (rest t A B), row11562 h.agree (rest t A B)⟩, ⟨row11577 h.agree (rest t A B), row11632 h.agree (rest t A B)⟩⟩, ⟨⟨row11633 h.agree (rest t A B), row11634 h.agree (rest t A B)⟩, ⟨row11635 h.agree (rest t A B), row11701 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row11702 h.agree (rest t A B), row11797 h.agree (rest t A B)⟩, ⟨row11798 h.agree (rest t A B), row11807 h.agree (rest t A B)⟩⟩, ⟨⟨row11905 h.agree (rest t A B), row11906 h.agree (rest t A B)⟩, ⟨row12001 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12002 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row12003 h.agree (rest t A B), row12011 h.agree (rest t A B)⟩, ⟨row12012 h.agree (rest t A B), row12079 h.agree (rest t A B)⟩⟩, ⟨⟨row12085 h.agree (rest t A B), row12086 h.agree (rest t A B)⟩, ⟨row12175 h.agree (rest t A B), row12181 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12182 h.agree (rest t A B), row12241 h.agree (rest t A B)⟩, ⟨row12242 h.agree (rest t A B), row12243 h.agree (rest t A B)⟩⟩, ⟨⟨row12309 h.agree (rest t A B), row12310 h.agree (rest t A B)⟩, ⟨row12342 h.agree (rest t A B), row12401 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12408 h.agree (rest t A B), row12422 h.agree (rest t A B)⟩, ⟨row12519 h.agree (rest t A B), row12524 h.agree (rest t A B)⟩⟩, ⟨⟨row12526 h.agree (rest t A B), row12527 h.agree (rest t A B)⟩, ⟨row12528 h.agree (rest t A B), row12532 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12593 h.agree (rest t A B), row12612 h.agree (rest t A B)⟩, ⟨row12613 h.agree (rest t A B), row12628 h.agree (rest t A B)⟩⟩, ⟨⟨row12687 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12688 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14479 h.agree (rest t A B), row14537 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14589 h.agree (rest t A B), row14667 h.agree (rest t A B)⟩, ⟨row14755 h.agree (rest t A B), row14831 h.agree (rest t A B)⟩⟩, ⟨⟨row14915 h.agree (rest t A B), row14989 h.agree (rest t A B)⟩, ⟨row15105 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16461 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16462 h.agree (rest t A B), row16521 h.agree (rest t A B)⟩, ⟨row16522 h.agree (rest t A B), row16571 h.agree (rest t A B)⟩⟩, ⟨⟨row16572 h.agree (rest t A B), row16659 h.agree (rest t A B)⟩, ⟨row16660 h.agree (rest t A B), row16729 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16730 h.agree (rest t A B), row16817 h.agree (rest t A B)⟩, ⟨row16818 h.agree (rest t A B), row16819 h.agree (rest t A B)⟩⟩, ⟨⟨row16883 h.agree (rest t A B), row16889 h.agree (rest t A B)⟩, ⟨row16892 h.agree (rest t A B), row16975 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16998 h.agree (rest t A B), row17059 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17060 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17061 h.agree (rest t A B)⟩⟩, ⟨⟨row17062 h.agree (rest t A B), row17121 h.agree (rest t A B)⟩, ⟨row17122 h.agree (rest t A B), row17189 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17190 h.agree (rest t A B), row17255 h.agree (rest t A B)⟩, ⟨row17256 h.agree (rest t A B), row17335 h.agree (rest t A B)⟩⟩, ⟨⟨row17336 h.agree (rest t A B), row17421 h.agree (rest t A B)⟩, ⟨row17422 h.agree (rest t A B), row17518 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17525 h.agree (rest t A B), row17589 h.agree (rest t A B)⟩, ⟨row17590 h.agree (rest t A B), row17675 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17676 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17677 h.agree (rest t A B)⟩, ⟨row17678 h.agree (rest t A B), row17737 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17738 h.agree (rest t A B), row17809 h.agree (rest t A B)⟩, ⟨row17810 h.agree (rest t A B), row17895 h.agree (rest t A B)⟩⟩, ⟨⟨row17896 h.agree (rest t A B), row17991 h.agree (rest t A B)⟩, ⟨row17992 h.agree (rest t A B), row18057 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18058 h.agree (rest t A B), row18134 h.agree (rest t A B)⟩, ⟨row18141 h.agree (rest t A B), row18205 h.agree (rest t A B)⟩⟩, ⟨⟨row18206 h.agree (rest t A B), row18291 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18292 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c18947 h⟩⟩⟩, ⟨⟨⟨c18948 h, c18949⟩, ⟨c18951, c18955⟩⟩, ⟨⟨c18963 h, c18965⟩, ⟨c18967, c18969⟩⟩⟩⟩, ⟨⟨⟨⟨c18971, c18978 h⟩, ⟨c18994 h, c18996⟩⟩, ⟨⟨c18998, c19000⟩, ⟨c19002, c19009 h⟩⟩⟩, ⟨⟨⟨c19010 h, c19011⟩, ⟨c19014, c19018⟩⟩, ⟨⟨c19025 h, c19027⟩, ⟨c19028, c19031⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c19032, c19040 h⟩, ⟨c19041 h, c19042⟩⟩, ⟨⟨c19056 h, c19058⟩, ⟨c19059, c19062⟩⟩⟩, ⟨⟨⟨c19063, c19067 h⟩, ⟨c19069 h, c19070⟩⟩, ⟨⟨c19071 h, c19073 h⟩, ⟨c19076 h, c19173⟩⟩⟩⟩, ⟨⟨⟨⟨c19174, c19176⟩, ⟨c19178, c19181 h⟩⟩, ⟨⟨c19182 h, c19183 h⟩, ⟨c19184, c19185⟩⟩⟩, ⟨⟨⟨c19187, c19189⟩, ⟨c19192 h, c19193 h⟩⟩, ⟨⟨c19194 h, c19242⟩, ⟨c19271, c19273⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c19275, c19279⟩, ⟨c19281, c19283⟩⟩, ⟨⟨c19286 h, c19289 h⟩, ⟨c19290 h, c19291 h⟩⟩⟩, ⟨⟨c19292 h, c19293 h⟩, c19294 h⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104376
