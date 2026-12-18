import Section6Pilot.Attach237304
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch02
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble237304
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask237304 Attach237304 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 567 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 570 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 573 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 576 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 579 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 582 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 585 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 588 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 591 => endFull t A B {0,1,2} {3,5,6} 4 3
  | 598 => ordFull t A {0,1,2} {3,5,6} 4 5
  | 599 => ordFull t A {0,1,2} {3,5,6} 4 6
  | 609 => ordFull t A {3,5,6} {0,1,2} 4 2
  | 610 => ordFull t B {3,5,6} {0,1,2} 4 2
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach237304.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach237304.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach237304.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach237304.val Selector.valuation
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

private theorem aux567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 567 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 567 (by decide)]
  rfl

private theorem aux570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 570 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 570 (by decide)]
  rfl

private theorem aux573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 573 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 573 (by decide)]
  rfl

private theorem aux576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 576 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 576 (by decide)]
  rfl

private theorem aux579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 579 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 579 (by decide)]
  rfl

private theorem aux582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 582 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 582 (by decide)]
  rfl

private theorem aux585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 585 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 585 (by decide)]
  rfl

private theorem aux588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 588 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 588 (by decide)]
  rfl

private theorem aux591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 591 ↔ endFull t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 591 (by decide)]
  rfl

private theorem aux598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 598 ↔ ordFull t A {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 598 (by decide)]
  rfl

private theorem aux599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 599 ↔ ordFull t A {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 599 (by decide)]
  rfl

private theorem aux609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 609 ↔ ordFull t A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 609 (by decide)]
  rfl

private theorem aux610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 610 ↔ ordFull t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach237304.val Selector.valuation
  rw [Membership.selector 610 (by decide)]
  rfl

private theorem c13858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 567 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux567.mpr h3)

private theorem c13860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 567 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux567.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 567 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux567.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c13864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 567 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux567.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 567 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux567.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c13873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 570 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux570.mpr h3)

private theorem c13874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 570 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux570.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 61 → ¬ v t A B 67 → ¬ v t A B 62 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c13889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 61 → ¬ v t A B 67 → ¬ v t A B 60 → ¬ v t A B 573 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux573.mpr h3)

private theorem c13890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 573 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux573.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 573 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux573.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 573 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux573.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c13894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 573 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux573.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c13895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 573 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux573.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 573 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux573.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c13904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 61 → ¬ v t A B 62 → ¬ v t A B 64 → ¬ v t A B 576 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux576.mpr h3)

private theorem c13905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 576 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux576.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 576 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux576.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 576 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux576.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c13908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 576 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux576.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c13910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 576 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux576.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 576 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux576.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c13912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 576 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux576.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c13919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c13920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 579 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux579.mpr h3)

private theorem c13922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 579 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux579.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 579 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux579.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c13926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 579 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux579.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 579 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux579.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c13935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 582 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux582.mpr h3)

private theorem c13936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 582 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux582.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 582 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux582.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 582 → ¬ v t A B 31 → False := by
  intro p deny
  exact deny ((litPat false 30 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux582.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c13939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 582 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux582.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c13941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 582 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux582.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 582 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux582.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c13943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 582 → ¬ v t A B 19 → False := by
  intro p deny
  exact deny ((litPat false 18 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux582.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c13950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 63 → ¬ v t A B 65 → ¬ v t A B 66 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c13951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 63 → ¬ v t A B 65 → ¬ v t A B 60 → ¬ v t A B 585 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux585.mpr h3)

private theorem c13952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 585 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux585.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 585 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux585.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 585 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux585.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c13957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 585 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux585.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 585 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux585.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c13966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 63 → ¬ v t A B 66 → ¬ v t A B 64 → ¬ v t A B 588 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux588.mpr h3)

private theorem c13967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 588 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux588.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 588 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux588.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c13981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 11 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((litPat false 10 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c13983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 70 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 3, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((litPat true 10 [0, 0, 1, 2, 1, 2, 2] (TradeIndex.face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c13985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c13986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 60 → ¬ v t A B 66 → ¬ v t A B 62 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c13989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 591 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux591.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 598 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := ((aux598.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 35 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := ((aux599.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 35 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 1 → ¬ v t A B 591 → ¬ v t A B 598 → ¬ v t A B 599 → ¬ v t A B 9 → False := by
  intro p na591 na598 na599 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 237304 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 237304 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na591 (aux591.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 237304 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na598 (aux598.mpr hand)
    · exact na599 (aux599.mpr hand)

private theorem c14083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 609 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := (aux609.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 609 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux609.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 609 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux609.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 609 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux609.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 1 → ¬ v t A B 609 → ¬ v t A B 36 → False := by
  intro p na609 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 35 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na609 (aux609.mpr hand)

private theorem c14092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 1 → ¬ v t A B 609 → ¬ v t A B 26 → False := by
  intro p na609 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 25 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na609 (aux609.mpr hand)

private theorem c14093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 1 → ¬ v t A B 609 → ¬ v t A B 16 → False := by
  intro p na609 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na609 (aux609.mpr hand)

private theorem c14094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := (aux610.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 68 → False := by
  intro p deny
  have mem := ((aux610.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := ((aux610.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := ((aux610.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c14102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 60 → ¬ v t A B 610 → ¬ v t A B 95 → False := by
  intro p na610 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 35 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na610 (aux610.mpr hand)

private theorem c14103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 60 → ¬ v t A B 610 → ¬ v t A B 85 → False := by
  intro p na610 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 25 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na610 (aux610.mpr hand)

private theorem c14104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 60 → ¬ v t A B 610 → ¬ v t A B 75 → False := by
  intro p na610 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 4 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na610 (aux610.mpr hand)

private theorem c14199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 5 → ¬ v t A B 40 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 39 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true) j hj)

private theorem c14200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 5 → ¬ v t A B 30 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true) j hj)

private theorem c14201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 5 → ¬ v t A B 20 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 19 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true) j hj)

private theorem c14202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 64 → ¬ v t A B 99 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 39 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true) j hj)

private theorem c14203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 64 → ¬ v t A B 89 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true) j hj)

private theorem c14204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237304) : v t A B 64 → ¬ v t A B 79 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 19 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237304 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237304 3 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 237304 i j = true) : False := by
  have agree : Realizes G t 237304 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 237304 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R237304.unsat (v t A B) (show R237304.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 5 (by decide), no 6 (by decide)⟩, ⟨no 7 (by decide), no 8 (by decide)⟩⟩⟩, ⟨⟨⟨no 15 (by decide), no 16 (by decide)⟩, ⟨no 18 (by decide), no 19 (by decide)⟩⟩, ⟨⟨no 20 (by decide), no 22 (by decide)⟩, ⟨no 25 (by decide), no 26 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 27 (by decide), no 28 (by decide)⟩, ⟨no 29 (by decide), no 30 (by decide)⟩⟩, ⟨⟨no 31 (by decide), no 32 (by decide)⟩, ⟨no 35 (by decide), no 36 (by decide)⟩⟩⟩, ⟨⟨⟨no 37 (by decide), no 38 (by decide)⟩, ⟨no 39 (by decide), no 40 (by decide)⟩⟩, ⟨⟨no 41 (by decide), no 42 (by decide)⟩, ⟨row277 h.agree (rest t A B), row281 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row283 h.agree (rest t A B), row284 h.agree (rest t A B)⟩, ⟨row288 h.agree (rest t A B), row333 h.agree (rest t A B)⟩⟩, ⟨⟨row334 h.agree (rest t A B), row337 h.agree (rest t A B)⟩, ⟨row340 h.agree (rest t A B), row377 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row378 h.agree (rest t A B), row389 h.agree (rest t A B)⟩, ⟨row392 h.agree (rest t A B), row433 h.agree (rest t A B)⟩⟩, ⟨⟨row434 h.agree (rest t A B), row453 h.agree (rest t A B)⟩, ⟨row458 h.agree (rest t A B), row495 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row503 h.agree (rest t A B), row509 h.agree (rest t A B)⟩, ⟨row510 h.agree (rest t A B), row520 h.agree (rest t A B)⟩⟩, ⟨⟨row599 h.agree (rest t A B), row600 h.agree (rest t A B)⟩, ⟨row619 h.agree (rest t A B), row624 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row659 h.agree (rest t A B), row660 h.agree (rest t A B)⟩, ⟨row667 h.agree (rest t A B), row670 h.agree (rest t A B)⟩⟩, ⟨⟨row729 h.agree (rest t A B), row730 h.agree (rest t A B)⟩, ⟨row733 h.agree (rest t A B), row736 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row773 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row774 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row775 h.agree (rest t A B), row776 h.agree (rest t A B)⟩⟩, ⟨⟨row839 h.agree (rest t A B), row840 h.agree (rest t A B)⟩, ⟨row885 h.agree (rest t A B), row886 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row925 h.agree (rest t A B), row926 h.agree (rest t A B)⟩, ⟨row927 h.agree (rest t A B), row928 h.agree (rest t A B)⟩⟩, ⟨⟨row981 h.agree (rest t A B), row983 h.agree (rest t A B)⟩, ⟨row984 h.agree (rest t A B), row997 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1067 h.agree (rest t A B), row1068 h.agree (rest t A B)⟩, ⟨row1069 h.agree (rest t A B), row1123 h.agree (rest t A B)⟩⟩, ⟨⟨row1133 h.agree (rest t A B), row1134 h.agree (rest t A B)⟩, ⟨row1197 h.agree (rest t A B), row1198 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1243 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1244 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1763 h.agree (rest t A B), row1764 h.agree (rest t A B)⟩⟩, ⟨⟨row1803 h.agree (rest t A B), row1804 h.agree (rest t A B)⟩, ⟨row1871 h.agree (rest t A B), row1872 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1935 h.agree (rest t A B), row1936 h.agree (rest t A B)⟩, ⟨row1997 h.agree (rest t A B), row1998 h.agree (rest t A B)⟩⟩, ⟨⟨row2063 h.agree (rest t A B), row2064 h.agree (rest t A B)⟩, ⟨row2127 h.agree (rest t A B), row2128 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2233 h.agree (rest t A B), row2234 h.agree (rest t A B)⟩, ⟨row2299 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2300 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2301 h.agree (rest t A B), row2302 h.agree (rest t A B)⟩, ⟨row2343 h.agree (rest t A B), row2344 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2413 h.agree (rest t A B), row2414 h.agree (rest t A B)⟩, ⟨row2463 h.agree (rest t A B), row2464 h.agree (rest t A B)⟩⟩, ⟨⟨row2523 h.agree (rest t A B), row2524 h.agree (rest t A B)⟩, ⟨row2575 h.agree (rest t A B), row2576 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2639 h.agree (rest t A B), row2640 h.agree (rest t A B)⟩, ⟨row2737 h.agree (rest t A B), row2738 h.agree (rest t A B)⟩⟩, ⟨⟨row2803 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2804 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2805 h.agree (rest t A B), row2806 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2847 h.agree (rest t A B), row2848 h.agree (rest t A B)⟩, ⟨row2917 h.agree (rest t A B), row2918 h.agree (rest t A B)⟩⟩, ⟨⟨row2967 h.agree (rest t A B), row2968 h.agree (rest t A B)⟩, ⟨row3028 h.agree (rest t A B), row3031 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3079 h.agree (rest t A B), row3080 h.agree (rest t A B)⟩, ⟨row3143 h.agree (rest t A B), row3144 h.agree (rest t A B)⟩⟩, ⟨⟨row3241 h.agree (rest t A B), row3242 h.agree (rest t A B)⟩, ⟨row3307 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3308 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row3309 h.agree (rest t A B), row3310 h.agree (rest t A B)⟩, ⟨row3355 h.agree (rest t A B), row3356 h.agree (rest t A B)⟩⟩, ⟨⟨row3357 h.agree (rest t A B), row3367 h.agree (rest t A B)⟩, ⟨row3368 h.agree (rest t A B), row3429 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3430 h.agree (rest t A B), row3431 h.agree (rest t A B)⟩, ⟨row3432 h.agree (rest t A B), row3476 h.agree (rest t A B)⟩⟩, ⟨⟨row3489 h.agree (rest t A B), row3490 h.agree (rest t A B)⟩, ⟨row3529 h.agree (rest t A B), row3530 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3534 h.agree (rest t A B), row3535 h.agree (rest t A B)⟩, ⟨row3537 h.agree (rest t A B), row3538 h.agree (rest t A B)⟩⟩, ⟨⟨row3590 h.agree (rest t A B), row3603 h.agree (rest t A B)⟩, ⟨row3604 h.agree (rest t A B), row3645 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3646 h.agree (rest t A B), row3733 h.agree (rest t A B)⟩, ⟨row3734 h.agree (rest t A B), row3735 h.agree (rest t A B)⟩⟩, ⟨⟨row3745 h.agree (rest t A B), row3746 h.agree (rest t A B)⟩, ⟨row3763 h.agree (rest t A B), row3799 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row3800 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3802 h.agree (rest t A B)⟩, ⟨row3848 h.agree (rest t A B), row3849 h.agree (rest t A B)⟩⟩, ⟨⟨row3850 h.agree (rest t A B), row3910 h.agree (rest t A B)⟩, ⟨row3950 h.agree (rest t A B), row4012 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4024 h.agree (rest t A B), row4072 h.agree (rest t A B)⟩, ⟨row4122 h.agree (rest t A B), row4201 h.agree (rest t A B)⟩⟩, ⟨⟨row4204 h.agree (rest t A B), row4276 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4277 h.agree (rest t A B), row4278 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4325 h.agree (rest t A B), row4326 h.agree (rest t A B)⟩, ⟨row4383 h.agree (rest t A B), row4386 h.agree (rest t A B)⟩⟩, ⟨⟨row4425 h.agree (rest t A B), row4426 h.agree (rest t A B)⟩, ⟨row4488 h.agree (rest t A B), row4489 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4548 h.agree (rest t A B), row4561 h.agree (rest t A B)⟩, ⟨row4597 h.agree (rest t A B), row4598 h.agree (rest t A B)⟩⟩, ⟨⟨row4677 h.agree (rest t A B), row4680 h.agree (rest t A B)⟩, ⟨row4751 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4752 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row4754 h.agree (rest t A B), row4756 h.agree (rest t A B)⟩, ⟨row4808 h.agree (rest t A B), row4810 h.agree (rest t A B)⟩⟩, ⟨⟨row4874 h.agree (rest t A B), row4876 h.agree (rest t A B)⟩, ⟨row4920 h.agree (rest t A B), row4922 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4970 h.agree (rest t A B), row5032 h.agree (rest t A B)⟩, ⟨row5036 h.agree (rest t A B), row5038 h.agree (rest t A B)⟩⟩, ⟨⟨row5040 h.agree (rest t A B), row5102 h.agree (rest t A B)⟩, ⟨row5152 h.agree (rest t A B), row5154 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5228 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5747 h.agree (rest t A B)⟩, ⟨row5748 h.agree (rest t A B), row5787 h.agree (rest t A B)⟩⟩, ⟨⟨row5788 h.agree (rest t A B), row5855 h.agree (rest t A B)⟩, ⟨row5856 h.agree (rest t A B), row5919 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5920 h.agree (rest t A B), row5981 h.agree (rest t A B)⟩, ⟨row5982 h.agree (rest t A B), row6047 h.agree (rest t A B)⟩⟩, ⟨⟨row6048 h.agree (rest t A B), row6051 h.agree (rest t A B)⟩, ⟨row6111 h.agree (rest t A B), row6112 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6217 h.agree (rest t A B), row6218 h.agree (rest t A B)⟩, ⟨row6253 h.agree (rest t A B), row6283 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6284 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6285 h.agree (rest t A B)⟩, ⟨row6286 h.agree (rest t A B), row6327 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6328 h.agree (rest t A B), row6395 h.agree (rest t A B)⟩, ⟨row6397 h.agree (rest t A B), row6398 h.agree (rest t A B)⟩⟩, ⟨⟨row6447 h.agree (rest t A B), row6448 h.agree (rest t A B)⟩, ⟨row6507 h.agree (rest t A B), row6508 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row6559 h.agree (rest t A B), row6560 h.agree (rest t A B)⟩, ⟨row6623 h.agree (rest t A B), row6624 h.agree (rest t A B)⟩⟩, ⟨⟨row6721 h.agree (rest t A B), row6722 h.agree (rest t A B)⟩, ⟨row6787 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6788 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row6789 h.agree (rest t A B), row6790 h.agree (rest t A B)⟩, ⟨row6831 h.agree (rest t A B), row6832 h.agree (rest t A B)⟩⟩, ⟨⟨row6899 h.agree (rest t A B), row6901 h.agree (rest t A B)⟩, ⟨row6902 h.agree (rest t A B), row6951 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6952 h.agree (rest t A B), row7011 h.agree (rest t A B)⟩, ⟨row7016 h.agree (rest t A B), row7063 h.agree (rest t A B)⟩⟩, ⟨⟨row7064 h.agree (rest t A B), row7127 h.agree (rest t A B)⟩, ⟨row7136 h.agree (rest t A B), row7225 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7226 h.agree (rest t A B), row7291 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7292 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7293 h.agree (rest t A B)⟩⟩, ⟨⟨row7294 h.agree (rest t A B), row7339 h.agree (rest t A B)⟩, ⟨row7340 h.agree (rest t A B), row7341 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7342 h.agree (rest t A B), row7347 h.agree (rest t A B)⟩, ⟨row7348 h.agree (rest t A B), row7413 h.agree (rest t A B)⟩⟩, ⟨⟨row7414 h.agree (rest t A B), row7459 h.agree (rest t A B)⟩, ⟨row7460 h.agree (rest t A B), row7471 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7472 h.agree (rest t A B), row7513 h.agree (rest t A B)⟩, ⟨row7514 h.agree (rest t A B), row7515 h.agree (rest t A B)⟩⟩, ⟨⟨row7520 h.agree (rest t A B), row7573 h.agree (rest t A B)⟩, ⟨row7574 h.agree (rest t A B), row7585 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7586 h.agree (rest t A B), row7629 h.agree (rest t A B)⟩, ⟨row7630 h.agree (rest t A B), row7717 h.agree (rest t A B)⟩⟩, ⟨⟨row7718 h.agree (rest t A B), row7719 h.agree (rest t A B)⟩, ⟨row7720 h.agree (rest t A B), row7725 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7726 h.agree (rest t A B), row7783 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7784 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7785 h.agree (rest t A B)⟩⟩, ⟨⟨row7833 h.agree (rest t A B), row7891 h.agree (rest t A B)⟩, ⟨row7933 h.agree (rest t A B), row7995 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8055 h.agree (rest t A B), row8105 h.agree (rest t A B)⟩, ⟨row8185 h.agree (rest t A B), row8259 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row8261 h.agree (rest t A B), row8307 h.agree (rest t A B)⟩, ⟨row8367 h.agree (rest t A B), row8409 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8473 h.agree (rest t A B), row8531 h.agree (rest t A B)⟩, ⟨row8581 h.agree (rest t A B), row8663 h.agree (rest t A B)⟩⟩, ⟨⟨row8735 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8737 h.agree (rest t A B)⟩, ⟨row8739 h.agree (rest t A B), row8791 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8793 h.agree (rest t A B), row8857 h.agree (rest t A B)⟩, ⟨row8859 h.agree (rest t A B), row8903 h.agree (rest t A B)⟩⟩, ⟨⟨row8905 h.agree (rest t A B), row8953 h.agree (rest t A B)⟩, ⟨row9015 h.agree (rest t A B), row9021 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9085 h.agree (rest t A B), row9137 h.agree (rest t A B)⟩, ⟨row9211 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10609 h.agree (rest t A B)⟩⟩, ⟨⟨row10610 h.agree (rest t A B), row10665 h.agree (rest t A B)⟩, ⟨row10666 h.agree (rest t A B), row10705 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10706 h.agree (rest t A B), row10761 h.agree (rest t A B)⟩, ⟨row10762 h.agree (rest t A B), row10823 h.agree (rest t A B)⟩⟩, ⟨⟨row10824 h.agree (rest t A B), row10879 h.agree (rest t A B)⟩, ⟨row10880 h.agree (rest t A B), row10941 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10942 h.agree (rest t A B), row10995 h.agree (rest t A B)⟩, ⟨row10996 h.agree (rest t A B), row11093 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11094 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11097 h.agree (rest t A B)⟩, ⟨row11098 h.agree (rest t A B), row11153 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11154 h.agree (rest t A B), row11193 h.agree (rest t A B)⟩, ⟨row11194 h.agree (rest t A B), row11248 h.agree (rest t A B)⟩⟩, ⟨⟨row11249 h.agree (rest t A B), row11250 h.agree (rest t A B)⟩, ⟨row11311 h.agree (rest t A B), row11312 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11367 h.agree (rest t A B), row11368 h.agree (rest t A B)⟩, ⟨row11429 h.agree (rest t A B), row11430 h.agree (rest t A B)⟩⟩, ⟨⟨row11483 h.agree (rest t A B), row11484 h.agree (rest t A B)⟩, ⟨row11581 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11582 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row11583 h.agree (rest t A B), row11584 h.agree (rest t A B)⟩, ⟨row11637 h.agree (rest t A B), row11638 h.agree (rest t A B)⟩⟩, ⟨⟨row11677 h.agree (rest t A B), row11678 h.agree (rest t A B)⟩, ⟨row11731 h.agree (rest t A B), row11732 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11791 h.agree (rest t A B), row11792 h.agree (rest t A B)⟩, ⟨row11845 h.agree (rest t A B), row11846 h.agree (rest t A B)⟩⟩, ⟨⟨row11905 h.agree (rest t A B), row11906 h.agree (rest t A B)⟩, ⟨row11957 h.agree (rest t A B), row11958 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12053 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12054 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12056 h.agree (rest t A B), row12057 h.agree (rest t A B)⟩⟩, ⟨⟨row12107 h.agree (rest t A B), row12108 h.agree (rest t A B)⟩, ⟨row12151 h.agree (rest t A B), row12152 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12205 h.agree (rest t A B), row12206 h.agree (rest t A B)⟩, ⟨row12263 h.agree (rest t A B), row12264 h.agree (rest t A B)⟩⟩, ⟨⟨row12317 h.agree (rest t A B), row12320 h.agree (rest t A B)⟩, ⟨row12375 h.agree (rest t A B), row12382 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12433 h.agree (rest t A B), row12452 h.agree (rest t A B)⟩, ⟨row12511 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12512 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13421 h.agree (rest t A B), row13422 h.agree (rest t A B)⟩, ⟨row13499 h.agree (rest t A B), row13506 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13561 h.agree (rest t A B), row13564 h.agree (rest t A B)⟩, ⟨row13605 h.agree (rest t A B), row13606 h.agree (rest t A B)⟩⟩, ⟨⟨row13663 h.agree (rest t A B), row13664 h.agree (rest t A B)⟩, ⟨row13705 h.agree (rest t A B), row13708 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13765 h.agree (rest t A B), row13766 h.agree (rest t A B)⟩, ⟨row13809 h.agree (rest t A B), row13810 h.agree (rest t A B)⟩⟩, ⟨⟨row13855 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13856 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c13858 h, c13860⟩⟩⟩, ⟨⟨⟨c13861, c13864⟩, ⟨c13865, c13873 h⟩⟩, ⟨⟨c13874, c13888 h⟩, ⟨c13889 h, c13890⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c13891, c13892⟩, ⟨c13894, c13895⟩⟩, ⟨⟨c13896, c13904 h⟩, ⟨c13905, c13906⟩⟩⟩, ⟨⟨⟨c13907, c13908⟩, ⟨c13910, c13911⟩⟩, ⟨⟨c13912, c13919 h⟩, ⟨c13920 h, c13922⟩⟩⟩⟩, ⟨⟨⟨⟨c13923, c13926⟩, ⟨c13927, c13935 h⟩⟩, ⟨⟨c13936, c13937⟩, ⟨c13938, c13939⟩⟩⟩, ⟨⟨⟨c13941, c13942⟩, ⟨c13943, c13950 h⟩⟩, ⟨⟨c13951 h, c13952⟩, ⟨c13953, c13954⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c13957, c13958⟩, ⟨c13966 h, c13967⟩⟩, ⟨⟨c13971, c13981 h⟩, ⟨c13983 h, c13985 h⟩⟩⟩, ⟨⟨⟨c13986 h, c13989⟩, ⟨c14018, c14026⟩⟩, ⟨⟨c14033 h, c14083⟩, ⟨c14084, c14086⟩⟩⟩⟩, ⟨⟨⟨⟨c14088, c14091 h⟩, ⟨c14092 h, c14093 h⟩⟩, ⟨⟨c14094, c14095⟩, ⟨c14097, c14099⟩⟩⟩, ⟨⟨⟨c14102 h, c14103 h⟩, ⟨c14104 h, c14199 h⟩⟩, ⟨⟨c14200 h, c14201 h⟩, ⟨c14202 h, c14203 h⟩⟩⟩⟩⟩⟩⟩⟩⟩, c14204 h⟩)
#print axioms exclude
end Section6Pilot.Assemble237304
