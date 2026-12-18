import Section6Pilot.Attach106488
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch02
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106488
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106488 Attach106488 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 527 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 530 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 533 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 536 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 539 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 542 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 545 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach106488.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach106488.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach106488.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach106488.val Selector.valuation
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

private theorem aux527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 527 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach106488.val Selector.valuation
  rw [Membership.selector 527 (by decide)]
  rfl

private theorem aux530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 530 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach106488.val Selector.valuation
  rw [Membership.selector 530 (by decide)]
  rfl

private theorem aux533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 533 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach106488.val Selector.valuation
  rw [Membership.selector 533 (by decide)]
  rfl

private theorem aux536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 536 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach106488.val Selector.valuation
  rw [Membership.selector 536 (by decide)]
  rfl

private theorem aux539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 539 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach106488.val Selector.valuation
  rw [Membership.selector 539 (by decide)]
  rfl

private theorem aux542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 542 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach106488.val Selector.valuation
  rw [Membership.selector 542 (by decide)]
  rfl

private theorem aux545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 545 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach106488.val Selector.valuation
  rw [Membership.selector 545 (by decide)]
  rfl

private theorem c11905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c11906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 527 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux527.mpr h3)

private theorem c11907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c11908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c11909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat false 25 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c11912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat false 34 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c11913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 25 → False := by
  intro p deny
  exact deny ((litPat false 24 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c11921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 530 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux530.mpr h3)

private theorem c11925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 530 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux530.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c11929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 530 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux530.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c11936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 57 → ¬ v t A B 63 → ¬ v t A B 58 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c11937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 57 → ¬ v t A B 63 → ¬ v t A B 56 → ¬ v t A B 533 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux533.mpr h3)

private theorem c11938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c11939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c11940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c11942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c11943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat true 34 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c11944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat true 24 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c11952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 57 → ¬ v t A B 58 → ¬ v t A B 60 → ¬ v t A B 536 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux536.mpr h3)

private theorem c11953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 536 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux536.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c11967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c11968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 539 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux539.mpr h3)

private theorem c11969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 539 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux539.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c11970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 539 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux539.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c11971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 539 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux539.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c11972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 539 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat false 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux539.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c11973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 539 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux539.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c11974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 539 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux539.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c11975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 539 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux539.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c11976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 539 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux539.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c11983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 542 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux542.mpr h3)

private theorem c11984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 542 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux542.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c11985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 542 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux542.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c11986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 542 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux542.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c11988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 542 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux542.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c11989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 542 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux542.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c11990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 542 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux542.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c11999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 59 → ¬ v t A B 61 → ¬ v t A B 56 → ¬ v t A B 545 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux545.mpr h3)

private theorem c12000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 545 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux545.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c12001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 545 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux545.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c12002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 545 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux545.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c12003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 545 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux545.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c12004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 545 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux545.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c12005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 545 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux545.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c12006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 545 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux545.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c12007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 545 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux545.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c12127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 1 → ¬ v t A B 34 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 33 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true) j hj)

private theorem c12128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 1 → ¬ v t A B 24 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true) j hj)

private theorem c12129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 1 → ¬ v t A B 12 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true) j hj)

private theorem c12130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 56 → ¬ v t A B 89 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 33 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true) j hj)

private theorem c12131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 56 → ¬ v t A B 79 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true) j hj)

private theorem c12132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 56 → ¬ v t A B 67 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 4 j = true) j hj)

private theorem c12227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 5 → ¬ v t A B 38 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 37 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true) j hj)

private theorem c12228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 5 → ¬ v t A B 28 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 27 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true) j hj)

private theorem c12229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 5 → ¬ v t A B 17 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true) j hj)

private theorem c12230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 60 → ¬ v t A B 93 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 37 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true) j hj)

private theorem c12231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 60 → ¬ v t A B 83 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 27 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true) j hj)

private theorem c12232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106488) : v t A B 60 → ¬ v t A B 72 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106488 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106488 3 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106488 i j = true) : False := by
  have agree : Realizes G t 106488 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106488 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R106488.unsat (v t A B) (show R106488.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 11 (by decide), no 12 (by decide)⟩, ⟨no 15 (by decide), no 16 (by decide)⟩⟩, ⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨no 23 (by decide), no 24 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 25 (by decide), no 26 (by decide)⟩, ⟨no 27 (by decide), no 28 (by decide)⟩⟩, ⟨⟨no 29 (by decide), no 33 (by decide)⟩, ⟨no 34 (by decide), no 35 (by decide)⟩⟩⟩, ⟨⟨⟨no 36 (by decide), no 37 (by decide)⟩, ⟨no 38 (by decide), no 39 (by decide)⟩⟩, ⟨⟨row259 h.agree (rest t A B), row260 h.agree (rest t A B)⟩, ⟨row264 h.agree (rest t A B), row265 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row315 h.agree (rest t A B), row316 h.agree (rest t A B)⟩, ⟨row359 h.agree (rest t A B), row360 h.agree (rest t A B)⟩⟩, ⟨⟨row413 h.agree (rest t A B), row414 h.agree (rest t A B)⟩, ⟨row472 h.agree (rest t A B), row473 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row474 h.agree (rest t A B), row478 h.agree (rest t A B)⟩, ⟨row484 h.agree (rest t A B), row486 h.agree (rest t A B)⟩⟩, ⟨⟨row491 h.agree (rest t A B), row502 h.agree (rest t A B)⟩, ⟨row571 h.agree (rest t A B), row572 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row629 h.agree (rest t A B), row630 h.agree (rest t A B)⟩, ⟨row631 h.agree (rest t A B), row632 h.agree (rest t A B)⟩⟩, ⟨⟨row693 h.agree (rest t A B), row694 h.agree (rest t A B)⟩, ⟨row737 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row738 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row739 h.agree (rest t A B), row740 h.agree (rest t A B)⟩, ⟨row741 h.agree (rest t A B), row742 h.agree (rest t A B)⟩⟩, ⟨⟨row745 h.agree (rest t A B), row795 h.agree (rest t A B)⟩, ⟨row796 h.agree (rest t A B), row802 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row803 h.agree (rest t A B), row804 h.agree (rest t A B)⟩, ⟨row839 h.agree (rest t A B), row840 h.agree (rest t A B)⟩⟩, ⟨⟨row853 h.agree (rest t A B), row854 h.agree (rest t A B)⟩, ⟨row891 h.agree (rest t A B), row892 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row910 h.agree (rest t A B), row913 h.agree (rest t A B)⟩, ⟨row914 h.agree (rest t A B), row952 h.agree (rest t A B)⟩⟩, ⟨⟨row953 h.agree (rest t A B), row957 h.agree (rest t A B)⟩, ⟨row958 h.agree (rest t A B), row965 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row969 h.agree (rest t A B), row981 h.agree (rest t A B)⟩, ⟨row1049 h.agree (rest t A B), row1050 h.agree (rest t A B)⟩⟩, ⟨⟨row1051 h.agree (rest t A B), row1068 h.agree (rest t A B)⟩, ⟨row1071 h.agree (rest t A B), row1072 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1109 h.agree (rest t A B), row1110 h.agree (rest t A B)⟩, ⟨row1127 h.agree (rest t A B), row1128 h.agree (rest t A B)⟩⟩, ⟨⟨row1173 h.agree (rest t A B), row1174 h.agree (rest t A B)⟩, ⟨row1180 h.agree (rest t A B), row1181 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1182 h.agree (rest t A B), row1217 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1218 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1693 h.agree (rest t A B)⟩⟩, ⟨⟨row1694 h.agree (rest t A B), row1733 h.agree (rest t A B)⟩, ⟨row1734 h.agree (rest t A B), row1801 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1802 h.agree (rest t A B), row1845 h.agree (rest t A B)⟩, ⟨row1846 h.agree (rest t A B), row1897 h.agree (rest t A B)⟩⟩, ⟨⟨row1904 h.agree (rest t A B), row1907 h.agree (rest t A B)⟩, ⟨row1953 h.agree (rest t A B), row1954 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2007 h.agree (rest t A B), row2012 h.agree (rest t A B)⟩, ⟨row2020 h.agree (rest t A B), row2024 h.agree (rest t A B)⟩⟩, ⟨⟨row2035 h.agree (rest t A B), row2102 h.agree (rest t A B)⟩, ⟨row2103 h.agree (rest t A B), row2104 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2167 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2168 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2169 h.agree (rest t A B), row2170 h.agree (rest t A B)⟩⟩, ⟨⟨row2210 h.agree (rest t A B), row2211 h.agree (rest t A B)⟩, ⟨row2212 h.agree (rest t A B), row2279 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2280 h.agree (rest t A B), row2323 h.agree (rest t A B)⟩, ⟨row2324 h.agree (rest t A B), row2377 h.agree (rest t A B)⟩⟩, ⟨⟨row2378 h.agree (rest t A B), row2383 h.agree (rest t A B)⟩, ⟨row2387 h.agree (rest t A B), row2388 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2427 h.agree (rest t A B), row2428 h.agree (rest t A B)⟩, ⟨row2485 h.agree (rest t A B), row2486 h.agree (rest t A B)⟩⟩, ⟨⟨row2490 h.agree (rest t A B), row2503 h.agree (rest t A B)⟩, ⟨row2504 h.agree (rest t A B), row2513 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2577 h.agree (rest t A B), row2578 h.agree (rest t A B)⟩, ⟨row2579 h.agree (rest t A B), row2580 h.agree (rest t A B)⟩⟩, ⟨⟨row2639 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2640 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2641 h.agree (rest t A B), row2642 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2683 h.agree (rest t A B), row2684 h.agree (rest t A B)⟩, ⟨row2751 h.agree (rest t A B), row2752 h.agree (rest t A B)⟩⟩, ⟨⟨row2795 h.agree (rest t A B), row2796 h.agree (rest t A B)⟩, ⟨row2849 h.agree (rest t A B), row2852 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2854 h.agree (rest t A B), row2859 h.agree (rest t A B)⟩, ⟨row2860 h.agree (rest t A B), row2899 h.agree (rest t A B)⟩⟩, ⟨⟨row2900 h.agree (rest t A B), row2957 h.agree (rest t A B)⟩, ⟨row2962 h.agree (rest t A B), row2970 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2985 h.agree (rest t A B), row3049 h.agree (rest t A B)⟩, ⟨row3050 h.agree (rest t A B), row3051 h.agree (rest t A B)⟩⟩, ⟨⟨row3052 h.agree (rest t A B), row3111 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3112 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3119 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3179 h.agree (rest t A B), row3225 h.agree (rest t A B)⟩, ⟨row3279 h.agree (rest t A B), row3323 h.agree (rest t A B)⟩⟩, ⟨⟨row3387 h.agree (rest t A B), row3433 h.agree (rest t A B)⟩, ⟨row3549 h.agree (rest t A B), row3593 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row3595 h.agree (rest t A B), row3635 h.agree (rest t A B)⟩, ⟨row3637 h.agree (rest t A B), row3661 h.agree (rest t A B)⟩⟩, ⟨⟨row3703 h.agree (rest t A B), row3705 h.agree (rest t A B)⟩, ⟨row3749 h.agree (rest t A B), row3809 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3853 h.agree (rest t A B), row3927 h.agree (rest t A B)⟩, ⟨row4003 h.agree (rest t A B), row4005 h.agree (rest t A B)⟩⟩, ⟨⟨row4065 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4067 h.agree (rest t A B)⟩, ⟨row4107 h.agree (rest t A B), row4175 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4221 h.agree (rest t A B), row4285 h.agree (rest t A B)⟩, ⟨row4325 h.agree (rest t A B), row4409 h.agree (rest t A B)⟩⟩, ⟨⟨row4475 h.agree (rest t A B), row4537 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4993 h.agree (rest t A B), row4994 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5035 h.agree (rest t A B), row5036 h.agree (rest t A B)⟩, ⟨row5049 h.agree (rest t A B), row5103 h.agree (rest t A B)⟩⟩, ⟨⟨row5104 h.agree (rest t A B), row5147 h.agree (rest t A B)⟩, ⟨row5148 h.agree (rest t A B), row5157 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5201 h.agree (rest t A B), row5205 h.agree (rest t A B)⟩, ⟨row5206 h.agree (rest t A B), row5210 h.agree (rest t A B)⟩⟩, ⟨⟨row5257 h.agree (rest t A B), row5258 h.agree (rest t A B)⟩, ⟨row5267 h.agree (rest t A B), row5313 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5318 h.agree (rest t A B), row5325 h.agree (rest t A B)⟩, ⟨row5326 h.agree (rest t A B), row5401 h.agree (rest t A B)⟩⟩, ⟨⟨row5402 h.agree (rest t A B), row5415 h.agree (rest t A B)⟩, ⟨row5461 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5462 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row5465 h.agree (rest t A B), row5466 h.agree (rest t A B)⟩, ⟨row5507 h.agree (rest t A B), row5508 h.agree (rest t A B)⟩⟩, ⟨⟨row5571 h.agree (rest t A B), row5572 h.agree (rest t A B)⟩, ⟨row5615 h.agree (rest t A B), row5616 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5663 h.agree (rest t A B), row5664 h.agree (rest t A B)⟩, ⟨row5672 h.agree (rest t A B), row5709 h.agree (rest t A B)⟩⟩, ⟨⟨row5710 h.agree (rest t A B), row5773 h.agree (rest t A B)⟩, ⟨row5774 h.agree (rest t A B), row5777 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5778 h.agree (rest t A B), row5853 h.agree (rest t A B)⟩, ⟨row5855 h.agree (rest t A B), row5856 h.agree (rest t A B)⟩⟩, ⟨⟨row5919 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5920 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5923 h.agree (rest t A B), row5924 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5965 h.agree (rest t A B), row5966 h.agree (rest t A B)⟩, ⟨row6029 h.agree (rest t A B), row6030 h.agree (rest t A B)⟩⟩, ⟨⟨row6073 h.agree (rest t A B), row6074 h.agree (rest t A B)⟩, ⟨row6121 h.agree (rest t A B), row6124 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6130 h.agree (rest t A B), row6167 h.agree (rest t A B)⟩, ⟨row6168 h.agree (rest t A B), row6231 h.agree (rest t A B)⟩⟩, ⟨⟨row6235 h.agree (rest t A B), row6236 h.agree (rest t A B)⟩, ⟨row6244 h.agree (rest t A B), row6256 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6311 h.agree (rest t A B), row6313 h.agree (rest t A B)⟩, ⟨row6314 h.agree (rest t A B), row6377 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6378 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6381 h.agree (rest t A B)⟩, ⟨row6382 h.agree (rest t A B), row6422 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6424 h.agree (rest t A B), row6435 h.agree (rest t A B)⟩, ⟨row6436 h.agree (rest t A B), row6489 h.agree (rest t A B)⟩⟩, ⟨⟨row6490 h.agree (rest t A B), row6536 h.agree (rest t A B)⟩, ⟨row6545 h.agree (rest t A B), row6546 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6589 h.agree (rest t A B), row6596 h.agree (rest t A B)⟩, ⟨row6598 h.agree (rest t A B), row6646 h.agree (rest t A B)⟩⟩, ⟨⟨row6655 h.agree (rest t A B), row6656 h.agree (rest t A B)⟩, ⟨row6701 h.agree (rest t A B), row6718 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6724 h.agree (rest t A B), row6788 h.agree (rest t A B)⟩, ⟨row6801 h.agree (rest t A B), row6802 h.agree (rest t A B)⟩⟩, ⟨⟨row6849 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6850 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7311 h.agree (rest t A B), row7363 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7415 h.agree (rest t A B), row7465 h.agree (rest t A B)⟩, ⟨row7511 h.agree (rest t A B), row7555 h.agree (rest t A B)⟩⟩, ⟨⟨row7623 h.agree (rest t A B), row7699 h.agree (rest t A B)⟩, ⟨row7765 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8935 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8936 h.agree (rest t A B), row8983 h.agree (rest t A B)⟩, ⟨row8984 h.agree (rest t A B), row9023 h.agree (rest t A B)⟩⟩, ⟨⟨row9024 h.agree (rest t A B), row9079 h.agree (rest t A B)⟩, ⟨row9080 h.agree (rest t A B), row9135 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9136 h.agree (rest t A B), row9185 h.agree (rest t A B)⟩, ⟨row9186 h.agree (rest t A B), row9235 h.agree (rest t A B)⟩⟩, ⟨⟨row9246 h.agree (rest t A B), row9281 h.agree (rest t A B)⟩, ⟨row9283 h.agree (rest t A B), row9288 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9312 h.agree (rest t A B), row9359 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9360 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9363 h.agree (rest t A B)⟩⟩, ⟨⟨row9364 h.agree (rest t A B), row9411 h.agree (rest t A B)⟩, ⟨row9412 h.agree (rest t A B), row9451 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9452 h.agree (rest t A B), row9507 h.agree (rest t A B)⟩, ⟨row9508 h.agree (rest t A B), row9563 h.agree (rest t A B)⟩⟩, ⟨⟨row9564 h.agree (rest t A B), row9613 h.agree (rest t A B)⟩, ⟨row9614 h.agree (rest t A B), row9668 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9673 h.agree (rest t A B), row9716 h.agree (rest t A B)⟩, ⟨row9724 h.agree (rest t A B), row9739 h.agree (rest t A B)⟩⟩, ⟨⟨row9787 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9788 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9789 h.agree (rest t A B), row9791 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9792 h.agree (rest t A B), row9839 h.agree (rest t A B)⟩, ⟨row9840 h.agree (rest t A B), row9847 h.agree (rest t A B)⟩⟩, ⟨⟨row9881 h.agree (rest t A B), row9882 h.agree (rest t A B)⟩, ⟨row9943 h.agree (rest t A B), row9944 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9999 h.agree (rest t A B), row10000 h.agree (rest t A B)⟩, ⟨row10043 h.agree (rest t A B), row10045 h.agree (rest t A B)⟩⟩, ⟨⟨row10046 h.agree (rest t A B), row10091 h.agree (rest t A B)⟩, ⟨row10101 h.agree (rest t A B), row10102 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10135 h.agree (rest t A B), row10139 h.agree (rest t A B)⟩, ⟨row10140 h.agree (rest t A B), row10142 h.agree (rest t A B)⟩⟩, ⟨⟨row10163 h.agree (rest t A B), row10209 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10210 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11067 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11117 h.agree (rest t A B), row11159 h.agree (rest t A B)⟩, ⟨row11221 h.agree (rest t A B), row11277 h.agree (rest t A B)⟩⟩, ⟨⟨row11321 h.agree (rest t A B), row11371 h.agree (rest t A B)⟩, ⟨row11417 h.agree (rest t A B), row11487 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c11905 h, c11906 h⟩, ⟨c11907, c11908⟩⟩, ⟨⟨c11909, c11912⟩, ⟨c11913, c11921 h⟩⟩⟩, ⟨⟨⟨c11925, c11929⟩, ⟨c11936 h, c11937 h⟩⟩, ⟨⟨c11938, c11939⟩, ⟨c11940, c11942⟩⟩⟩⟩, ⟨⟨⟨⟨c11943, c11944⟩, ⟨c11952 h, c11953⟩⟩, ⟨⟨c11967 h, c11968 h⟩, ⟨c11969, c11970⟩⟩⟩, ⟨⟨⟨c11971, c11972⟩, ⟨c11973, c11974⟩⟩, ⟨⟨c11975, c11976⟩, ⟨c11983 h, c11984⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c11985, c11986⟩, ⟨c11988, c11989⟩⟩, ⟨⟨c11990, c11999 h⟩, ⟨c12000, c12001⟩⟩⟩, ⟨⟨⟨c12002, c12003⟩, ⟨c12004, c12005⟩⟩, ⟨⟨c12006, c12007⟩, ⟨c12127 h, c12128 h⟩⟩⟩⟩, ⟨⟨⟨⟨c12129 h, c12130 h⟩, ⟨c12131 h, c12132 h⟩⟩, ⟨⟨c12227 h, c12228 h⟩, ⟨c12229 h, c12230 h⟩⟩⟩, ⟨c12231 h, c12232 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106488
