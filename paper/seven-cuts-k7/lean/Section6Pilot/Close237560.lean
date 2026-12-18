import Section6Pilot.Attach237560
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch04
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble237560
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask237560 Attach237560 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 515 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 518 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 521 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 524 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 527 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 530 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 533 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 536 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach237560.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach237560.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach237560.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach237560.val Selector.valuation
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

private theorem aux515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 515 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach237560.val Selector.valuation
  rw [Membership.selector 515 (by decide)]
  rfl

private theorem aux518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 518 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach237560.val Selector.valuation
  rw [Membership.selector 518 (by decide)]
  rfl

private theorem aux521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 521 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach237560.val Selector.valuation
  rw [Membership.selector 521 (by decide)]
  rfl

private theorem aux524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 524 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach237560.val Selector.valuation
  rw [Membership.selector 524 (by decide)]
  rfl

private theorem aux527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 527 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach237560.val Selector.valuation
  rw [Membership.selector 527 (by decide)]
  rfl

private theorem aux530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 530 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach237560.val Selector.valuation
  rw [Membership.selector 530 (by decide)]
  rfl

private theorem aux533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 533 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach237560.val Selector.valuation
  rw [Membership.selector 533 (by decide)]
  rfl

private theorem aux536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 536 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach237560.val Selector.valuation
  rw [Membership.selector 536 (by decide)]
  rfl

private theorem c10385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c10386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 515 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux515.mpr h3)

private theorem c10387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 515 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux515.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c10388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 515 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux515.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c10389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 515 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat false 22 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux515.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c10390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 515 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux515.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c10392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 515 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux515.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c10393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 515 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux515.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c10394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 515 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat false 11 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux515.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c10401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 518 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux518.mpr h3)

private theorem c10402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 518 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux518.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c10403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 518 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux518.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c10404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 518 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux518.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c10405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 518 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat false 17 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux518.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c10406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 518 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux518.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c10407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 518 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux518.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c10408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 518 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat false 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux518.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c10409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 518 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat false 11 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux518.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c10416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 51 → ¬ v t A B 57 → ¬ v t A B 52 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c10417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 51 → ¬ v t A B 57 → ¬ v t A B 50 → ¬ v t A B 521 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux521.mpr h3)

private theorem c10418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 521 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux521.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c10419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 521 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux521.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c10420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 521 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat true 22 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux521.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c10421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 521 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux521.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c10422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 521 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux521.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c10423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 521 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux521.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c10424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 521 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat true 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux521.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c10425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 521 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat true 11 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux521.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c10432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 51 → ¬ v t A B 52 → ¬ v t A B 54 → ¬ v t A B 524 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux524.mpr h3)

private theorem c10433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux524.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c10434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux524.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c10435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat true 27 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux524.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c10436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat true 17 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux524.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c10438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux524.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c10439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat true 21 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux524.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c10440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat true 11 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux524.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c10447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c10448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 527 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux527.mpr h3)

private theorem c10449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c10450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c10451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c10452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat false 16 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c10453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c10454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c10455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c10456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 527 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux527.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c10463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 530 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux530.mpr h3)

private theorem c10464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 530 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux530.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c10465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 530 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux530.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c10466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 530 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat false 25 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux530.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c10467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 530 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux530.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c10469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 530 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux530.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c10470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 530 → ¬ v t A B 24 → False := by
  intro p deny
  exact deny ((litPat false 23 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux530.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c10471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 530 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux530.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c10478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 53 → ¬ v t A B 55 → ¬ v t A B 56 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c10479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 53 → ¬ v t A B 55 → ¬ v t A B 50 → ¬ v t A B 533 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux533.mpr h3)

private theorem c10480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c10481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c10482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c10483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat true 16 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c10484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c10485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c10486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c10487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 533 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux533.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c10494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 53 → ¬ v t A B 56 → ¬ v t A B 54 → ¬ v t A B 536 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux536.mpr h3)

private theorem c10496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 536 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux536.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c10497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 536 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux536.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c10498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 536 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux536.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c10500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 536 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux536.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c10501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 536 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux536.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c10502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 536 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux536.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c10509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c10510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 50 → ¬ v t A B 56 → ¬ v t A B 52 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c10512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 54 → ¬ v t A B 57 → ¬ v t A B 55 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c10607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 1 → ¬ v t A B 31 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true) j hj)

private theorem c10608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 1 → ¬ v t A B 21 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true) j hj)

private theorem c10609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 1 → ¬ v t A B 11 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 10 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true) j hj)

private theorem c10610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 50 → ¬ v t A B 80 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 30 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true) j hj)

private theorem c10611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 50 → ¬ v t A B 70 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true) j hj)

private theorem c10612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 50 → ¬ v t A B 60 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 10 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 4 j = true) j hj)

private theorem c10707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 5 → ¬ v t A B 35 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 34 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true) j hj)

private theorem c10708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 5 → ¬ v t A B 25 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 24 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true) j hj)

private theorem c10709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 5 → ¬ v t A B 15 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 14 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true) j hj)

private theorem c10710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 54 → ¬ v t A B 84 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 34 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true) j hj)

private theorem c10711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 54 → ¬ v t A B 74 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 24 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true) j hj)

private theorem c10712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 237560) : v t A B 54 → ¬ v t A B 64 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 14 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 237560 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 237560 3 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 237560 i j = true) : False := by
  have agree : Realizes G t 237560 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 237560 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R237560.unsat (v t A B) (show R237560.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 10 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 13 (by decide)⟩⟩, ⟨⟨no 14 (by decide), no 15 (by decide)⟩, ⟨no 16 (by decide), no 17 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 20 (by decide), no 21 (by decide)⟩, ⟨no 22 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 24 (by decide), no 25 (by decide)⟩, ⟨no 26 (by decide), no 27 (by decide)⟩⟩⟩, ⟨⟨⟨no 30 (by decide), no 31 (by decide)⟩, ⟨no 32 (by decide), no 33 (by decide)⟩⟩, ⟨⟨no 34 (by decide), no 35 (by decide)⟩, ⟨no 36 (by decide), no 37 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row227 h.agree (rest t A B), row228 h.agree (rest t A B)⟩, ⟨row230 h.agree (rest t A B), row231 h.agree (rest t A B)⟩⟩, ⟨⟨row235 h.agree (rest t A B), row275 h.agree (rest t A B)⟩, ⟨row276 h.agree (rest t A B), row279 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row280 h.agree (rest t A B), row281 h.agree (rest t A B)⟩, ⟨row313 h.agree (rest t A B), row314 h.agree (rest t A B)⟩⟩, ⟨⟨row317 h.agree (rest t A B), row318 h.agree (rest t A B)⟩, ⟨row319 h.agree (rest t A B), row351 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row353 h.agree (rest t A B), row354 h.agree (rest t A B)⟩, ⟨row365 h.agree (rest t A B), row366 h.agree (rest t A B)⟩⟩, ⟨⟨row369 h.agree (rest t A B), row405 h.agree (rest t A B)⟩, ⟨row406 h.agree (rest t A B), row407 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row408 h.agree (rest t A B), row419 h.agree (rest t A B)⟩, ⟨row420 h.agree (rest t A B), row424 h.agree (rest t A B)⟩⟩, ⟨⟨row426 h.agree (rest t A B), row430 h.agree (rest t A B)⟩, ⟨row431 h.agree (rest t A B), row434 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row491 h.agree (rest t A B), row492 h.agree (rest t A B)⟩, ⟨row503 h.agree (rest t A B), row504 h.agree (rest t A B)⟩⟩, ⟨⟨row507 h.agree (rest t A B), row543 h.agree (rest t A B)⟩, ⟨row545 h.agree (rest t A B), row546 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row557 h.agree (rest t A B), row558 h.agree (rest t A B)⟩, ⟨row561 h.agree (rest t A B), row597 h.agree (rest t A B)⟩⟩, ⟨⟨row598 h.agree (rest t A B), row601 h.agree (rest t A B)⟩, ⟨row602 h.agree (rest t A B), row603 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row635 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row636 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row637 h.agree (rest t A B), row638 h.agree (rest t A B)⟩⟩, ⟨⟨row641 h.agree (rest t A B), row644 h.agree (rest t A B)⟩, ⟨row646 h.agree (rest t A B), row647 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row648 h.agree (rest t A B), row685 h.agree (rest t A B)⟩, ⟨row686 h.agree (rest t A B), row690 h.agree (rest t A B)⟩⟩, ⟨⟨row691 h.agree (rest t A B), row692 h.agree (rest t A B)⟩, ⟨row723 h.agree (rest t A B), row724 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row728 h.agree (rest t A B), row729 h.agree (rest t A B)⟩, ⟨row730 h.agree (rest t A B), row761 h.agree (rest t A B)⟩⟩, ⟨⟨row762 h.agree (rest t A B), row763 h.agree (rest t A B)⟩, ⟨row764 h.agree (rest t A B), row774 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row777 h.agree (rest t A B), row778 h.agree (rest t A B)⟩, ⟨row815 h.agree (rest t A B), row816 h.agree (rest t A B)⟩⟩, ⟨⟨row817 h.agree (rest t A B), row818 h.agree (rest t A B)⟩, ⟨row830 h.agree (rest t A B), row833 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row834 h.agree (rest t A B), row835 h.agree (rest t A B)⟩, ⟨row842 h.agree (rest t A B), row844 h.agree (rest t A B)⟩⟩, ⟨⟨row899 h.agree (rest t A B), row900 h.agree (rest t A B)⟩, ⟨row902 h.agree (rest t A B), row912 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row915 h.agree (rest t A B), row916 h.agree (rest t A B)⟩, ⟨row918 h.agree (rest t A B), row953 h.agree (rest t A B)⟩⟩, ⟨⟨row954 h.agree (rest t A B), row956 h.agree (rest t A B)⟩, ⟨row966 h.agree (rest t A B), row969 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row970 h.agree (rest t A B), row972 h.agree (rest t A B)⟩, ⟨row1007 h.agree (rest t A B), row1008 h.agree (rest t A B)⟩⟩, ⟨⟨row1012 h.agree (rest t A B), row1013 h.agree (rest t A B)⟩, ⟨row1014 h.agree (rest t A B), row1045 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1046 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1461 h.agree (rest t A B)⟩, ⟨row1462 h.agree (rest t A B), row1496 h.agree (rest t A B)⟩⟩, ⟨⟨row1497 h.agree (rest t A B), row1498 h.agree (rest t A B)⟩, ⟨row1554 h.agree (rest t A B), row1555 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1556 h.agree (rest t A B), row1593 h.agree (rest t A B)⟩, ⟨row1594 h.agree (rest t A B), row1639 h.agree (rest t A B)⟩⟩, ⟨⟨row1640 h.agree (rest t A B), row1644 h.agree (rest t A B)⟩, ⟨row1646 h.agree (rest t A B), row1683 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1684 h.agree (rest t A B), row1704 h.agree (rest t A B)⟩, ⟨row1731 h.agree (rest t A B), row1732 h.agree (rest t A B)⟩⟩, ⟨⟨row1743 h.agree (rest t A B), row1744 h.agree (rest t A B)⟩, ⟨row1758 h.agree (rest t A B), row1810 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1811 h.agree (rest t A B), row1812 h.agree (rest t A B)⟩, ⟨row1840 h.agree (rest t A B), row1867 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1868 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1869 h.agree (rest t A B)⟩, ⟨row1870 h.agree (rest t A B), row1905 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1906 h.agree (rest t A B), row1962 h.agree (rest t A B)⟩, ⟨row1963 h.agree (rest t A B), row1964 h.agree (rest t A B)⟩⟩, ⟨⟨row2001 h.agree (rest t A B), row2002 h.agree (rest t A B)⟩, ⟨row2048 h.agree (rest t A B), row2057 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2091 h.agree (rest t A B), row2092 h.agree (rest t A B)⟩, ⟨row2098 h.agree (rest t A B), row2138 h.agree (rest t A B)⟩⟩, ⟨⟨row2166 h.agree (rest t A B), row2167 h.agree (rest t A B)⟩, ⟨row2218 h.agree (rest t A B), row2219 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2220 h.agree (rest t A B), row2275 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2276 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2277 h.agree (rest t A B)⟩⟩, ⟨⟨row2278 h.agree (rest t A B), row2312 h.agree (rest t A B)⟩, ⟨row2313 h.agree (rest t A B), row2314 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2370 h.agree (rest t A B), row2371 h.agree (rest t A B)⟩, ⟨row2372 h.agree (rest t A B), row2409 h.agree (rest t A B)⟩⟩, ⟨⟨row2410 h.agree (rest t A B), row2456 h.agree (rest t A B)⟩, ⟨row2457 h.agree (rest t A B), row2458 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2499 h.agree (rest t A B), row2500 h.agree (rest t A B)⟩, ⟨row2546 h.agree (rest t A B), row2569 h.agree (rest t A B)⟩⟩, ⟨⟨row2574 h.agree (rest t A B), row2627 h.agree (rest t A B)⟩, ⟨row2628 h.agree (rest t A B), row2683 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row2684 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2685 h.agree (rest t A B)⟩, ⟨row2686 h.agree (rest t A B), row2719 h.agree (rest t A B)⟩⟩, ⟨⟨row2720 h.agree (rest t A B), row2721 h.agree (rest t A B)⟩, ⟨row2722 h.agree (rest t A B), row2777 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2778 h.agree (rest t A B), row2779 h.agree (rest t A B)⟩, ⟨row2817 h.agree (rest t A B), row2818 h.agree (rest t A B)⟩⟩, ⟨⟨row2823 h.agree (rest t A B), row2863 h.agree (rest t A B)⟩, ⟨row2873 h.agree (rest t A B), row2874 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2907 h.agree (rest t A B), row2908 h.agree (rest t A B)⟩, ⟨row2913 h.agree (rest t A B), row2953 h.agree (rest t A B)⟩⟩, ⟨⟨row2955 h.agree (rest t A B), row2956 h.agree (rest t A B)⟩, ⟨row2982 h.agree (rest t A B), row3033 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3034 h.agree (rest t A B), row3035 h.agree (rest t A B)⟩, ⟨row3049 h.agree (rest t A B), row3091 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3092 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3093 h.agree (rest t A B)⟩, ⟨row3094 h.agree (rest t A B), row3127 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3130 h.agree (rest t A B), row3185 h.agree (rest t A B)⟩, ⟨row3186 h.agree (rest t A B), row3187 h.agree (rest t A B)⟩⟩, ⟨⟨row3225 h.agree (rest t A B), row3226 h.agree (rest t A B)⟩, ⟨row3273 h.agree (rest t A B), row3282 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3315 h.agree (rest t A B), row3316 h.agree (rest t A B)⟩, ⟨row3363 h.agree (rest t A B), row3390 h.agree (rest t A B)⟩⟩, ⟨⟨row3441 h.agree (rest t A B), row3442 h.agree (rest t A B)⟩, ⟨row3499 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3500 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row3501 h.agree (rest t A B), row3502 h.agree (rest t A B)⟩, ⟨row3535 h.agree (rest t A B), row3536 h.agree (rest t A B)⟩⟩, ⟨⟨row3537 h.agree (rest t A B), row3593 h.agree (rest t A B)⟩, ⟨row3594 h.agree (rest t A B), row3595 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3633 h.agree (rest t A B), row3634 h.agree (rest t A B)⟩, ⟨row3679 h.agree (rest t A B), row3680 h.agree (rest t A B)⟩⟩, ⟨⟨row3681 h.agree (rest t A B), row3690 h.agree (rest t A B)⟩, ⟨row3723 h.agree (rest t A B), row3724 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3769 h.agree (rest t A B), row3771 h.agree (rest t A B)⟩, ⟨row3772 h.agree (rest t A B), row3795 h.agree (rest t A B)⟩⟩, ⟨⟨row3796 h.agree (rest t A B), row3798 h.agree (rest t A B)⟩, ⟨row3849 h.agree (rest t A B), row3850 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3907 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3908 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4323 h.agree (rest t A B), row4324 h.agree (rest t A B)⟩⟩, ⟨⟨row4357 h.agree (rest t A B), row4359 h.agree (rest t A B)⟩, ⟨row4360 h.agree (rest t A B), row4417 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4418 h.agree (rest t A B), row4455 h.agree (rest t A B)⟩, ⟨row4456 h.agree (rest t A B), row4505 h.agree (rest t A B)⟩⟩, ⟨⟨row4507 h.agree (rest t A B), row4508 h.agree (rest t A B)⟩, ⟨row4509 h.agree (rest t A B), row4545 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4546 h.agree (rest t A B), row4605 h.agree (rest t A B)⟩, ⟨row4611 h.agree (rest t A B), row4612 h.agree (rest t A B)⟩⟩, ⟨⟨row4617 h.agree (rest t A B), row4671 h.agree (rest t A B)⟩, ⟨row4673 h.agree (rest t A B), row4674 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4729 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4730 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4731 h.agree (rest t A B), row4732 h.agree (rest t A B)⟩⟩, ⟨⟨row4767 h.agree (rest t A B), row4768 h.agree (rest t A B)⟩, ⟨row4824 h.agree (rest t A B), row4825 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4826 h.agree (rest t A B), row4863 h.agree (rest t A B)⟩, ⟨row4864 h.agree (rest t A B), row4911 h.agree (rest t A B)⟩⟩, ⟨⟨row4912 h.agree (rest t A B), row4917 h.agree (rest t A B)⟩, ⟨row4953 h.agree (rest t A B), row4954 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5007 h.agree (rest t A B), row5008 h.agree (rest t A B)⟩, ⟨row5025 h.agree (rest t A B), row5079 h.agree (rest t A B)⟩⟩, ⟨⟨row5081 h.agree (rest t A B), row5082 h.agree (rest t A B)⟩, ⟨row5137 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5138 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row5139 h.agree (rest t A B), row5140 h.agree (rest t A B)⟩, ⟨row5173 h.agree (rest t A B), row5175 h.agree (rest t A B)⟩⟩, ⟨⟨row5176 h.agree (rest t A B), row5233 h.agree (rest t A B)⟩, ⟨row5234 h.agree (rest t A B), row5271 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5272 h.agree (rest t A B), row5320 h.agree (rest t A B)⟩, ⟨row5321 h.agree (rest t A B), row5325 h.agree (rest t A B)⟩⟩, ⟨⟨row5361 h.agree (rest t A B), row5362 h.agree (rest t A B)⟩, ⟨row5407 h.agree (rest t A B), row5416 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5421 h.agree (rest t A B), row5487 h.agree (rest t A B)⟩, ⟨row5489 h.agree (rest t A B), row5490 h.agree (rest t A B)⟩⟩, ⟨⟨row5545 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5546 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5547 h.agree (rest t A B), row5548 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5581 h.agree (rest t A B), row5582 h.agree (rest t A B)⟩, ⟨row5583 h.agree (rest t A B), row5639 h.agree (rest t A B)⟩⟩, ⟨⟨row5640 h.agree (rest t A B), row5641 h.agree (rest t A B)⟩, ⟨row5679 h.agree (rest t A B), row5680 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5683 h.agree (rest t A B), row5725 h.agree (rest t A B)⟩, ⟨row5731 h.agree (rest t A B), row5734 h.agree (rest t A B)⟩⟩, ⟨⟨row5769 h.agree (rest t A B), row5770 h.agree (rest t A B)⟩, ⟨row5817 h.agree (rest t A B), row5818 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5834 h.agree (rest t A B), row5835 h.agree (rest t A B)⟩, ⟨row5895 h.agree (rest t A B), row5896 h.agree (rest t A B)⟩⟩, ⟨⟨row5897 h.agree (rest t A B), row5953 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5954 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5955 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5956 h.agree (rest t A B), row5989 h.agree (rest t A B)⟩, ⟨row5990 h.agree (rest t A B), row5991 h.agree (rest t A B)⟩⟩, ⟨⟨row6048 h.agree (rest t A B), row6049 h.agree (rest t A B)⟩, ⟨row6087 h.agree (rest t A B), row6088 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6134 h.agree (rest t A B), row6136 h.agree (rest t A B)⟩, ⟨row6139 h.agree (rest t A B), row6177 h.agree (rest t A B)⟩⟩, ⟨⟨row6178 h.agree (rest t A B), row6224 h.agree (rest t A B)⟩, ⟨row6226 h.agree (rest t A B), row6241 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6249 h.agree (rest t A B), row6303 h.agree (rest t A B)⟩, ⟨row6304 h.agree (rest t A B), row6305 h.agree (rest t A B)⟩⟩, ⟨⟨row6361 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6362 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6363 h.agree (rest t A B), row6364 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6397 h.agree (rest t A B), row6398 h.agree (rest t A B)⟩, ⟨row6399 h.agree (rest t A B), row6409 h.agree (rest t A B)⟩⟩, ⟨⟨row6455 h.agree (rest t A B), row6456 h.agree (rest t A B)⟩, ⟨row6457 h.agree (rest t A B), row6495 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6496 h.agree (rest t A B), row6499 h.agree (rest t A B)⟩, ⟨row6541 h.agree (rest t A B), row6542 h.agree (rest t A B)⟩⟩, ⟨⟨row6585 h.agree (rest t A B), row6586 h.agree (rest t A B)⟩, ⟨row6589 h.agree (rest t A B), row6631 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6633 h.agree (rest t A B), row6634 h.agree (rest t A B)⟩, ⟨row6639 h.agree (rest t A B), row6645 h.agree (rest t A B)⟩⟩, ⟨⟨row6651 h.agree (rest t A B), row6711 h.agree (rest t A B)⟩, ⟨row6712 h.agree (rest t A B), row6713 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6723 h.agree (rest t A B), row6769 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6770 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7815 h.agree (rest t A B)⟩⟩, ⟨⟨row7817 h.agree (rest t A B), row7818 h.agree (rest t A B)⟩, ⟨row7861 h.agree (rest t A B), row7862 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7893 h.agree (rest t A B), row7894 h.agree (rest t A B)⟩, ⟨row7937 h.agree (rest t A B), row7938 h.agree (rest t A B)⟩⟩, ⟨⟨row7981 h.agree (rest t A B), row7982 h.agree (rest t A B)⟩, ⟨row8024 h.agree (rest t A B), row8025 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8026 h.agree (rest t A B), row8070 h.agree (rest t A B)⟩, ⟨row8076 h.agree (rest t A B), row8079 h.agree (rest t A B)⟩⟩, ⟨⟨row8112 h.agree (rest t A B), row8130 h.agree (rest t A B)⟩, ⟨row8139 h.agree (rest t A B), row8183 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8184 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8185 h.agree (rest t A B)⟩, ⟨row8187 h.agree (rest t A B), row8188 h.agree (rest t A B)⟩⟩, ⟨⟨row8231 h.agree (rest t A B), row8232 h.agree (rest t A B)⟩, ⟨row8263 h.agree (rest t A B), row8264 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8307 h.agree (rest t A B), row8308 h.agree (rest t A B)⟩, ⟨row8351 h.agree (rest t A B), row8352 h.agree (rest t A B)⟩⟩, ⟨⟨row8393 h.agree (rest t A B), row8394 h.agree (rest t A B)⟩, ⟨row8395 h.agree (rest t A B), row8396 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8439 h.agree (rest t A B), row8440 h.agree (rest t A B)⟩, ⟨row8444 h.agree (rest t A B), row8449 h.agree (rest t A B)⟩⟩, ⟨⟨row8481 h.agree (rest t A B), row8482 h.agree (rest t A B)⟩, ⟨row8494 h.agree (rest t A B), row8509 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8553 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8554 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8555 h.agree (rest t A B), row8556 h.agree (rest t A B)⟩⟩, ⟨⟨row8557 h.agree (rest t A B), row8558 h.agree (rest t A B)⟩, ⟨row8601 h.agree (rest t A B), row8602 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8633 h.agree (rest t A B), row8634 h.agree (rest t A B)⟩, ⟨row8677 h.agree (rest t A B), row8678 h.agree (rest t A B)⟩⟩, ⟨⟨row8721 h.agree (rest t A B), row8722 h.agree (rest t A B)⟩, ⟨row8763 h.agree (rest t A B), row8764 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8765 h.agree (rest t A B), row8766 h.agree (rest t A B)⟩, ⟨row8809 h.agree (rest t A B), row8810 h.agree (rest t A B)⟩⟩, ⟨⟨row8817 h.agree (rest t A B), row8819 h.agree (rest t A B)⟩, ⟨row8849 h.agree (rest t A B), row8851 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8852 h.agree (rest t A B), row8879 h.agree (rest t A B)⟩, ⟨row8923 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8924 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row8925 h.agree (rest t A B), row8926 h.agree (rest t A B)⟩, ⟨row8927 h.agree (rest t A B), row8928 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8971 h.agree (rest t A B), row8972 h.agree (rest t A B)⟩, ⟨row8975 h.agree (rest t A B), row9003 h.agree (rest t A B)⟩⟩, ⟨⟨row9004 h.agree (rest t A B), row9045 h.agree (rest t A B)⟩, ⟨row9046 h.agree (rest t A B), row9047 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row9091 h.agree (rest t A B), row9092 h.agree (rest t A B)⟩, ⟨row9133 h.agree (rest t A B), row9134 h.agree (rest t A B)⟩⟩, ⟨⟨row9179 h.agree (rest t A B), row9188 h.agree (rest t A B)⟩, ⟨row9189 h.agree (rest t A B), row9190 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9219 h.agree (rest t A B), row9221 h.agree (rest t A B)⟩, ⟨row9222 h.agree (rest t A B), row9244 h.agree (rest t A B)⟩⟩, ⟨⟨row9248 h.agree (rest t A B), row9293 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9294 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9295 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9296 h.agree (rest t A B), row9297 h.agree (rest t A B)⟩, ⟨row9311 h.agree (rest t A B), row9341 h.agree (rest t A B)⟩⟩, ⟨⟨row9342 h.agree (rest t A B), row9345 h.agree (rest t A B)⟩, ⟨row9347 h.agree (rest t A B), row9373 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9374 h.agree (rest t A B), row9415 h.agree (rest t A B)⟩, ⟨row9416 h.agree (rest t A B), row9417 h.agree (rest t A B)⟩⟩, ⟨⟨row9461 h.agree (rest t A B), row9462 h.agree (rest t A B)⟩, ⟨row9503 h.agree (rest t A B), row9504 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9505 h.agree (rest t A B), row9549 h.agree (rest t A B)⟩, ⟨row9558 h.agree (rest t A B), row9559 h.agree (rest t A B)⟩⟩, ⟨⟨row9560 h.agree (rest t A B), row9589 h.agree (rest t A B)⟩, ⟨row9591 h.agree (rest t A B), row9592 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9614 h.agree (rest t A B), row9618 h.agree (rest t A B)⟩, ⟨row9663 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9664 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row9665 h.agree (rest t A B), row9666 h.agree (rest t A B)⟩, ⟨row9667 h.agree (rest t A B), row9711 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9712 h.agree (rest t A B), row9743 h.agree (rest t A B)⟩, ⟨row9744 h.agree (rest t A B), row9786 h.agree (rest t A B)⟩⟩, ⟨⟨row9787 h.agree (rest t A B), row9831 h.agree (rest t A B)⟩, ⟨row9832 h.agree (rest t A B), row9873 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9874 h.agree (rest t A B), row9919 h.agree (rest t A B)⟩, ⟨row9922 h.agree (rest t A B), row9930 h.agree (rest t A B)⟩⟩, ⟨⟨row9959 h.agree (rest t A B), row9966 h.agree (rest t A B)⟩, ⟨row9985 h.agree (rest t A B), row9988 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10033 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10034 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c10385 h, c10386 h⟩⟩, ⟨⟨c10387, c10388⟩, ⟨c10389, c10390⟩⟩⟩, ⟨⟨⟨c10392, c10393⟩, ⟨c10394, c10401 h⟩⟩, ⟨⟨c10402, c10403⟩, ⟨c10404, c10405⟩⟩⟩⟩, ⟨⟨⟨⟨c10406, c10407⟩, ⟨c10408, c10409⟩⟩, ⟨⟨c10416 h, c10417 h⟩, ⟨c10418, c10419⟩⟩⟩, ⟨⟨⟨c10420, c10421⟩, ⟨c10422, c10423⟩⟩, ⟨⟨c10424, c10425⟩, ⟨c10432 h, c10433⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c10434, c10435⟩, ⟨c10436, c10438⟩⟩, ⟨⟨c10439, c10440⟩, ⟨c10447 h, c10448 h⟩⟩⟩, ⟨⟨⟨c10449, c10450⟩, ⟨c10451, c10452⟩⟩, ⟨⟨c10453, c10454⟩, ⟨c10455, c10456⟩⟩⟩⟩, ⟨⟨⟨⟨c10463 h, c10464⟩, ⟨c10465, c10466⟩⟩, ⟨⟨c10467, c10469⟩, ⟨c10470, c10471⟩⟩⟩, ⟨⟨⟨c10478 h, c10479 h⟩, ⟨c10480, c10481⟩⟩, ⟨⟨c10482, c10483⟩, ⟨c10484, c10485⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c10486, c10487⟩, ⟨c10494 h, c10496⟩⟩, ⟨⟨c10497, c10498⟩, ⟨c10500, c10501⟩⟩⟩, ⟨⟨⟨c10502, c10509 h⟩, ⟨c10510 h, c10512 h⟩⟩, ⟨⟨c10607 h, c10608 h⟩, ⟨c10609 h, c10610 h⟩⟩⟩⟩, ⟨⟨⟨c10611 h, c10612 h⟩, ⟨c10707 h, c10708 h⟩⟩, ⟨⟨c10709 h, c10710 h⟩, ⟨c10711 h, c10712 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble237560
