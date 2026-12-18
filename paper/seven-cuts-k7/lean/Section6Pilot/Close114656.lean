import Section6Pilot.Attach114656
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble114656
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask114656 Attach114656 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 587 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,3,1⟩
  | 590 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,0⟩
  | 593 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,3,1⟩
  | 596 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,0⟩
  | 599 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,2,1⟩
  | 605 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,2,1⟩
  | 611 => ordFull t A {0,1,2} {4,5,6} 3 6
  | 612 => ordFull t B {0,1,2} {4,5,6} 3 6
  | 622 => ordFull t B {4,5,6} {0,1,2} 3 0
  | 623 => ordFull t B {4,5,6} {0,1,2} 3 1
  | 624 => endFull t B A {4,5,6} {0,1,2} 3 2
  | 631 => ordFull t A {0,1,3} {4,5,6} 2 6
  | 632 => ordFull t B {0,1,3} {4,5,6} 2 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach114656.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach114656.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach114656.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach114656.val Selector.valuation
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

private theorem aux587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 587 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,3,1⟩ := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 587 (by decide)]
  rfl

private theorem aux590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 590 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,0⟩ := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 590 (by decide)]
  rfl

private theorem aux593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 593 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,3,1⟩ := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 593 (by decide)]
  rfl

private theorem aux596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 596 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,0⟩ := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 596 (by decide)]
  rfl

private theorem aux599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 599 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,2,1⟩ := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 599 (by decide)]
  rfl

private theorem aux605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 605 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,2,1⟩ := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 605 (by decide)]
  rfl

private theorem aux611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 611 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 611 (by decide)]
  rfl

private theorem aux612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 612 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 612 (by decide)]
  rfl

private theorem aux622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 622 ↔ ordFull t B {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 622 (by decide)]
  rfl

private theorem aux623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 623 ↔ ordFull t B {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 623 (by decide)]
  rfl

private theorem aux624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 624 ↔ endFull t B A {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 624 (by decide)]
  rfl

private theorem aux631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 631 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 631 (by decide)]
  rfl

private theorem aux632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 632 ↔ ordFull t B {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach114656.val Selector.valuation
  rw [Membership.selector 632 (by decide)]
  rfl

private theorem c16477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 1 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((litPat false 0 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c16479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 70 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((litPat true 0 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c16481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 8 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat false 9 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((litPat false 7 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c16483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 77 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat true 9 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((litPat true 7 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c16485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 24 → ¬ v t A B 56 → ¬ v t A B 30 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,3⟩) h (by decide) (by decide)
    ((litPat false 23 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 55 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 29 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 24 → ¬ v t A B 56 → ¬ v t A B 2 → ¬ v t A B 587 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 23 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 55 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨2,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 1 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux587.mpr h3)

private theorem c16488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨2,0,3,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c16489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨2,0,3,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c16492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨2,0,3,1⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c16493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat false 25 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨2,0,3,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c16501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 24 → ¬ v t A B 30 → ¬ v t A B 9 → ¬ v t A B 590 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 23 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 29 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨3,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 8 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux590.mpr h3)

private theorem c16503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 1, 3, 4, 4] (TradeIndex.paint ⟨3,1,2,0⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c16504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨3,1,2,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c16507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat false 26 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨3,1,2,0⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c16508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat false 25 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨3,1,2,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c16516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 93 → ¬ v t A B 125 → ¬ v t A B 99 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide)
    ((litPat true 23 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 55 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 29 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 93 → ¬ v t A B 125 → ¬ v t A B 71 → ¬ v t A B 593 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 23 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,0,3,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 55 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨2,0,3,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 1 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨2,0,3,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux593.mpr h3)

private theorem c16518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.paint ⟨2,0,3,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c16519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 4, 4] (TradeIndex.paint ⟨2,0,3,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c16520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨2,0,3,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c16522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat true 23 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.paint ⟨2,0,3,1⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c16523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨2,0,3,1⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c16524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨2,0,3,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c16532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 93 → ¬ v t A B 99 → ¬ v t A B 78 → ¬ v t A B 596 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 23 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 29 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨3,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 8 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux596.mpr h3)

private theorem c16534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 596 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 1, 3, 4, 4] (TradeIndex.paint ⟨3,1,2,0⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux596.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c16535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 596 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 1, 3, 4, 3] (TradeIndex.paint ⟨3,1,2,0⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux596.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c16538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 596 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat true 26 [0, 1, 0, 1, 2, 3, 3] (TradeIndex.paint ⟨3,1,2,0⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux596.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c16539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 596 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat true 25 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨3,1,2,0⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux596.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c16547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 36 → ¬ v t A B 42 → ¬ v t A B 49 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide)
    ((litPat false 35 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 41 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 48 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 36 → ¬ v t A B 42 → ¬ v t A B 9 → ¬ v t A B 599 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,2,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 35 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 41 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨3,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 8 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux599.mpr h3)

private theorem c16550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat false 52 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨3,0,2,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux599.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c16551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux599.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c16554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux599.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c16555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux599.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c16578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 105 → ¬ v t A B 111 → ¬ v t A B 118 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide)
    ((litPat true 35 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 41 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 48 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 105 → ¬ v t A B 111 → ¬ v t A B 78 → ¬ v t A B 605 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,2,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 35 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 41 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨3,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 8 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux605.mpr h3)

private theorem c16581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat true 52 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨3,0,2,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c16582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c16584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.paint ⟨3,0,2,1⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c16585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c16586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c16609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 2 → ¬ v t A B 42 → ¬ v t A B 30 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 1 41 29 {4,5,6} {0,1,2} 3 2 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 3, 3] rfl (by decide +kernel))

private theorem c16610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 71 → ¬ v t A B 111 → ¬ v t A B 99 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 1 41 29 {4,5,6} {0,1,2} 3 2 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 3, 3] rfl (by decide +kernel))

private theorem c16611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 9 → ¬ v t A B 56 → ¬ v t A B 49 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 8 55 48 {4,5,6} {0,1,3} 2 3 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 3, 3] rfl (by decide +kernel))

private theorem c16613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 611 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux611.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {0,1,2} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 611 → ¬ v t A B 42 → False := by
  intro p deny
  have mem := ((aux611.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 41 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 611 → ¬ v t A B 30 → False := by
  intro p deny
  have mem := ((aux611.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 611 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux611.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 2 → ¬ v t A B 611 → ¬ v t A B 6 → False := by
  intro p na611 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 1 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 5 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na611 (aux611.mpr hand)

private theorem c16622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 2 → ¬ v t A B 611 → ¬ v t A B 5 → False := by
  intro p na611 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 1 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {0,1,2} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na611 (aux611.mpr hand)

private theorem c16623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 2 → ¬ v t A B 611 → ¬ v t A B 3 → False := by
  intro p na611 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 1 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {0,1,2} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na611 (aux611.mpr hand)

private theorem c16624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := (aux612.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {0,1,2} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := ((aux612.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 41 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 99 → False := by
  intro p deny
  have mem := ((aux612.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 29 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 612 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux612.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 71 → ¬ v t A B 612 → ¬ v t A B 75 → False := by
  intro p na612 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 1 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 5 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na612 (aux612.mpr hand)

private theorem c16633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 71 → ¬ v t A B 612 → ¬ v t A B 74 → False := by
  intro p na612 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 1 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {0,1,2} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na612 (aux612.mpr hand)

private theorem c16634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 71 → ¬ v t A B 612 → ¬ v t A B 72 → False := by
  intro p na612 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 1 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 2, 3] rfl {0,1,2} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na612 (aux612.mpr hand)

private theorem c16685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 622 → ¬ v t A B 74 → False := by
  intro p deny
  have mem := ((aux622.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 623 → ¬ v t A B 74 → False := by
  intro p deny
  have mem := ((aux623.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {4,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := (aux624.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 71 → ¬ v t A B 622 → ¬ v t A B 623 → ¬ v t A B 624 → ¬ v t A B 86 → False := by
  intro p na622 na623 na624 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 1 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 114656 3 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 114656 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na624 (aux624.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 114656 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na622 (aux622.mpr hand)
    · exact na623 (aux623.mpr hand)

private theorem c16729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 631 → ¬ v t A B 10 → False := by
  intro p deny
  have mem := (aux631.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 9 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 631 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := ((aux631.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 631 → ¬ v t A B 49 → False := by
  intro p deny
  have mem := ((aux631.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 48 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 631 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux631.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 9 → ¬ v t A B 631 → ¬ v t A B 13 → False := by
  intro p na631 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 12 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na631 (aux631.mpr hand)

private theorem c16738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 9 → ¬ v t A B 631 → ¬ v t A B 12 → False := by
  intro p na631 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na631 (aux631.mpr hand)

private theorem c16739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 9 → ¬ v t A B 631 → ¬ v t A B 10 → False := by
  intro p na631 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth false 9 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na631 (aux631.mpr hand)

private theorem c16740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 632 → ¬ v t A B 79 → False := by
  intro p deny
  have mem := (aux632.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 9 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 632 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := ((aux632.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 55 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 632 → ¬ v t A B 118 → False := by
  intro p deny
  have mem := ((aux632.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 48 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 632 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux632.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 78 → ¬ v t A B 632 → ¬ v t A B 82 → False := by
  intro p na632 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 12 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na632 (aux632.mpr hand)

private theorem c16749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 78 → ¬ v t A B 632 → ¬ v t A B 81 → False := by
  intro p na632 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na632 (aux632.mpr hand)

private theorem c16750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114656) : v t A B 78 → ¬ v t A B 632 → ¬ v t A B 79 → False := by
  intro p na632 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth true 9 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 114656 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114656 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na632 (aux632.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 114656 i j = true) : False := by
  have agree : Realizes G t 114656 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 114656 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R114656.unsat (v t A B) (show R114656.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 2 (by decide)⟩, ⟨no 4 (by decide), no 5 (by decide)⟩⟩, ⟨⟨no 7 (by decide), no 8 (by decide)⟩, ⟨no 9 (by decide), no 10 (by decide)⟩⟩⟩, ⟨⟨⟨no 11 (by decide), no 12 (by decide)⟩, ⟨no 16 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 25 (by decide), no 26 (by decide)⟩, ⟨no 29 (by decide), no 32 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 33 (by decide), no 35 (by decide)⟩, ⟨no 37 (by decide), no 38 (by decide)⟩⟩, ⟨⟨no 41 (by decide), no 48 (by decide)⟩, ⟨no 51 (by decide), no 52 (by decide)⟩⟩⟩, ⟨⟨⟨no 55 (by decide), no 58 (by decide)⟩, ⟨no 59 (by decide), row334 h.agree (rest t A B)⟩⟩, ⟨⟨row350 h.agree (rest t A B), row362 h.agree (rest t A B)⟩, ⟨row416 h.agree (rest t A B), row422 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row466 h.agree (rest t A B), row486 h.agree (rest t A B)⟩, ⟨row494 h.agree (rest t A B), row532 h.agree (rest t A B)⟩⟩, ⟨⟨row538 h.agree (rest t A B), row606 h.agree (rest t A B)⟩, ⟨row626 h.agree (rest t A B), row634 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row672 h.agree (rest t A B), row678 h.agree (rest t A B)⟩, ⟨row746 h.agree (rest t A B), row798 h.agree (rest t A B)⟩⟩, ⟨⟨row804 h.agree (rest t A B), row848 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row854 h.agree (rest t A B), row914 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row982 h.agree (rest t A B), row984 h.agree (rest t A B)⟩, ⟨row1040 h.agree (rest t A B), row1144 h.agree (rest t A B)⟩⟩, ⟨⟨row1226 h.agree (rest t A B), row1336 h.agree (rest t A B)⟩, ⟨row1374 h.agree (rest t A B), row1442 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1443 h.agree (rest t A B), row1444 h.agree (rest t A B)⟩, ⟨row1507 h.agree (rest t A B), row1508 h.agree (rest t A B)⟩⟩, ⟨⟨row1577 h.agree (rest t A B), row1578 h.agree (rest t A B)⟩, ⟨row1627 h.agree (rest t A B), row1628 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1709 h.agree (rest t A B), row1710 h.agree (rest t A B)⟩, ⟨row1714 h.agree (rest t A B), row1715 h.agree (rest t A B)⟩⟩, ⟨⟨row1737 h.agree (rest t A B), row1738 h.agree (rest t A B)⟩, ⟨row1819 h.agree (rest t A B), row1820 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1901 h.agree (rest t A B), row1902 h.agree (rest t A B)⟩, ⟨row1906 h.agree (rest t A B), row1921 h.agree (rest t A B)⟩⟩, ⟨⟨row1922 h.agree (rest t A B), row1967 h.agree (rest t A B)⟩, ⟨row1968 h.agree (rest t A B), row2035 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row2036 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2040 h.agree (rest t A B)⟩, ⟨row2042 h.agree (rest t A B), row2058 h.agree (rest t A B)⟩⟩, ⟨⟨row2102 h.agree (rest t A B), row2170 h.agree (rest t A B)⟩, ⟨row2172 h.agree (rest t A B), row2186 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2228 h.agree (rest t A B), row2306 h.agree (rest t A B)⟩, ⟨row2312 h.agree (rest t A B), row2332 h.agree (rest t A B)⟩⟩, ⟨⟨row2352 h.agree (rest t A B), row2414 h.agree (rest t A B)⟩, ⟨row2498 h.agree (rest t A B), row2522 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2524 h.agree (rest t A B), row2562 h.agree (rest t A B)⟩, ⟨row2630 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2631 h.agree (rest t A B)⟩⟩, ⟨⟨row2632 h.agree (rest t A B), row2648 h.agree (rest t A B)⟩, ⟨row2695 h.agree (rest t A B), row2696 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2765 h.agree (rest t A B), row2766 h.agree (rest t A B)⟩, ⟨row2780 h.agree (rest t A B), row2815 h.agree (rest t A B)⟩⟩, ⟨⟨row2816 h.agree (rest t A B), row2897 h.agree (rest t A B)⟩, ⟨row2898 h.agree (rest t A B), row2899 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2900 h.agree (rest t A B), row2903 h.agree (rest t A B)⟩, ⟨row2904 h.agree (rest t A B), row2926 h.agree (rest t A B)⟩⟩, ⟨⟨row2938 h.agree (rest t A B), row3007 h.agree (rest t A B)⟩, ⟨row3008 h.agree (rest t A B), row3089 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3090 h.agree (rest t A B), row3091 h.agree (rest t A B)⟩, ⟨row3092 h.agree (rest t A B), row3109 h.agree (rest t A B)⟩⟩, ⟨⟨row3110 h.agree (rest t A B), row3155 h.agree (rest t A B)⟩, ⟨row3156 h.agree (rest t A B), row3223 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3224 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3865 h.agree (rest t A B)⟩, ⟨row3866 h.agree (rest t A B), row3923 h.agree (rest t A B)⟩⟩, ⟨⟨row3929 h.agree (rest t A B), row3930 h.agree (rest t A B)⟩, ⟨row3999 h.agree (rest t A B), row4001 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4021 h.agree (rest t A B), row4022 h.agree (rest t A B)⟩, ⟨row4073 h.agree (rest t A B), row4091 h.agree (rest t A B)⟩⟩, ⟨⟨row4092 h.agree (rest t A B), row4143 h.agree (rest t A B)⟩, ⟨row4163 h.agree (rest t A B), row4164 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4215 h.agree (rest t A B), row4233 h.agree (rest t A B)⟩, ⟨row4234 h.agree (rest t A B), row4281 h.agree (rest t A B)⟩⟩, ⟨⟨row4287 h.agree (rest t A B), row4331 h.agree (rest t A B)⟩, ⟨row4332 h.agree (rest t A B), row4334 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4401 h.agree (rest t A B), row4405 h.agree (rest t A B)⟩, ⟨row4429 h.agree (rest t A B), row4430 h.agree (rest t A B)⟩⟩, ⟨⟨row4434 h.agree (rest t A B), row4481 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4482 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4491 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4492 h.agree (rest t A B), row4549 h.agree (rest t A B)⟩, ⟨row4550 h.agree (rest t A B), row4555 h.agree (rest t A B)⟩⟩, ⟨⟨row4556 h.agree (rest t A B), row4625 h.agree (rest t A B)⟩, ⟨row4645 h.agree (rest t A B), row4646 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4715 h.agree (rest t A B), row4716 h.agree (rest t A B)⟩, ⟨row4787 h.agree (rest t A B), row4788 h.agree (rest t A B)⟩⟩, ⟨⟨row4857 h.agree (rest t A B), row4858 h.agree (rest t A B)⟩, ⟨row4913 h.agree (rest t A B), row4914 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5027 h.agree (rest t A B), row5028 h.agree (rest t A B)⟩, ⟨row5107 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5108 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row5109 h.agree (rest t A B), row5117 h.agree (rest t A B)⟩, ⟨row5118 h.agree (rest t A B), row5175 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5176 h.agree (rest t A B), row5181 h.agree (rest t A B)⟩, ⟨row5249 h.agree (rest t A B), row5250 h.agree (rest t A B)⟩⟩, ⟨⟨row5325 h.agree (rest t A B), row5326 h.agree (rest t A B)⟩, ⟨row5391 h.agree (rest t A B), row5392 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5467 h.agree (rest t A B), row5468 h.agree (rest t A B)⟩, ⟨row5537 h.agree (rest t A B), row5538 h.agree (rest t A B)⟩⟩, ⟨⟨row5539 h.agree (rest t A B), row5655 h.agree (rest t A B)⟩, ⟨row5658 h.agree (rest t A B), row5681 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5733 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5734 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5743 h.agree (rest t A B), row5744 h.agree (rest t A B)⟩⟩, ⟨⟨row5801 h.agree (rest t A B), row5802 h.agree (rest t A B)⟩, ⟨row5875 h.agree (rest t A B), row5876 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5893 h.agree (rest t A B), row5894 h.agree (rest t A B)⟩, ⟨row5951 h.agree (rest t A B), row5952 h.agree (rest t A B)⟩⟩, ⟨⟨row5965 h.agree (rest t A B), row5966 h.agree (rest t A B)⟩, ⟨row6017 h.agree (rest t A B), row6018 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6035 h.agree (rest t A B), row6036 h.agree (rest t A B)⟩, ⟨row6093 h.agree (rest t A B), row6094 h.agree (rest t A B)⟩⟩, ⟨⟨row6107 h.agree (rest t A B), row6108 h.agree (rest t A B)⟩, ⟨row6160 h.agree (rest t A B), row6161 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6165 h.agree (rest t A B), row6187 h.agree (rest t A B)⟩, ⟨row6188 h.agree (rest t A B), row6280 h.agree (rest t A B)⟩⟩, ⟨⟨row6283 h.agree (rest t A B), row6299 h.agree (rest t A B)⟩, ⟨row6300 h.agree (rest t A B), row6359 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row6360 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6364 h.agree (rest t A B)⟩, ⟨row6424 h.agree (rest t A B), row6494 h.agree (rest t A B)⟩⟩, ⟨⟨row6542 h.agree (rest t A B), row6606 h.agree (rest t A B)⟩, ⟨row6700 h.agree (rest t A B), row6764 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6834 h.agree (rest t A B), row6904 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6905 h.agree (rest t A B), row6906 h.agree (rest t A B)⟩⟩, ⟨⟨row6967 h.agree (rest t A B), row6968 h.agree (rest t A B)⟩, ⟨row7037 h.agree (rest t A B), row7038 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7079 h.agree (rest t A B), row7080 h.agree (rest t A B)⟩, ⟨row7143 h.agree (rest t A B), row7144 h.agree (rest t A B)⟩⟩, ⟨⟨row7149 h.agree (rest t A B), row7171 h.agree (rest t A B)⟩, ⟨row7172 h.agree (rest t A B), row7243 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row7244 h.agree (rest t A B), row7307 h.agree (rest t A B)⟩, ⟨row7308 h.agree (rest t A B), row7327 h.agree (rest t A B)⟩⟩, ⟨⟨row7328 h.agree (rest t A B), row7377 h.agree (rest t A B)⟩, ⟨row7378 h.agree (rest t A B), row7447 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row7448 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7451 h.agree (rest t A B)⟩, ⟨row7452 h.agree (rest t A B), row7511 h.agree (rest t A B)⟩⟩, ⟨⟨row7512 h.agree (rest t A B), row7579 h.agree (rest t A B)⟩, ⟨row7580 h.agree (rest t A B), row7649 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7650 h.agree (rest t A B), row7715 h.agree (rest t A B)⟩, ⟨row7736 h.agree (rest t A B), row7779 h.agree (rest t A B)⟩⟩, ⟨⟨row7802 h.agree (rest t A B), row7857 h.agree (rest t A B)⟩, ⟨row7858 h.agree (rest t A B), row7865 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7917 h.agree (rest t A B), row7918 h.agree (rest t A B)⟩, ⟨row7991 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7992 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row7993 h.agree (rest t A B), row7994 h.agree (rest t A B)⟩, ⟨row7996 h.agree (rest t A B), row8057 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8058 h.agree (rest t A B), row8121 h.agree (rest t A B)⟩, ⟨row8122 h.agree (rest t A B), row8124 h.agree (rest t A B)⟩⟩, ⟨⟨row8187 h.agree (rest t A B), row8188 h.agree (rest t A B)⟩, ⟨row8239 h.agree (rest t A B), row8240 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8246 h.agree (rest t A B), row8317 h.agree (rest t A B)⟩, ⟨row8318 h.agree (rest t A B), row8389 h.agree (rest t A B)⟩⟩, ⟨⟨row8390 h.agree (rest t A B), row8391 h.agree (rest t A B)⟩, ⟨row8409 h.agree (rest t A B), row8461 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8462 h.agree (rest t A B), row8535 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8536 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9078 h.agree (rest t A B)⟩⟩, ⟨⟨row9134 h.agree (rest t A B), row9184 h.agree (rest t A B)⟩, ⟨row9264 h.agree (rest t A B), row9332 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9402 h.agree (rest t A B), row9482 h.agree (rest t A B)⟩, ⟨row9578 h.agree (rest t A B), row9644 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row9646 h.agree (rest t A B), row9696 h.agree (rest t A B)⟩, ⟨row9752 h.agree (rest t A B), row9832 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9900 h.agree (rest t A B), row9968 h.agree (rest t A B)⟩, ⟨row9970 h.agree (rest t A B), row10050 h.agree (rest t A B)⟩⟩, ⟨⟨row10146 h.agree (rest t A B), row10212 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10213 h.agree (rest t A B), row10214 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10263 h.agree (rest t A B), row10264 h.agree (rest t A B)⟩, ⟨row10317 h.agree (rest t A B), row10318 h.agree (rest t A B)⟩⟩, ⟨⟨row10399 h.agree (rest t A B), row10400 h.agree (rest t A B)⟩, ⟨row10463 h.agree (rest t A B), row10464 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10537 h.agree (rest t A B), row10538 h.agree (rest t A B)⟩, ⟨row10615 h.agree (rest t A B), row10616 h.agree (rest t A B)⟩⟩, ⟨⟨row10617 h.agree (rest t A B), row10618 h.agree (rest t A B)⟩, ⟨row10646 h.agree (rest t A B), row10713 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10717 h.agree (rest t A B), row10718 h.agree (rest t A B)⟩, ⟨row10742 h.agree (rest t A B), row10779 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row10780 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10781 h.agree (rest t A B)⟩, ⟨row10782 h.agree (rest t A B), row10831 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10832 h.agree (rest t A B), row10885 h.agree (rest t A B)⟩, ⟨row10886 h.agree (rest t A B), row10967 h.agree (rest t A B)⟩⟩, ⟨⟨row10968 h.agree (rest t A B), row11031 h.agree (rest t A B)⟩, ⟨row11032 h.agree (rest t A B), row11105 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11106 h.agree (rest t A B), row11180 h.agree (rest t A B)⟩, ⟨row11183 h.agree (rest t A B), row11185 h.agree (rest t A B)⟩⟩, ⟨⟨row11207 h.agree (rest t A B), row11208 h.agree (rest t A B)⟩, ⟨row11281 h.agree (rest t A B), row11282 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11285 h.agree (rest t A B), row11301 h.agree (rest t A B)⟩, ⟨row11302 h.agree (rest t A B), row11347 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11348 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12458 h.agree (rest t A B)⟩, ⟨row12508 h.agree (rest t A B), row12564 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12644 h.agree (rest t A B), row12712 h.agree (rest t A B)⟩, ⟨row12780 h.agree (rest t A B), row12782 h.agree (rest t A B)⟩⟩, ⟨⟨row12862 h.agree (rest t A B), row12958 h.agree (rest t A B)⟩, ⟨row13024 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13025 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row13026 h.agree (rest t A B), row13075 h.agree (rest t A B)⟩, ⟨row13076 h.agree (rest t A B), row13129 h.agree (rest t A B)⟩⟩, ⟨⟨row13130 h.agree (rest t A B), row13211 h.agree (rest t A B)⟩, ⟨row13212 h.agree (rest t A B), row13275 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13276 h.agree (rest t A B), row13349 h.agree (rest t A B)⟩, ⟨row13350 h.agree (rest t A B), row13424 h.agree (rest t A B)⟩⟩, ⟨⟨row13429 h.agree (rest t A B), row13458 h.agree (rest t A B)⟩, ⟨row13525 h.agree (rest t A B), row13526 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13527 h.agree (rest t A B), row13554 h.agree (rest t A B)⟩, ⟨row13591 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13592 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13593 h.agree (rest t A B), row13594 h.agree (rest t A B)⟩, ⟨row13643 h.agree (rest t A B), row13644 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13697 h.agree (rest t A B), row13698 h.agree (rest t A B)⟩, ⟨row13779 h.agree (rest t A B), row13780 h.agree (rest t A B)⟩⟩, ⟨⟨row13843 h.agree (rest t A B), row13844 h.agree (rest t A B)⟩, ⟨row13917 h.agree (rest t A B), row13918 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13992 h.agree (rest t A B), row13993 h.agree (rest t A B)⟩, ⟨row13997 h.agree (rest t A B), row14020 h.agree (rest t A B)⟩⟩, ⟨⟨row14094 h.agree (rest t A B), row14095 h.agree (rest t A B)⟩, ⟨row14114 h.agree (rest t A B), row14159 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row14160 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15365 h.agree (rest t A B)⟩, ⟨row15366 h.agree (rest t A B), row15437 h.agree (rest t A B)⟩⟩, ⟨⟨row15438 h.agree (rest t A B), row15489 h.agree (rest t A B)⟩, ⟨row15490 h.agree (rest t A B), row15549 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15550 h.agree (rest t A B), row15637 h.agree (rest t A B)⟩, ⟨row15638 h.agree (rest t A B), row15687 h.agree (rest t A B)⟩⟩, ⟨⟨row15689 h.agree (rest t A B), row15690 h.agree (rest t A B)⟩, ⟨row15751 h.agree (rest t A B), row15753 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15754 h.agree (rest t A B), row15819 h.agree (rest t A B)⟩, ⟨row15820 h.agree (rest t A B), row15919 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row15920 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15921 h.agree (rest t A B)⟩, ⟨row15922 h.agree (rest t A B), row15923 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15924 h.agree (rest t A B), row15925 h.agree (rest t A B)⟩, ⟨row15926 h.agree (rest t A B), row15993 h.agree (rest t A B)⟩⟩, ⟨⟨row15994 h.agree (rest t A B), row16007 h.agree (rest t A B)⟩, ⟨row16045 h.agree (rest t A B), row16046 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16059 h.agree (rest t A B), row16103 h.agree (rest t A B)⟩, ⟨row16104 h.agree (rest t A B), row16105 h.agree (rest t A B)⟩⟩, ⟨⟨row16185 h.agree (rest t A B), row16193 h.agree (rest t A B)⟩, ⟨row16194 h.agree (rest t A B), row16241 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16242 h.agree (rest t A B), row16257 h.agree (rest t A B)⟩, ⟨row16305 h.agree (rest t A B), row16306 h.agree (rest t A B)⟩⟩, ⟨⟨row16321 h.agree (rest t A B), row16369 h.agree (rest t A B)⟩, ⟨row16370 h.agree (rest t A B), row16372 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16373 h.agree (rest t A B), row16374 h.agree (rest t A B)⟩, ⟨row16375 h.agree (rest t A B), row16376 h.agree (rest t A B)⟩⟩, ⟨⟨row16379 h.agree (rest t A B), row16475 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16476 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c16477 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c16479 h, c16481 h⟩, ⟨c16483 h, c16485 h⟩⟩, ⟨⟨c16486 h, c16488⟩, ⟨c16489, c16492⟩⟩⟩, ⟨⟨⟨c16493, c16501 h⟩, ⟨c16503, c16504⟩⟩, ⟨⟨c16507, c16508⟩, ⟨c16516 h, c16517 h⟩⟩⟩⟩, ⟨⟨⟨⟨c16518, c16519⟩, ⟨c16520, c16522⟩⟩, ⟨⟨c16523, c16524⟩, ⟨c16532 h, c16534⟩⟩⟩, ⟨⟨⟨c16535, c16538⟩, ⟨c16539, c16547 h⟩⟩, ⟨⟨c16548 h, c16550⟩, ⟨c16551, c16554⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c16555, c16578 h⟩, ⟨c16579 h, c16581⟩⟩, ⟨⟨c16582, c16584⟩, ⟨c16585, c16586⟩⟩⟩, ⟨⟨⟨c16609 h, c16610 h⟩, ⟨c16611 h, c16613⟩⟩, ⟨⟨c16614, c16616⟩, ⟨c16618, c16621 h⟩⟩⟩⟩, ⟨⟨⟨⟨c16622 h, c16623 h⟩, ⟨c16624, c16625⟩⟩, ⟨⟨c16627, c16629⟩, ⟨c16632 h, c16633 h⟩⟩⟩, ⟨⟨⟨c16634 h, c16685⟩, ⟨c16693, c16698⟩⟩, ⟨⟨c16728 h, c16729⟩, ⟨c16730, c16732⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c16734, c16737 h⟩, ⟨c16738 h, c16739 h⟩⟩, ⟨⟨c16740, c16741⟩, ⟨c16743, c16745⟩⟩⟩, ⟨⟨c16748 h, c16749 h⟩, c16750 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble114656
