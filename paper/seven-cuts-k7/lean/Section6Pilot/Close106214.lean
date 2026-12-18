import Section6Pilot.Attach106214
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106214
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106214 Attach106214 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 587 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩
  | 588 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,6⟩ 2
  | 589 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,6⟩ 4
  | 590 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩
  | 593 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩
  | 594 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 2
  | 595 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 4
  | 596 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩
  | 599 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩
  | 602 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩
  | 605 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,5,4⟩
  | 608 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩
  | 609 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 4
  | 610 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 5
  | 629 => ordFull t A {2,4,6} {0,1,3} 5 3
  | 630 => ordFull t B {2,4,6} {0,1,3} 5 3
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach106214.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach106214.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach106214.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach106214.val Selector.valuation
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
    v t A B 587 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩ := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 587 (by decide)]
  rfl

private theorem aux588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 588 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,6⟩ 2 := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 588 (by decide)]
  rfl

private theorem aux589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 589 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,4,5,6⟩ 4 := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 589 (by decide)]
  rfl

private theorem aux590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 590 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩ := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 590 (by decide)]
  rfl

private theorem aux593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 593 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩ := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 593 (by decide)]
  rfl

private theorem aux594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 594 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 2 := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 594 (by decide)]
  rfl

private theorem aux595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 595 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 4 := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 595 (by decide)]
  rfl

private theorem aux596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 596 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩ := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 596 (by decide)]
  rfl

private theorem aux599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 599 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩ := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 599 (by decide)]
  rfl

private theorem aux602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 602 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩ := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 602 (by decide)]
  rfl

private theorem aux605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 605 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,5,4⟩ := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 605 (by decide)]
  rfl

private theorem aux608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 608 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩ := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 608 (by decide)]
  rfl

private theorem aux609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 609 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 4 := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 609 (by decide)]
  rfl

private theorem aux610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 610 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 5 := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 610 (by decide)]
  rfl

private theorem aux629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 629 ↔ ordFull t A {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 629 (by decide)]
  rfl

private theorem aux630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 630 ↔ ordFull t B {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach106214.val Selector.valuation
  rw [Membership.selector 630 (by decide)]
  rfl

private theorem c15959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c15960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 1 → ¬ v t A B 587 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux587.mpr h3)

private theorem c15961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.paint ⟨2,4,5,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c15962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c15963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat false 32 [0, 1, 2, 0, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c15965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.paint ⟨2,4,5,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c15966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c15967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux587.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c15970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 588 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨2,4,5,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux588.mp p).1)

private theorem c15972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 589 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,4,5,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux589.mp p).1)

private theorem c15974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 587 → ¬ v t A B 588 → ¬ v t A B 589 → ¬ v t A B 70 → False := by
  intro p n0 n1 nb
  rcases (aux587.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux588.mpr hp)
  · exact n1 (aux589.mpr hq)

private theorem c15975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 590 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux590.mpr h3)

private theorem c15977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 2, 1, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c15978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c15979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 0, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c15980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.paint ⟨5,6,2,4⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c15981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c15982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c15983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 590 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux590.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c15990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 71 → ¬ v t A B 78 → ¬ v t A B 72 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c15991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 71 → ¬ v t A B 78 → ¬ v t A B 70 → ¬ v t A B 593 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux593.mpr h3)

private theorem c15992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 72 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.paint ⟨2,4,5,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c15993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c15994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat true 32 [0, 1, 2, 0, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c15997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c15998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux593.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c16001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 594 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨2,4,5,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux594.mp p).1)

private theorem c16002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 594 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 7 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 11 68) (fun q => TradeIndex.armTest ⟨2,4,5,6⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 4, 7] (by decide +kernel) (aux594.mp p).2

private theorem c16003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 595 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,4,5,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux595.mp p).1)

private theorem c16004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 595 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 11 80) (fun q => TradeIndex.armTest ⟨2,4,5,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 8] (by decide +kernel) (aux595.mp p).2

private theorem c16005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 593 → ¬ v t A B 594 → ¬ v t A B 595 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux593.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux594.mpr hp)
  · exact n1 (aux595.mpr hq)

private theorem c16006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 71 → ¬ v t A B 72 → ¬ v t A B 74 → ¬ v t A B 596 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux596.mpr h3)

private theorem c16007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 596 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux596.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c16008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 596 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 2, 1, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux596.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 596 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux596.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 599 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,5,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux599.mpr h3)

private theorem c16023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨2,6,5,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux599.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c16024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux599.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat false 36 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux599.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c16028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux599.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 599 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux599.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c16037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 602 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux602.mpr h3)

private theorem c16038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 602 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨5,4,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux602.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c16039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 602 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux602.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 602 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux602.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c16042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 602 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.paint ⟨5,4,2,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux602.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c16043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 602 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux602.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 602 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux602.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c16052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 73 → ¬ v t A B 75 → ¬ v t A B 76 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 73 → ¬ v t A B 75 → ¬ v t A B 70 → ¬ v t A B 605 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,5,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux605.mpr h3)

private theorem c16054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨2,6,5,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c16055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 36 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c16059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 605 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux605.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c16068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 73 → ¬ v t A B 76 → ¬ v t A B 74 → ¬ v t A B 608 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux608.mpr h3)

private theorem c16069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 608 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨5,4,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux608.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c16070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 608 → ¬ v t A B 115 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux608.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 608 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 2, 0, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux608.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c16074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 608 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux608.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 608 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux608.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c16078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 609 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨5,4,2,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux609.mp p).1)

private theorem c16080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 610 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,4,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux610.mp p).1)

private theorem c16082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 608 → ¬ v t A B 609 → ¬ v t A B 610 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux608.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux610.mpr hp)
  · exact n0 (aux609.mpr hq)

private theorem c16083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 11 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,1⟩) h (by decide) (by decide) ((litPat false 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c16085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 80 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,1⟩) h.flip (by decide) (by decide) ((litPat true 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c16098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 74 → ¬ v t A B 78 → ¬ v t A B 75 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 8 5 {0,1,3} {4,5,6} 2 5 4 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 3] rfl (by decide +kernel))

private theorem c16193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 629 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := (aux629.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 629 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux629.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 629 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux629.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 629 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux629.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 1 → ¬ v t A B 629 → ¬ v t A B 41 → False := by
  intro p na629 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 40 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na629 (aux629.mpr hand)

private theorem c16202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 1 → ¬ v t A B 629 → ¬ v t A B 31 → False := by
  intro p na629 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na629 (aux629.mpr hand)

private theorem c16203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 1 → ¬ v t A B 629 → ¬ v t A B 14 → False := by
  intro p na629 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na629 (aux629.mpr hand)

private theorem c16204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := (aux630.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux630.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := ((aux630.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 72 → False := by
  intro p deny
  have mem := ((aux630.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 70 → ¬ v t A B 630 → ¬ v t A B 110 → False := by
  intro p na630 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 40 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na630 (aux630.mpr hand)

private theorem c16213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 70 → ¬ v t A B 630 → ¬ v t A B 100 → False := by
  intro p na630 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 30 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na630 (aux630.mpr hand)

private theorem c16214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 70 → ¬ v t A B 630 → ¬ v t A B 83 → False := by
  intro p na630 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na630 (aux630.mpr hand)

private theorem c16309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 5 → ¬ v t A B 45 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 44 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true) j hj)

private theorem c16310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 5 → ¬ v t A B 35 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true) j hj)

private theorem c16311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 5 → ¬ v t A B 24 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true) j hj)

private theorem c16312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 74 → ¬ v t A B 114 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 44 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true) j hj)

private theorem c16313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 74 → ¬ v t A B 104 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 34 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true) j hj)

private theorem c16314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106214) : v t A B 74 → ¬ v t A B 93 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106214 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106214 2 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106214 i j = true) : False := by
  have agree : Realizes G t 106214 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106214 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R106214.unsat (v t A B) (show R106214.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 13 (by decide)⟩, ⟨no 15 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 28 (by decide), no 30 (by decide)⟩, ⟨no 31 (by decide), no 32 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 33 (by decide), no 34 (by decide)⟩, ⟨no 35 (by decide), no 36 (by decide)⟩⟩, ⟨⟨no 38 (by decide), no 40 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩⟩, ⟨⟨⟨no 43 (by decide), no 44 (by decide)⟩, ⟨no 45 (by decide), no 46 (by decide)⟩⟩, ⟨⟨no 48 (by decide), row323 h.agree (rest t A B)⟩, ⟨row327 h.agree (rest t A B), row329 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row330 h.agree (rest t A B), row389 h.agree (rest t A B)⟩, ⟨row390 h.agree (rest t A B), row399 h.agree (rest t A B)⟩⟩, ⟨⟨row441 h.agree (rest t A B), row449 h.agree (rest t A B)⟩, ⟨row455 h.agree (rest t A B), row456 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row557 h.agree (rest t A B), row558 h.agree (rest t A B)⟩, ⟨row591 h.agree (rest t A B), row627 h.agree (rest t A B)⟩⟩, ⟨⟨row628 h.agree (rest t A B), row655 h.agree (rest t A B)⟩, ⟨row703 h.agree (rest t A B), row704 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row737 h.agree (rest t A B), row773 h.agree (rest t A B)⟩, ⟨row774 h.agree (rest t A B), row789 h.agree (rest t A B)⟩⟩, ⟨⟨row853 h.agree (rest t A B), row854 h.agree (rest t A B)⟩, ⟨row863 h.agree (rest t A B), row903 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row904 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row927 h.agree (rest t A B)⟩, ⟨row928 h.agree (rest t A B), row969 h.agree (rest t A B)⟩⟩, ⟨⟨row970 h.agree (rest t A B), row1000 h.agree (rest t A B)⟩, ⟨row1048 h.agree (rest t A B), row1049 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1050 h.agree (rest t A B), row1115 h.agree (rest t A B)⟩, ⟨row1116 h.agree (rest t A B), row1122 h.agree (rest t A B)⟩⟩, ⟨⟨row1182 h.agree (rest t A B), row1185 h.agree (rest t A B)⟩, ⟨row1188 h.agree (rest t A B), row1193 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1261 h.agree (rest t A B), row1262 h.agree (rest t A B)⟩, ⟨row1268 h.agree (rest t A B), row1287 h.agree (rest t A B)⟩⟩, ⟨⟨row1288 h.agree (rest t A B), row1337 h.agree (rest t A B)⟩, ⟨row1344 h.agree (rest t A B), row1348 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1353 h.agree (rest t A B), row1451 h.agree (rest t A B)⟩, ⟨row1452 h.agree (rest t A B), row1482 h.agree (rest t A B)⟩⟩, ⟨⟨row1495 h.agree (rest t A B), row1496 h.agree (rest t A B)⟩, ⟨row1523 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1524 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row2103 h.agree (rest t A B), row2104 h.agree (rest t A B)⟩, ⟨row2153 h.agree (rest t A B), row2154 h.agree (rest t A B)⟩⟩, ⟨⟨row2155 h.agree (rest t A B), row2156 h.agree (rest t A B)⟩, ⟨row2217 h.agree (rest t A B), row2218 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2295 h.agree (rest t A B), row2296 h.agree (rest t A B)⟩, ⟨row2361 h.agree (rest t A B), row2365 h.agree (rest t A B)⟩⟩, ⟨⟨row2366 h.agree (rest t A B), row2425 h.agree (rest t A B)⟩, ⟨row2435 h.agree (rest t A B), row2436 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2531 h.agree (rest t A B), row2532 h.agree (rest t A B)⟩, ⟨row2607 h.agree (rest t A B), row2608 h.agree (rest t A B)⟩⟩, ⟨⟨row2679 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2680 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2681 h.agree (rest t A B), row2682 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2733 h.agree (rest t A B), row2734 h.agree (rest t A B)⟩, ⟨row2795 h.agree (rest t A B), row2796 h.agree (rest t A B)⟩⟩, ⟨⟨row2873 h.agree (rest t A B), row2874 h.agree (rest t A B)⟩, ⟨row2940 h.agree (rest t A B), row2942 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2949 h.agree (rest t A B), row3008 h.agree (rest t A B)⟩, ⟨row3018 h.agree (rest t A B), row3023 h.agree (rest t A B)⟩⟩, ⟨⟨row3109 h.agree (rest t A B), row3110 h.agree (rest t A B)⟩, ⟨row3185 h.agree (rest t A B), row3186 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3257 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3258 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3259 h.agree (rest t A B), row3260 h.agree (rest t A B)⟩⟩, ⟨⟨row3262 h.agree (rest t A B), row3263 h.agree (rest t A B)⟩, ⟨row3331 h.agree (rest t A B), row3332 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3387 h.agree (rest t A B), row3388 h.agree (rest t A B)⟩, ⟨row3449 h.agree (rest t A B), row3450 h.agree (rest t A B)⟩⟩, ⟨⟨row3451 h.agree (rest t A B), row3452 h.agree (rest t A B)⟩, ⟨row3517 h.agree (rest t A B), row3518 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3528 h.agree (rest t A B), row3531 h.agree (rest t A B)⟩, ⟨row3533 h.agree (rest t A B), row3534 h.agree (rest t A B)⟩⟩, ⟨⟨row3625 h.agree (rest t A B), row3626 h.agree (rest t A B)⟩, ⟨row3628 h.agree (rest t A B), row3696 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3713 h.agree (rest t A B), row3714 h.agree (rest t A B)⟩, ⟨row3783 h.agree (rest t A B), row3784 h.agree (rest t A B)⟩⟩, ⟨⟨row3837 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3838 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3841 h.agree (rest t A B), row3842 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3899 h.agree (rest t A B), row3901 h.agree (rest t A B)⟩, ⟨row3902 h.agree (rest t A B), row3914 h.agree (rest t A B)⟩⟩, ⟨⟨row3975 h.agree (rest t A B), row3976 h.agree (rest t A B)⟩, ⟨row3977 h.agree (rest t A B), row3978 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3983 h.agree (rest t A B), row4049 h.agree (rest t A B)⟩, ⟨row4050 h.agree (rest t A B), row4069 h.agree (rest t A B)⟩⟩, ⟨⟨row4070 h.agree (rest t A B), row4129 h.agree (rest t A B)⟩, ⟨row4130 h.agree (rest t A B), row4131 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4181 h.agree (rest t A B), row4201 h.agree (rest t A B)⟩, ⟨row4202 h.agree (rest t A B), row4244 h.agree (rest t A B)⟩⟩, ⟨⟨row4246 h.agree (rest t A B), row4251 h.agree (rest t A B)⟩, ⟨row4252 h.agree (rest t A B), row4259 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4260 h.agree (rest t A B), row4267 h.agree (rest t A B)⟩, ⟨row4357 h.agree (rest t A B), row4358 h.agree (rest t A B)⟩⟩, ⟨⟨row4360 h.agree (rest t A B), row4371 h.agree (rest t A B)⟩, ⟨row4372 h.agree (rest t A B), row4433 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4434 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4435 h.agree (rest t A B)⟩, ⟨row4487 h.agree (rest t A B), row4489 h.agree (rest t A B)⟩⟩, ⟨⟨row4559 h.agree (rest t A B), row4567 h.agree (rest t A B)⟩, ⟨row4625 h.agree (rest t A B), row4685 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4737 h.agree (rest t A B), row4809 h.agree (rest t A B)⟩, ⟨row4823 h.agree (rest t A B), row4913 h.agree (rest t A B)⟩⟩, ⟨⟨row4989 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4991 h.agree (rest t A B)⟩, ⟨row5043 h.agree (rest t A B), row5117 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5181 h.agree (rest t A B), row5241 h.agree (rest t A B)⟩, ⟨row5293 h.agree (rest t A B), row5371 h.agree (rest t A B)⟩⟩, ⟨⟨row5469 h.agree (rest t A B), row5545 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5553 h.agree (rest t A B), row5554 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5611 h.agree (rest t A B), row5625 h.agree (rest t A B)⟩, ⟨row5626 h.agree (rest t A B), row5711 h.agree (rest t A B)⟩⟩, ⟨⟨row5712 h.agree (rest t A B), row5771 h.agree (rest t A B)⟩, ⟨row5772 h.agree (rest t A B), row5833 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5834 h.agree (rest t A B), row5893 h.agree (rest t A B)⟩, ⟨row5894 h.agree (rest t A B), row5903 h.agree (rest t A B)⟩⟩, ⟨⟨row5977 h.agree (rest t A B), row5983 h.agree (rest t A B)⟩, ⟨row5984 h.agree (rest t A B), row6045 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6046 h.agree (rest t A B), row6117 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6118 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6127 h.agree (rest t A B)⟩⟩, ⟨⟨row6128 h.agree (rest t A B), row6178 h.agree (rest t A B)⟩, ⟨row6179 h.agree (rest t A B), row6180 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6199 h.agree (rest t A B), row6200 h.agree (rest t A B)⟩, ⟨row6262 h.agree (rest t A B), row6263 h.agree (rest t A B)⟩⟩, ⟨⟨row6264 h.agree (rest t A B), row6325 h.agree (rest t A B)⟩, ⟨row6326 h.agree (rest t A B), row6339 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6340 h.agree (rest t A B), row6394 h.agree (rest t A B)⟩, ⟨row6397 h.agree (rest t A B), row6399 h.agree (rest t A B)⟩⟩, ⟨⟨row6400 h.agree (rest t A B), row6401 h.agree (rest t A B)⟩, ⟨row6402 h.agree (rest t A B), row6477 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row6478 h.agree (rest t A B), row6491 h.agree (rest t A B)⟩, ⟨row6492 h.agree (rest t A B), row6507 h.agree (rest t A B)⟩⟩, ⟨⟨row6508 h.agree (rest t A B), row6553 h.agree (rest t A B)⟩, ⟨row6561 h.agree (rest t A B), row6562 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6566 h.agree (rest t A B), row6567 h.agree (rest t A B)⟩, ⟨row6568 h.agree (rest t A B), row6665 h.agree (rest t A B)⟩⟩, ⟨⟨row6666 h.agree (rest t A B), row6667 h.agree (rest t A B)⟩, ⟨row6668 h.agree (rest t A B), row6687 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6688 h.agree (rest t A B), row6711 h.agree (rest t A B)⟩, ⟨row6712 h.agree (rest t A B), row6739 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6740 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7311 h.agree (rest t A B)⟩, ⟨row7312 h.agree (rest t A B), row7367 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7368 h.agree (rest t A B), row7417 h.agree (rest t A B)⟩, ⟨row7418 h.agree (rest t A B), row7487 h.agree (rest t A B)⟩⟩, ⟨⟨row7488 h.agree (rest t A B), row7551 h.agree (rest t A B)⟩, ⟨row7556 h.agree (rest t A B), row7622 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7627 h.agree (rest t A B), row7711 h.agree (rest t A B)⟩, ⟨row7712 h.agree (rest t A B), row7793 h.agree (rest t A B)⟩⟩, ⟨⟨row7794 h.agree (rest t A B), row7869 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7870 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7873 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7874 h.agree (rest t A B), row7929 h.agree (rest t A B)⟩, ⟨row7930 h.agree (rest t A B), row7979 h.agree (rest t A B)⟩⟩, ⟨⟨row7980 h.agree (rest t A B), row8049 h.agree (rest t A B)⟩, ⟨row8050 h.agree (rest t A B), row8115 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8116 h.agree (rest t A B), row8119 h.agree (rest t A B)⟩, ⟨row8177 h.agree (rest t A B), row8178 h.agree (rest t A B)⟩⟩, ⟨⟨row8189 h.agree (rest t A B), row8273 h.agree (rest t A B)⟩, ⟨row8274 h.agree (rest t A B), row8355 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8356 h.agree (rest t A B), row8431 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8432 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8991 h.agree (rest t A B)⟩⟩, ⟨⟨row8992 h.agree (rest t A B), row9055 h.agree (rest t A B)⟩, ⟨row9056 h.agree (rest t A B), row9105 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9106 h.agree (rest t A B), row9179 h.agree (rest t A B)⟩, ⟨row9180 h.agree (rest t A B), row9255 h.agree (rest t A B)⟩⟩, ⟨⟨row9256 h.agree (rest t A B), row9318 h.agree (rest t A B)⟩, ⟨row9319 h.agree (rest t A B), row9355 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9392 h.agree (rest t A B), row9393 h.agree (rest t A B)⟩, ⟨row9466 h.agree (rest t A B), row9471 h.agree (rest t A B)⟩⟩, ⟨⟨row9559 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9560 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9562 h.agree (rest t A B), row9563 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9564 h.agree (rest t A B), row9627 h.agree (rest t A B)⟩, ⟨row9628 h.agree (rest t A B), row9677 h.agree (rest t A B)⟩⟩, ⟨⟨row9678 h.agree (rest t A B), row9751 h.agree (rest t A B)⟩, ⟨row9752 h.agree (rest t A B), row9827 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9828 h.agree (rest t A B), row9890 h.agree (rest t A B)⟩, ⟨row9891 h.agree (rest t A B), row9892 h.agree (rest t A B)⟩⟩, ⟨⟨row9961 h.agree (rest t A B), row9966 h.agree (rest t A B)⟩, ⟨row10031 h.agree (rest t A B), row10044 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10131 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10132 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11111 h.agree (rest t A B), row11112 h.agree (rest t A B)⟩⟩, ⟨⟨row11171 h.agree (rest t A B), row11172 h.agree (rest t A B)⟩, ⟨row11193 h.agree (rest t A B), row11279 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11280 h.agree (rest t A B), row11335 h.agree (rest t A B)⟩, ⟨row11337 h.agree (rest t A B), row11338 h.agree (rest t A B)⟩⟩, ⟨⟨row11401 h.agree (rest t A B), row11402 h.agree (rest t A B)⟩, ⟨row11477 h.agree (rest t A B), row11478 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11540 h.agree (rest t A B), row11545 h.agree (rest t A B)⟩, ⟨row11593 h.agree (rest t A B), row11594 h.agree (rest t A B)⟩⟩, ⟨⟨row11643 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11644 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11651 h.agree (rest t A B), row11652 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11698 h.agree (rest t A B), row11699 h.agree (rest t A B)⟩, ⟨row11700 h.agree (rest t A B), row11711 h.agree (rest t A B)⟩⟩, ⟨⟨row11773 h.agree (rest t A B), row11774 h.agree (rest t A B)⟩, ⟨row11836 h.agree (rest t A B), row11847 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row11848 h.agree (rest t A B), row11899 h.agree (rest t A B)⟩, ⟨row11900 h.agree (rest t A B), row11906 h.agree (rest t A B)⟩⟩, ⟨⟨row11978 h.agree (rest t A B), row11989 h.agree (rest t A B)⟩, ⟨row11990 h.agree (rest t A B), row12041 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12043 h.agree (rest t A B), row12051 h.agree (rest t A B)⟩, ⟨row12058 h.agree (rest t A B), row12062 h.agree (rest t A B)⟩⟩, ⟨⟨row12063 h.agree (rest t A B), row12148 h.agree (rest t A B)⟩, ⟨row12150 h.agree (rest t A B), row12161 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12162 h.agree (rest t A B), row12215 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12216 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12224 h.agree (rest t A B)⟩⟩, ⟨⟨row12270 h.agree (rest t A B), row12332 h.agree (rest t A B)⟩, ⟨row12386 h.agree (rest t A B), row12452 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12458 h.agree (rest t A B), row12518 h.agree (rest t A B)⟩, ⟨row12598 h.agree (rest t A B), row12602 h.agree (rest t A B)⟩⟩, ⟨⟨row12680 h.agree (rest t A B), row12756 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12764 h.agree (rest t A B), row12810 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12812 h.agree (rest t A B), row12872 h.agree (rest t A B)⟩, ⟨row12926 h.agree (rest t A B), row12994 h.agree (rest t A B)⟩⟩, ⟨⟨row12998 h.agree (rest t A B), row13058 h.agree (rest t A B)⟩, ⟨row13122 h.agree (rest t A B), row13130 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13138 h.agree (rest t A B), row13142 h.agree (rest t A B)⟩, ⟨row13220 h.agree (rest t A B), row13296 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13299 h.agree (rest t A B), row13303 h.agree (rest t A B)⟩, ⟨row13304 h.agree (rest t A B), row13359 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13360 h.agree (rest t A B), row13380 h.agree (rest t A B)⟩, ⟨row13441 h.agree (rest t A B), row13443 h.agree (rest t A B)⟩⟩, ⟨⟨row13444 h.agree (rest t A B), row13501 h.agree (rest t A B)⟩, ⟨row13502 h.agree (rest t A B), row13508 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13575 h.agree (rest t A B), row13576 h.agree (rest t A B)⟩, ⟨row13639 h.agree (rest t A B), row13640 h.agree (rest t A B)⟩⟩, ⟨⟨row13641 h.agree (rest t A B), row13708 h.agree (rest t A B)⟩, ⟨row13713 h.agree (rest t A B), row13715 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13763 h.agree (rest t A B), row13773 h.agree (rest t A B)⟩, ⟨row13774 h.agree (rest t A B), row13845 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13846 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13847 h.agree (rest t A B)⟩, ⟨row13848 h.agree (rest t A B), row13849 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13850 h.agree (rest t A B), row13909 h.agree (rest t A B)⟩, ⟨row13910 h.agree (rest t A B), row13961 h.agree (rest t A B)⟩⟩, ⟨⟨row13962 h.agree (rest t A B), row13972 h.agree (rest t A B)⟩, ⟨row13973 h.agree (rest t A B), row14015 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14016 h.agree (rest t A B), row14018 h.agree (rest t A B)⟩, ⟨row14089 h.agree (rest t A B), row14090 h.agree (rest t A B)⟩⟩, ⟨⟨row14153 h.agree (rest t A B), row14154 h.agree (rest t A B)⟩, ⟨row14159 h.agree (rest t A B), row14160 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14231 h.agree (rest t A B), row14232 h.agree (rest t A B)⟩, ⟨row14233 h.agree (rest t A B), row14292 h.agree (rest t A B)⟩⟩, ⟨⟨row14307 h.agree (rest t A B), row14308 h.agree (rest t A B)⟩, ⟨row14311 h.agree (rest t A B), row14379 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14380 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14381 h.agree (rest t A B)⟩, ⟨row14382 h.agree (rest t A B), row14443 h.agree (rest t A B)⟩⟩, ⟨⟨row14444 h.agree (rest t A B), row14495 h.agree (rest t A B)⟩, ⟨row14496 h.agree (rest t A B), row14549 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14550 h.agree (rest t A B), row14623 h.agree (rest t A B)⟩, ⟨row14624 h.agree (rest t A B), row14693 h.agree (rest t A B)⟩⟩, ⟨⟨row14696 h.agree (rest t A B), row14765 h.agree (rest t A B)⟩, ⟨row14766 h.agree (rest t A B), row14826 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14845 h.agree (rest t A B), row14846 h.agree (rest t A B)⟩, ⟨row14913 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14914 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row15457 h.agree (rest t A B), row15458 h.agree (rest t A B)⟩, ⟨row15523 h.agree (rest t A B), row15524 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15585 h.agree (rest t A B), row15586 h.agree (rest t A B)⟩, ⟨row15631 h.agree (rest t A B), row15632 h.agree (rest t A B)⟩⟩, ⟨⟨row15697 h.agree (rest t A B), row15698 h.agree (rest t A B)⟩, ⟨row15765 h.agree (rest t A B), row15766 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row15825 h.agree (rest t A B), row15826 h.agree (rest t A B)⟩, ⟨row15828 h.agree (rest t A B), row15878 h.agree (rest t A B)⟩⟩, ⟨⟨row15897 h.agree (rest t A B), row15898 h.agree (rest t A B)⟩, ⟨row15957 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15958 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨c15959 h, c15960 h⟩, ⟨c15961, c15962⟩⟩, ⟨⟨c15963, c15965⟩, ⟨c15966, c15967⟩⟩⟩⟩, ⟨⟨⟨⟨c15970, c15972⟩, ⟨c15974, c15975 h⟩⟩, ⟨⟨c15977, c15978⟩, ⟨c15979, c15980⟩⟩⟩, ⟨⟨⟨c15981, c15982⟩, ⟨c15983, c15990 h⟩⟩, ⟨⟨c15991 h, c15992⟩, ⟨c15993, c15994⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c15997, c15998⟩, ⟨c16001, c16002 h⟩⟩, ⟨⟨c16003, c16004 h⟩, ⟨c16005, c16006 h⟩⟩⟩, ⟨⟨⟨c16007, c16008⟩, ⟨c16012, c16021 h⟩⟩, ⟨⟨c16022 h, c16023⟩, ⟨c16024, c16025⟩⟩⟩⟩, ⟨⟨⟨⟨c16028, c16029⟩, ⟨c16037 h, c16038⟩⟩, ⟨⟨c16039, c16040⟩, ⟨c16042, c16043⟩⟩⟩, ⟨⟨⟨c16044, c16052 h⟩, ⟨c16053 h, c16054⟩⟩, ⟨⟨c16055, c16056⟩, ⟨c16059, c16060⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c16068 h, c16069⟩, ⟨c16070, c16071⟩⟩, ⟨⟨c16074, c16075⟩, ⟨c16078, c16080⟩⟩⟩, ⟨⟨⟨c16082, c16083 h⟩, ⟨c16085 h, c16098 h⟩⟩, ⟨⟨c16193, c16194⟩, ⟨c16196, c16198⟩⟩⟩⟩, ⟨⟨⟨⟨c16201 h, c16202 h⟩, ⟨c16203 h, c16204⟩⟩, ⟨⟨c16205, c16207⟩, ⟨c16209, c16212 h⟩⟩⟩, ⟨⟨⟨c16213 h, c16214 h⟩, ⟨c16309 h, c16310 h⟩⟩, ⟨⟨c16311 h, c16312 h⟩, ⟨c16313 h, c16314 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106214
