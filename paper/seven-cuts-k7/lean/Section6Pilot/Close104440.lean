import Section6Pilot.Attach104440
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch02
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104440
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104440 Attach104440 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 541 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 544 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 545 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4
  | 546 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6
  | 547 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 548 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3
  | 549 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5
  | 550 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 551 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4
  | 552 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6
  | 553 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩
  | 554 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3
  | 555 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6
  | 556 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 559 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 560 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3
  | 561 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104440.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach104440.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach104440.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach104440.val Selector.valuation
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

private theorem aux541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 541 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 541 (by decide)]
  rfl

private theorem aux544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 544 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 544 (by decide)]
  rfl

private theorem aux545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 545 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 545 (by decide)]
  rfl

private theorem aux546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 546 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 546 (by decide)]
  rfl

private theorem aux547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 547 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 547 (by decide)]
  rfl

private theorem aux548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 548 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 548 (by decide)]
  rfl

private theorem aux549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 549 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 549 (by decide)]
  rfl

private theorem aux550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 550 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 550 (by decide)]
  rfl

private theorem aux551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 551 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 551 (by decide)]
  rfl

private theorem aux552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 552 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 552 (by decide)]
  rfl

private theorem aux553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 553 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 553 (by decide)]
  rfl

private theorem aux554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 554 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 554 (by decide)]
  rfl

private theorem aux555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 555 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 555 (by decide)]
  rfl

private theorem aux556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 556 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 556 (by decide)]
  rfl

private theorem aux559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 559 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 559 (by decide)]
  rfl

private theorem aux560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 560 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 560 (by decide)]
  rfl

private theorem aux561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 561 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach104440.val Selector.valuation
  rw [Membership.selector 561 (by decide)]
  rfl

private theorem c13612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c13613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 541 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux541.mpr h3)

private theorem c13614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 541 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux541.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 541 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat false 38 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux541.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 541 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux541.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c13619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 541 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux541.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 541 → ¬ v t A B 28 → False := by
  intro p deny
  exact deny ((litPat false 27 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux541.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c13628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 544 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux544.mpr h3)

private theorem c13629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 544 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux544.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 544 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux544.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 544 → ¬ v t A B 38 → False := by
  intro p deny
  exact deny ((litPat false 37 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux544.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 545 → ¬ v t A B 66 → ¬ v t A B 67 → ¬ v t A B 68 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 48) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [66, 67, 68] (by decide +kernel) (aux545.mp p).2

private theorem c13641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 546 → ¬ v t A B 63 → ¬ v t A B 67 → ¬ v t A B 71 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [63, 67, 71] (by decide +kernel) (aux546.mp p).2

private theorem c13642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 544 → ¬ v t A B 545 → ¬ v t A B 546 → ¬ v t A B 67 → False := by
  intro p n0 n1 nb
  rcases (aux544.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux545.mpr hp)
  · exact n1 (aux546.mpr hq)

private theorem c13643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 64 → ¬ v t A B 70 → ¬ v t A B 65 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c13644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 64 → ¬ v t A B 70 → ¬ v t A B 63 → ¬ v t A B 547 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux547.mpr h3)

private theorem c13645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 547 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux547.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 547 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 38 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux547.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 547 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux547.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 548 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,5,4,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux548.mp p).1)

private theorem c13656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 549 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux549.mp p).1)

private theorem c13658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 547 → ¬ v t A B 548 → ¬ v t A B 549 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux547.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux548.mpr hp)
  · exact n1 (aux549.mpr hq)

private theorem c13659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 64 → ¬ v t A B 65 → ¬ v t A B 67 → ¬ v t A B 550 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux550.mpr h3)

private theorem c13661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 550 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux550.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 550 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux550.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c13665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 550 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat true 37 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux550.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 550 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux550.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c13670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 551 → ¬ v t A B 4 → ¬ v t A B 5 → ¬ v t A B 6 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 48) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [4, 5, 6] (by decide +kernel) (aux551.mp p).2

private theorem c13672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 552 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨4,6,3,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux552.mp p).2

private theorem c13673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 550 → ¬ v t A B 551 → ¬ v t A B 552 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux550.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux551.mpr hp)
  · exact n1 (aux552.mpr hq)

private theorem c13674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c13675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 553 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux553.mpr h3)

private theorem c13676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 553 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux553.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 553 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux553.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 553 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux553.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c13681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 553 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux553.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 554 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux554.mp p).1)

private theorem c13686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 554 → ¬ v t A B 63 → ¬ v t A B 64 → ¬ v t A B 65 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [63, 64, 65] (by decide +kernel) (aux554.mp p).2

private theorem c13687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 555 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux555.mp p).1)

private theorem c13688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 555 → ¬ v t A B 63 → ¬ v t A B 67 → ¬ v t A B 71 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [63, 67, 71] (by decide +kernel) (aux555.mp p).2

private theorem c13689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 553 → ¬ v t A B 554 → ¬ v t A B 555 → ¬ v t A B 63 → False := by
  intro p n0 n1 nb
  rcases (aux553.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux554.mpr hp)
  · exact n1 (aux555.mpr hq)

private theorem c13690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 556 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux556.mpr h3)

private theorem c13691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 556 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux556.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 556 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux556.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 556 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux556.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 66 → ¬ v t A B 68 → ¬ v t A B 69 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c13706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 66 → ¬ v t A B 68 → ¬ v t A B 63 → ¬ v t A B 559 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux559.mpr h3)

private theorem c13707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux559.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c13708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux559.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c13710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat true 19 [0, 0, 1, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux559.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c13711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux559.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c13712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux559.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c13714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux559.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c13716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 560 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux560.mp p).1)

private theorem c13717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 560 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 40) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 2, 3] (by decide +kernel) (aux560.mp p).2

private theorem c13718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 561 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux561.mp p).1)

private theorem c13719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 561 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 7 96) (fun q => TradeIndex.armTest ⟨3,6,4,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux561.mp p).2

private theorem c13720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 560 → ¬ v t A B 561 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux559.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux560.mpr hp)
  · exact n1 (aux561.mpr hq)

private theorem c13834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 1 → ¬ v t A B 37 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 36 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true) j hj)

private theorem c13835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 1 → ¬ v t A B 27 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 26 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true) j hj)

private theorem c13836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 1 → ¬ v t A B 12 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true) j hj)

private theorem c13837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 63 → ¬ v t A B 99 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 36 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true) j hj)

private theorem c13838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 63 → ¬ v t A B 89 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 26 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true) j hj)

private theorem c13839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 63 → ¬ v t A B 74 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 4 j = true) j hj)

private theorem c13934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 5 → ¬ v t A B 41 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 40 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true) j hj)

private theorem c13935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 5 → ¬ v t A B 31 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true) j hj)

private theorem c13936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 5 → ¬ v t A B 17 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true) j hj)

private theorem c13937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 67 → ¬ v t A B 103 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 40 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true) j hj)

private theorem c13938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 67 → ¬ v t A B 93 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 30 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true) j hj)

private theorem c13939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104440) : v t A B 67 → ¬ v t A B 79 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 104440 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 104440 3 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104440 i j = true) : False := by
  have agree : Realizes G t 104440 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104440 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104440.unsat (v t A B) (show R104440.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 5 (by decide), no 6 (by decide)⟩, ⟨no 7 (by decide), no 8 (by decide)⟩⟩⟩, ⟨⟨⟨no 11 (by decide), no 12 (by decide)⟩, ⟨no 15 (by decide), no 16 (by decide)⟩⟩, ⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 26 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 27 (by decide), no 28 (by decide)⟩, ⟨no 30 (by decide), no 34 (by decide)⟩⟩, ⟨⟨no 36 (by decide), no 37 (by decide)⟩, ⟨no 38 (by decide), no 39 (by decide)⟩⟩⟩, ⟨⟨⟨no 40 (by decide), no 41 (by decide)⟩, ⟨no 42 (by decide), no 43 (by decide)⟩⟩, ⟨⟨no 46 (by decide), row300 h.agree (rest t A B)⟩, ⟨row301 h.agree (rest t A B), row302 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row303 h.agree (rest t A B), row306 h.agree (rest t A B)⟩, ⟨row307 h.agree (rest t A B), row360 h.agree (rest t A B)⟩⟩, ⟨⟨row361 h.agree (rest t A B), row362 h.agree (rest t A B)⟩, ⟨row363 h.agree (rest t A B), row420 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row421 h.agree (rest t A B), row422 h.agree (rest t A B)⟩, ⟨row423 h.agree (rest t A B), row482 h.agree (rest t A B)⟩⟩, ⟨⟨row483 h.agree (rest t A B), row510 h.agree (rest t A B)⟩, ⟨row511 h.agree (rest t A B), row547 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row560 h.agree (rest t A B), row561 h.agree (rest t A B)⟩, ⟨row566 h.agree (rest t A B), row567 h.agree (rest t A B)⟩⟩, ⟨⟨row576 h.agree (rest t A B), row658 h.agree (rest t A B)⟩, ⟨row659 h.agree (rest t A B), row662 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row663 h.agree (rest t A B), row730 h.agree (rest t A B)⟩, ⟨row731 h.agree (rest t A B), row734 h.agree (rest t A B)⟩⟩, ⟨⟨row735 h.agree (rest t A B), row802 h.agree (rest t A B)⟩, ⟨row803 h.agree (rest t A B), row812 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row813 h.agree (rest t A B), row852 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row853 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row854 h.agree (rest t A B)⟩⟩, ⟨⟨row855 h.agree (rest t A B), row857 h.agree (rest t A B)⟩, ⟨row859 h.agree (rest t A B), row860 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row861 h.agree (rest t A B), row918 h.agree (rest t A B)⟩, ⟨row919 h.agree (rest t A B), row920 h.agree (rest t A B)⟩⟩, ⟨⟨row921 h.agree (rest t A B), row978 h.agree (rest t A B)⟩, ⟨row979 h.agree (rest t A B), row980 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row981 h.agree (rest t A B), row1038 h.agree (rest t A B)⟩, ⟨row1039 h.agree (rest t A B), row1040 h.agree (rest t A B)⟩⟩, ⟨⟨row1041 h.agree (rest t A B), row1062 h.agree (rest t A B)⟩, ⟨row1063 h.agree (rest t A B), row1067 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1104 h.agree (rest t A B), row1105 h.agree (rest t A B)⟩, ⟨row1111 h.agree (rest t A B), row1117 h.agree (rest t A B)⟩⟩, ⟨⟨row1119 h.agree (rest t A B), row1122 h.agree (rest t A B)⟩, ⟨row1123 h.agree (rest t A B), row1124 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1125 h.agree (rest t A B), row1216 h.agree (rest t A B)⟩, ⟨row1217 h.agree (rest t A B), row1218 h.agree (rest t A B)⟩⟩, ⟨⟨row1219 h.agree (rest t A B), row1221 h.agree (rest t A B)⟩, ⟨row1288 h.agree (rest t A B), row1289 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1290 h.agree (rest t A B), row1291 h.agree (rest t A B)⟩, ⟨row1292 h.agree (rest t A B), row1293 h.agree (rest t A B)⟩⟩, ⟨⟨row1360 h.agree (rest t A B), row1361 h.agree (rest t A B)⟩, ⟨row1368 h.agree (rest t A B), row1369 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1371 h.agree (rest t A B), row1410 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1411 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1936 h.agree (rest t A B)⟩⟩, ⟨⟨row1937 h.agree (rest t A B), row1982 h.agree (rest t A B)⟩, ⟨row1983 h.agree (rest t A B), row2060 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2061 h.agree (rest t A B), row2110 h.agree (rest t A B)⟩, ⟨row2111 h.agree (rest t A B), row2170 h.agree (rest t A B)⟩⟩, ⟨⟨row2175 h.agree (rest t A B), row2224 h.agree (rest t A B)⟩, ⟨row2225 h.agree (rest t A B), row2312 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2323 h.agree (rest t A B), row2394 h.agree (rest t A B)⟩, ⟨row2395 h.agree (rest t A B), row2466 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2467 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2470 h.agree (rest t A B)⟩, ⟨row2471 h.agree (rest t A B), row2516 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2517 h.agree (rest t A B), row2519 h.agree (rest t A B)⟩, ⟨row2521 h.agree (rest t A B), row2596 h.agree (rest t A B)⟩⟩, ⟨⟨row2597 h.agree (rest t A B), row2648 h.agree (rest t A B)⟩, ⟨row2649 h.agree (rest t A B), row2651 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2715 h.agree (rest t A B), row2719 h.agree (rest t A B)⟩, ⟨row2724 h.agree (rest t A B), row2725 h.agree (rest t A B)⟩⟩, ⟨⟨row2776 h.agree (rest t A B), row2777 h.agree (rest t A B)⟩, ⟨row2789 h.agree (rest t A B), row2839 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2857 h.agree (rest t A B), row2870 h.agree (rest t A B)⟩, ⟨row2871 h.agree (rest t A B), row2942 h.agree (rest t A B)⟩⟩, ⟨⟨row2943 h.agree (rest t A B), row2944 h.agree (rest t A B)⟩, ⟨row2945 h.agree (rest t A B), row3008 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3009 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3546 h.agree (rest t A B)⟩, ⟨row3547 h.agree (rest t A B), row3592 h.agree (rest t A B)⟩⟩, ⟨⟨row3593 h.agree (rest t A B), row3668 h.agree (rest t A B)⟩, ⟨row3669 h.agree (rest t A B), row3720 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3721 h.agree (rest t A B), row3780 h.agree (rest t A B)⟩, ⟨row3781 h.agree (rest t A B), row3866 h.agree (rest t A B)⟩⟩, ⟨⟨row3867 h.agree (rest t A B), row3922 h.agree (rest t A B)⟩, ⟨row3923 h.agree (rest t A B), row4044 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4045 h.agree (rest t A B), row4076 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4077 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4080 h.agree (rest t A B)⟩⟩, ⟨⟨row4081 h.agree (rest t A B), row4126 h.agree (rest t A B)⟩, ⟨row4127 h.agree (rest t A B), row4129 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4204 h.agree (rest t A B), row4205 h.agree (rest t A B)⟩, ⟨row4258 h.agree (rest t A B), row4259 h.agree (rest t A B)⟩⟩, ⟨⟨row4261 h.agree (rest t A B), row4322 h.agree (rest t A B)⟩, ⟨row4323 h.agree (rest t A B), row4329 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4386 h.agree (rest t A B), row4387 h.agree (rest t A B)⟩, ⟨row4413 h.agree (rest t A B), row4449 h.agree (rest t A B)⟩⟩, ⟨⟨row4456 h.agree (rest t A B), row4467 h.agree (rest t A B)⟩, ⟨row4554 h.agree (rest t A B), row4555 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4569 h.agree (rest t A B), row4618 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4619 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5662 h.agree (rest t A B)⟩⟩, ⟨⟨row5663 h.agree (rest t A B), row5708 h.agree (rest t A B)⟩, ⟨row5709 h.agree (rest t A B), row5712 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5788 h.agree (rest t A B), row5789 h.agree (rest t A B)⟩, ⟨row5840 h.agree (rest t A B), row5841 h.agree (rest t A B)⟩⟩, ⟨⟨row5842 h.agree (rest t A B), row5905 h.agree (rest t A B)⟩, ⟨row5908 h.agree (rest t A B), row5910 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5968 h.agree (rest t A B), row5969 h.agree (rest t A B)⟩, ⟨row5996 h.agree (rest t A B), row6031 h.agree (rest t A B)⟩⟩, ⟨⟨row6044 h.agree (rest t A B), row6050 h.agree (rest t A B)⟩, ⟨row6134 h.agree (rest t A B), row6135 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6136 h.agree (rest t A B), row6137 h.agree (rest t A B)⟩, ⟨row6200 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6201 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6212 h.agree (rest t A B), row6213 h.agree (rest t A B)⟩, ⟨row6257 h.agree (rest t A B), row6258 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6259 h.agree (rest t A B), row6334 h.agree (rest t A B)⟩, ⟨row6335 h.agree (rest t A B), row6336 h.agree (rest t A B)⟩⟩, ⟨⟨row6337 h.agree (rest t A B), row6386 h.agree (rest t A B)⟩, ⟨row6387 h.agree (rest t A B), row6446 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6447 h.agree (rest t A B), row6449 h.agree (rest t A B)⟩, ⟨row6500 h.agree (rest t A B), row6501 h.agree (rest t A B)⟩⟩, ⟨⟨row6588 h.agree (rest t A B), row6593 h.agree (rest t A B)⟩, ⟨row6595 h.agree (rest t A B), row6670 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6671 h.agree (rest t A B), row6742 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6743 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7272 h.agree (rest t A B)⟩⟩, ⟨⟨row7273 h.agree (rest t A B), row7318 h.agree (rest t A B)⟩, ⟨row7319 h.agree (rest t A B), row7322 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row7323 h.agree (rest t A B), row7344 h.agree (rest t A B)⟩, ⟨row7396 h.agree (rest t A B), row7397 h.agree (rest t A B)⟩⟩, ⟨⟨row7450 h.agree (rest t A B), row7451 h.agree (rest t A B)⟩, ⟨row7452 h.agree (rest t A B), row7453 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7468 h.agree (rest t A B), row7514 h.agree (rest t A B)⟩, ⟨row7515 h.agree (rest t A B), row7520 h.agree (rest t A B)⟩⟩, ⟨⟨row7521 h.agree (rest t A B), row7578 h.agree (rest t A B)⟩, ⟨row7579 h.agree (rest t A B), row7590 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7604 h.agree (rest t A B), row7605 h.agree (rest t A B)⟩, ⟨row7640 h.agree (rest t A B), row7641 h.agree (rest t A B)⟩⟩, ⟨⟨row7648 h.agree (rest t A B), row7655 h.agree (rest t A B)⟩, ⟨row7660 h.agree (rest t A B), row7672 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7744 h.agree (rest t A B), row7746 h.agree (rest t A B)⟩, ⟨row7747 h.agree (rest t A B), row7748 h.agree (rest t A B)⟩⟩, ⟨⟨row7760 h.agree (rest t A B), row7778 h.agree (rest t A B)⟩, ⟨row7810 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7811 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7822 h.agree (rest t A B), row7823 h.agree (rest t A B)⟩, ⟨row7867 h.agree (rest t A B), row7884 h.agree (rest t A B)⟩⟩, ⟨⟨row7944 h.agree (rest t A B), row7945 h.agree (rest t A B)⟩, ⟨row7997 h.agree (rest t A B), row8002 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8059 h.agree (rest t A B), row8072 h.agree (rest t A B)⟩, ⟨row8110 h.agree (rest t A B), row8111 h.agree (rest t A B)⟩⟩, ⟨⟨row8143 h.agree (rest t A B), row8203 h.agree (rest t A B)⟩, ⟨row8218 h.agree (rest t A B), row8278 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8279 h.agree (rest t A B), row8281 h.agree (rest t A B)⟩, ⟨row8283 h.agree (rest t A B), row8352 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row8353 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10183 h.agree (rest t A B)⟩, ⟨row10184 h.agree (rest t A B), row10236 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10237 h.agree (rest t A B), row10290 h.agree (rest t A B)⟩, ⟨row10291 h.agree (rest t A B), row10352 h.agree (rest t A B)⟩⟩, ⟨⟨row10355 h.agree (rest t A B), row10420 h.agree (rest t A B)⟩, ⟨row10421 h.agree (rest t A B), row10484 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10485 h.agree (rest t A B), row10546 h.agree (rest t A B)⟩, ⟨row10547 h.agree (rest t A B), row10613 h.agree (rest t A B)⟩⟩, ⟨⟨row10614 h.agree (rest t A B), row10678 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10679 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12630 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12684 h.agree (rest t A B), row12730 h.agree (rest t A B)⟩, ⟨row12798 h.agree (rest t A B), row12874 h.agree (rest t A B)⟩⟩, ⟨⟨row12930 h.agree (rest t A B), row12986 h.agree (rest t A B)⟩, ⟨row13062 h.agree (rest t A B), row13112 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row13115 h.agree (rest t A B), row13122 h.agree (rest t A B)⟩, ⟨row13128 h.agree (rest t A B), row13134 h.agree (rest t A B)⟩⟩, ⟨⟨row13139 h.agree (rest t A B), row13198 h.agree (rest t A B)⟩, ⟨row13199 h.agree (rest t A B), row13207 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13208 h.agree (rest t A B), row13252 h.agree (rest t A B)⟩, ⟨row13253 h.agree (rest t A B), row13260 h.agree (rest t A B)⟩⟩, ⟨⟨row13263 h.agree (rest t A B), row13312 h.agree (rest t A B)⟩, ⟨row13313 h.agree (rest t A B), row13319 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13320 h.agree (rest t A B), row13384 h.agree (rest t A B)⟩, ⟨row13385 h.agree (rest t A B), row13393 h.agree (rest t A B)⟩⟩, ⟨⟨row13394 h.agree (rest t A B), row13444 h.agree (rest t A B)⟩, ⟨row13445 h.agree (rest t A B), row13451 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13452 h.agree (rest t A B), row13453 h.agree (rest t A B)⟩, ⟨row13516 h.agree (rest t A B), row13517 h.agree (rest t A B)⟩⟩, ⟨⟨row13520 h.agree (rest t A B), row13525 h.agree (rest t A B)⟩, ⟨row13557 h.agree (rest t A B), row13558 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13560 h.agree (rest t A B), row13562 h.agree (rest t A B)⟩, ⟨row13563 h.agree (rest t A B), row13610 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13611 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c13612 h⟩, ⟨c13613 h, c13614⟩⟩⟩, ⟨⟨⟨c13615, c13616⟩, ⟨c13619, c13620⟩⟩, ⟨⟨c13628 h, c13629⟩, ⟨c13630, c13634⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c13639 h, c13641 h⟩, ⟨c13642, c13643 h⟩⟩, ⟨⟨c13644 h, c13645⟩, ⟨c13646, c13650⟩⟩⟩, ⟨⟨⟨c13654, c13656⟩, ⟨c13658, c13659 h⟩⟩, ⟨⟨c13661, c13663⟩, ⟨c13665, c13667⟩⟩⟩⟩, ⟨⟨⟨⟨c13670 h, c13672 h⟩, ⟨c13673, c13674 h⟩⟩, ⟨⟨c13675 h, c13676⟩, ⟨c13677, c13680⟩⟩⟩, ⟨⟨⟨c13681, c13685⟩, ⟨c13686 h, c13687⟩⟩, ⟨⟨c13688 h, c13689⟩, ⟨c13690 h, c13691⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c13692, c13696⟩, ⟨c13705 h, c13706 h⟩⟩, ⟨⟨c13707, c13708⟩, ⟨c13710, c13711⟩⟩⟩, ⟨⟨⟨c13712, c13714⟩, ⟨c13716, c13717 h⟩⟩, ⟨⟨c13718, c13719 h⟩, ⟨c13720, c13834 h⟩⟩⟩⟩, ⟨⟨⟨⟨c13835 h, c13836 h⟩, ⟨c13837 h, c13838 h⟩⟩, ⟨⟨c13839 h, c13934 h⟩, ⟨c13935 h, c13936 h⟩⟩⟩, ⟨⟨c13937 h, c13938 h⟩, c13939 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104440
