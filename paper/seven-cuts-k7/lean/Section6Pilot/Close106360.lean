import Section6Pilot.Attach106360
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch02
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106360
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106360 Attach106360 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 583 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 586 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩
  | 589 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩
  | 592 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩
  | 598 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩
  | 601 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 602 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3
  | 603 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6
  | 604 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 616 => endFull t B A {0,1,2} {3,5,6} 4 3
  | 623 => ordFull t B {0,1,2} {3,5,6} 4 5
  | 624 => ordFull t B {0,1,2} {3,5,6} 4 6
  | 625 => ordFull t A {3,5,6} {0,1,2} 4 1
  | 626 => ordFull t B {3,5,6} {0,1,2} 4 1
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach106360.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach106360.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach106360.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach106360.val Selector.valuation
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

private theorem aux583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 583 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 583 (by decide)]
  rfl

private theorem aux586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 586 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 586 (by decide)]
  rfl

private theorem aux589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 589 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 589 (by decide)]
  rfl

private theorem aux592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 592 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 592 (by decide)]
  rfl

private theorem aux598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 598 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 598 (by decide)]
  rfl

private theorem aux601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 601 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 601 (by decide)]
  rfl

private theorem aux602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 602 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 602 (by decide)]
  rfl

private theorem aux603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 603 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 603 (by decide)]
  rfl

private theorem aux604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 604 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 604 (by decide)]
  rfl

private theorem aux616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 616 ↔ endFull t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 616 (by decide)]
  rfl

private theorem aux623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 623 ↔ ordFull t B {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 623 (by decide)]
  rfl

private theorem aux624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 624 ↔ ordFull t B {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 624 (by decide)]
  rfl

private theorem aux625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 625 ↔ ordFull t A {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 625 (by decide)]
  rfl

private theorem aux626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 626 ↔ ordFull t B {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach106360.val Selector.valuation
  rw [Membership.selector 626 (by decide)]
  rfl

private theorem c16049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 583 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux583.mpr h3)

private theorem c16051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 583 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux583.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c16052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 583 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux583.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 583 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,4,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux583.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 586 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux586.mpr h3)

private theorem c16067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 586 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux586.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 586 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat false 35 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux586.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c16069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 586 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat false 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux586.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c16071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 586 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat false 39 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux586.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 586 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat false 29 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux586.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c16073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 586 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux586.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c16080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 69 → ¬ v t A B 75 → ¬ v t A B 70 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 69 → ¬ v t A B 75 → ¬ v t A B 68 → ¬ v t A B 589 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux589.mpr h3)

private theorem c16082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 589 → ¬ v t A B 70 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux589.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c16096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 69 → ¬ v t A B 70 → ¬ v t A B 72 → ¬ v t A B 592 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face ⟨4,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux592.mpr h3)

private theorem c16098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 592 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux592.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 592 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat true 35 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux592.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c16100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 592 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 0, 1, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux592.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c16102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 592 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat true 39 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux592.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 592 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat true 29 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux592.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c16104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 592 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 0, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux592.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c16111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 598 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux598.mpr h3)

private theorem c16129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 598 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux598.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 598 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat false 33 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux598.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c16133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 598 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux598.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 598 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat false 31 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux598.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c16142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 71 → ¬ v t A B 73 → ¬ v t A B 74 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c16143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 71 → ¬ v t A B 73 → ¬ v t A B 68 → ¬ v t A B 601 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux601.mpr h3)

private theorem c16153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 602 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 0, 1, 2, 3, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux602.mp p).1)

private theorem c16155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 603 → ¬ v t A B 70 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.armFace ⟨3,6,4,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux603.mp p).1)

private theorem c16157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 601 → ¬ v t A B 602 → ¬ v t A B 603 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux601.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux602.mpr hp)
  · exact n1 (aux603.mpr hq)

private theorem c16158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 71 → ¬ v t A B 74 → ¬ v t A B 72 → ¬ v t A B 604 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux604.mpr h3)

private theorem c16160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 604 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux604.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c16161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 604 → ¬ v t A B 101 → False := by
  intro p deny
  exact deny ((litPat true 33 [0, 1, 0, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux604.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c16164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 604 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux604.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c16165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 604 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat true 31 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux604.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c16173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 24 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,2⟩) h (by decide) (by decide) ((litPat false 23 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c16175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 91 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,2⟩) h.flip (by decide) (by decide) ((litPat true 23 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c16178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 68 → ¬ v t A B 74 → ¬ v t A B 70 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c16228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := (aux616.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 623 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux623.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 38 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux624.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 38 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 68 → ¬ v t A B 616 → ¬ v t A B 623 → ¬ v t A B 624 → ¬ v t A B 76 → False := by
  intro p na616 na623 na624 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106360 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 106360 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na616 (aux616.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106360 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na623 (aux623.mpr hand)
    · exact na624 (aux624.mpr hand)

private theorem c16275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 29 → False := by
  intro p deny
  have mem := (aux625.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 28 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux625.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 625 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux625.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 1 → ¬ v t A B 625 → ¬ v t A B 39 → False := by
  intro p na625 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 38 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na625 (aux625.mpr hand)

private theorem c16284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 1 → ¬ v t A B 625 → ¬ v t A B 29 → False := by
  intro p na625 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 28 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na625 (aux625.mpr hand)

private theorem c16285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 1 → ¬ v t A B 625 → ¬ v t A B 12 → False := by
  intro p na625 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na625 (aux625.mpr hand)

private theorem c16286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 626 → ¬ v t A B 96 → False := by
  intro p deny
  have mem := (aux626.mp p).1
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 28 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 626 → ¬ v t A B 74 → False := by
  intro p deny
  have mem := ((aux626.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 626 → ¬ v t A B 70 → False := by
  intro p deny
  have mem := ((aux626.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 68 → ¬ v t A B 626 → ¬ v t A B 106 → False := by
  intro p na626 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 38 (by decide) [0, 1, 1, 2, 3, 2, 2] rfl {3,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na626 (aux626.mpr hand)

private theorem c16295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 68 → ¬ v t A B 626 → ¬ v t A B 96 → False := by
  intro p na626 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 28 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na626 (aux626.mpr hand)

private theorem c16296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 68 → ¬ v t A B 626 → ¬ v t A B 79 → False := by
  intro p na626 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 11 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 4 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na626 (aux626.mpr hand)

private theorem c16391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 5 → ¬ v t A B 43 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth false 42 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true) j hj)

private theorem c16392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 5 → ¬ v t A B 33 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth false 32 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true) j hj)

private theorem c16393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 5 → ¬ v t A B 17 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true) j hj)

private theorem c16394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 72 → ¬ v t A B 110 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
    exact deny ((litBoth true 42 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true) j hj)

private theorem c16395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 72 → ¬ v t A B 100 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
    exact deny ((litBoth true 32 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true) j hj)

private theorem c16396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106360) : v t A B 72 → ¬ v t A B 84 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 16 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true → ∃ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 106360 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 106360 3 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106360 i j = true) : False := by
  have agree : Realizes G t 106360 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106360 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R106360.unsat (v t A B) (show R106360.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 16 (by decide)⟩⟩, ⟨⟨no 20 (by decide), no 28 (by decide)⟩, ⟨no 29 (by decide), no 31 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 32 (by decide), no 33 (by decide)⟩, ⟨no 35 (by decide), no 38 (by decide)⟩⟩, ⟨⟨no 39 (by decide), no 40 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩⟩, ⟨⟨⟨no 43 (by decide), no 45 (by decide)⟩, ⟨row322 h.agree (rest t A B), row324 h.agree (rest t A B)⟩⟩, ⟨⟨row325 h.agree (rest t A B), row331 h.agree (rest t A B)⟩, ⟨row385 h.agree (rest t A B), row386 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row403 h.agree (rest t A B), row404 h.agree (rest t A B)⟩, ⟨row449 h.agree (rest t A B), row450 h.agree (rest t A B)⟩⟩, ⟨⟨row465 h.agree (rest t A B), row466 h.agree (rest t A B)⟩, ⟨row513 h.agree (rest t A B), row514 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row543 h.agree (rest t A B), row544 h.agree (rest t A B)⟩, ⟨row585 h.agree (rest t A B), row586 h.agree (rest t A B)⟩⟩, ⟨⟨row595 h.agree (rest t A B), row703 h.agree (rest t A B)⟩, ⟨row704 h.agree (rest t A B), row709 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row721 h.agree (rest t A B), row722 h.agree (rest t A B)⟩, ⟨row784 h.agree (rest t A B), row785 h.agree (rest t A B)⟩⟩, ⟨⟨row786 h.agree (rest t A B), row813 h.agree (rest t A B)⟩, ⟨row814 h.agree (rest t A B), row859 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row860 h.agree (rest t A B), row867 h.agree (rest t A B)⟩, ⟨row868 h.agree (rest t A B), row909 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row910 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row911 h.agree (rest t A B)⟩, ⟨row912 h.agree (rest t A B), row913 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row985 h.agree (rest t A B), row986 h.agree (rest t A B)⟩, ⟨row1031 h.agree (rest t A B), row1032 h.agree (rest t A B)⟩⟩, ⟨⟨row1099 h.agree (rest t A B), row1100 h.agree (rest t A B)⟩, ⟨row1161 h.agree (rest t A B), row1163 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1164 h.agree (rest t A B), row1273 h.agree (rest t A B)⟩, ⟨row1274 h.agree (rest t A B), row1349 h.agree (rest t A B)⟩⟩, ⟨⟨row1350 h.agree (rest t A B), row1415 h.agree (rest t A B)⟩, ⟨row1416 h.agree (rest t A B), row1471 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row1472 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2066 h.agree (rest t A B)⟩, ⟨row2116 h.agree (rest t A B), row2150 h.agree (rest t A B)⟩⟩, ⟨⟨row2206 h.agree (rest t A B), row2274 h.agree (rest t A B)⟩, ⟨row2330 h.agree (rest t A B), row2404 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2466 h.agree (rest t A B), row2604 h.agree (rest t A B)⟩, ⟨row2664 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2673 h.agree (rest t A B)⟩⟩, ⟨⟨row2723 h.agree (rest t A B), row2811 h.agree (rest t A B)⟩, ⟨row2877 h.agree (rest t A B), row2945 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3015 h.agree (rest t A B), row3087 h.agree (rest t A B)⟩, ⟨row3213 h.agree (rest t A B), row3287 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3873 h.agree (rest t A B), row3874 h.agree (rest t A B)⟩, ⟨row3929 h.agree (rest t A B), row3930 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3997 h.agree (rest t A B), row3998 h.agree (rest t A B)⟩, ⟨row4047 h.agree (rest t A B), row4048 h.agree (rest t A B)⟩⟩, ⟨⟨row4133 h.agree (rest t A B), row4134 h.agree (rest t A B)⟩, ⟨row4211 h.agree (rest t A B), row4212 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4267 h.agree (rest t A B), row4268 h.agree (rest t A B)⟩, ⟨row4369 h.agree (rest t A B), row4370 h.agree (rest t A B)⟩⟩, ⟨⟨row4449 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4450 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4451 h.agree (rest t A B), row4452 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4503 h.agree (rest t A B), row4504 h.agree (rest t A B)⟩, ⟨row4591 h.agree (rest t A B), row4592 h.agree (rest t A B)⟩⟩, ⟨⟨row4647 h.agree (rest t A B), row4648 h.agree (rest t A B)⟩, ⟨row4717 h.agree (rest t A B), row4722 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row4781 h.agree (rest t A B), row4782 h.agree (rest t A B)⟩, ⟨row4851 h.agree (rest t A B), row4874 h.agree (rest t A B)⟩⟩, ⟨⟨row4957 h.agree (rest t A B), row4958 h.agree (rest t A B)⟩, ⟨row5027 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5028 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row5029 h.agree (rest t A B), row5030 h.agree (rest t A B)⟩, ⟨row5082 h.agree (rest t A B), row5089 h.agree (rest t A B)⟩⟩, ⟨⟨row5090 h.agree (rest t A B), row5169 h.agree (rest t A B)⟩, ⟨row5170 h.agree (rest t A B), row5219 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5220 h.agree (rest t A B), row5274 h.agree (rest t A B)⟩, ⟨row5275 h.agree (rest t A B), row5276 h.agree (rest t A B)⟩⟩, ⟨⟨row5341 h.agree (rest t A B), row5342 h.agree (rest t A B)⟩, ⟨row5420 h.agree (rest t A B), row5423 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5513 h.agree (rest t A B), row5514 h.agree (rest t A B)⟩, ⟨row5577 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5578 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row5579 h.agree (rest t A B), row5580 h.agree (rest t A B)⟩, ⟨row5587 h.agree (rest t A B), row5588 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5647 h.agree (rest t A B), row5648 h.agree (rest t A B)⟩, ⟨row5653 h.agree (rest t A B), row5654 h.agree (rest t A B)⟩⟩, ⟨⟨row5723 h.agree (rest t A B), row5729 h.agree (rest t A B)⟩, ⟨row5730 h.agree (rest t A B), row5777 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5778 h.agree (rest t A B), row5779 h.agree (rest t A B)⟩, ⟨row5833 h.agree (rest t A B), row5834 h.agree (rest t A B)⟩⟩, ⟨⟨row5902 h.agree (rest t A B), row5907 h.agree (rest t A B)⟩, ⟨row5909 h.agree (rest t A B), row5910 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5993 h.agree (rest t A B), row5994 h.agree (rest t A B)⟩, ⟨row6057 h.agree (rest t A B), row6058 h.agree (rest t A B)⟩⟩, ⟨⟨row6147 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6148 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6721 h.agree (rest t A B), row6722 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6793 h.agree (rest t A B), row6794 h.agree (rest t A B)⟩, ⟨row6849 h.agree (rest t A B), row6850 h.agree (rest t A B)⟩⟩, ⟨⟨row6921 h.agree (rest t A B), row6922 h.agree (rest t A B)⟩, ⟨row6981 h.agree (rest t A B), row6982 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7059 h.agree (rest t A B), row7060 h.agree (rest t A B)⟩, ⟨row7125 h.agree (rest t A B), row7126 h.agree (rest t A B)⟩⟩, ⟨⟨row7239 h.agree (rest t A B), row7245 h.agree (rest t A B)⟩, ⟨row7246 h.agree (rest t A B), row7305 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row7306 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7932 h.agree (rest t A B)⟩, ⟨row7978 h.agree (rest t A B), row8048 h.agree (rest t A B)⟩⟩, ⟨⟨row8108 h.agree (rest t A B), row8180 h.agree (rest t A B)⟩, ⟨row8226 h.agree (rest t A B), row8328 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8410 h.agree (rest t A B), row8490 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8491 h.agree (rest t A B), row8492 h.agree (rest t A B)⟩⟩, ⟨⟨row8545 h.agree (rest t A B), row8546 h.agree (rest t A B)⟩, ⟨row8611 h.agree (rest t A B), row8612 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8663 h.agree (rest t A B), row8664 h.agree (rest t A B)⟩, ⟨row8745 h.agree (rest t A B), row8746 h.agree (rest t A B)⟩⟩, ⟨⟨row8747 h.agree (rest t A B), row8823 h.agree (rest t A B)⟩, ⟨row8824 h.agree (rest t A B), row8841 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8879 h.agree (rest t A B), row8880 h.agree (rest t A B)⟩, ⟨row8897 h.agree (rest t A B), row8969 h.agree (rest t A B)⟩⟩, ⟨⟨row8970 h.agree (rest t A B), row8999 h.agree (rest t A B)⟩, ⟨row9049 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9050 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row9051 h.agree (rest t A B), row9052 h.agree (rest t A B)⟩, ⟨row9105 h.agree (rest t A B), row9106 h.agree (rest t A B)⟩⟩, ⟨⟨row9113 h.agree (rest t A B), row9181 h.agree (rest t A B)⟩, ⟨row9182 h.agree (rest t A B), row9247 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9248 h.agree (rest t A B), row9259 h.agree (rest t A B)⟩, ⟨row9303 h.agree (rest t A B), row9307 h.agree (rest t A B)⟩⟩, ⟨⟨row9310 h.agree (rest t A B), row9365 h.agree (rest t A B)⟩, ⟨row9366 h.agree (rest t A B), row9443 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9444 h.agree (rest t A B), row9533 h.agree (rest t A B)⟩, ⟨row9534 h.agree (rest t A B), row9535 h.agree (rest t A B)⟩⟩, ⟨⟨row9611 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9612 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9613 h.agree (rest t A B), row9614 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row9669 h.agree (rest t A B), row9670 h.agree (rest t A B)⟩, ⟨row9743 h.agree (rest t A B), row9744 h.agree (rest t A B)⟩⟩, ⟨⟨row9795 h.agree (rest t A B), row9796 h.agree (rest t A B)⟩, ⟨row9846 h.agree (rest t A B), row9851 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9907 h.agree (rest t A B), row9908 h.agree (rest t A B)⟩, ⟨row9994 h.agree (rest t A B), row10011 h.agree (rest t A B)⟩⟩, ⟨⟨row10075 h.agree (rest t A B), row10076 h.agree (rest t A B)⟩, ⟨row10143 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10144 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row10146 h.agree (rest t A B), row10147 h.agree (rest t A B)⟩, ⟨row10154 h.agree (rest t A B), row10204 h.agree (rest t A B)⟩⟩, ⟨⟨row10205 h.agree (rest t A B), row10216 h.agree (rest t A B)⟩, ⟨row10282 h.agree (rest t A B), row10283 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10337 h.agree (rest t A B), row10340 h.agree (rest t A B)⟩, ⟨row10401 h.agree (rest t A B), row10402 h.agree (rest t A B)⟩⟩, ⟨⟨row10473 h.agree (rest t A B), row10474 h.agree (rest t A B)⟩, ⟨row10559 h.agree (rest t A B), row10560 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10621 h.agree (rest t A B), row10622 h.agree (rest t A B)⟩, ⟨row10699 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10700 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12273 h.agree (rest t A B), row12337 h.agree (rest t A B)⟩, ⟨row12389 h.agree (rest t A B), row12455 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12537 h.agree (rest t A B), row12613 h.agree (rest t A B)⟩, ⟨row12679 h.agree (rest t A B), row12739 h.agree (rest t A B)⟩⟩, ⟨⟨row12843 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13941 h.agree (rest t A B)⟩, ⟨row13942 h.agree (rest t A B), row13997 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13998 h.agree (rest t A B), row14051 h.agree (rest t A B)⟩, ⟨row14052 h.agree (rest t A B), row14117 h.agree (rest t A B)⟩⟩, ⟨⟨row14118 h.agree (rest t A B), row14193 h.agree (rest t A B)⟩, ⟨row14194 h.agree (rest t A B), row14257 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14258 h.agree (rest t A B), row14334 h.agree (rest t A B)⟩, ⟨row14335 h.agree (rest t A B), row14399 h.agree (rest t A B)⟩⟩, ⟨⟨row14400 h.agree (rest t A B), row14483 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14484 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14487 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14488 h.agree (rest t A B), row14543 h.agree (rest t A B)⟩, ⟨row14544 h.agree (rest t A B), row14583 h.agree (rest t A B)⟩⟩, ⟨⟨row14584 h.agree (rest t A B), row14655 h.agree (rest t A B)⟩, ⟨row14656 h.agree (rest t A B), row14717 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14718 h.agree (rest t A B), row14789 h.agree (rest t A B)⟩, ⟨row14790 h.agree (rest t A B), row14845 h.agree (rest t A B)⟩⟩, ⟨⟨row14854 h.agree (rest t A B), row14861 h.agree (rest t A B)⟩, ⟨row14921 h.agree (rest t A B), row14922 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14999 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15000 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15001 h.agree (rest t A B), row15002 h.agree (rest t A B)⟩⟩, ⟨⟨row15057 h.agree (rest t A B), row15058 h.agree (rest t A B)⟩, ⟨row15113 h.agree (rest t A B), row15114 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15185 h.agree (rest t A B), row15186 h.agree (rest t A B)⟩, ⟨row15263 h.agree (rest t A B), row15264 h.agree (rest t A B)⟩⟩, ⟨⟨row15319 h.agree (rest t A B), row15320 h.agree (rest t A B)⟩, ⟨row15381 h.agree (rest t A B), row15382 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15439 h.agree (rest t A B), row15440 h.agree (rest t A B)⟩, ⟨row15519 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15520 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row15523 h.agree (rest t A B), row15613 h.agree (rest t A B)⟩, ⟨row15681 h.agree (rest t A B), row15735 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15807 h.agree (rest t A B), row15869 h.agree (rest t A B)⟩, ⟨row15945 h.agree (rest t A B), row15993 h.agree (rest t A B)⟩⟩, ⟨⟨row16047 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c16049 h⟩, ⟨c16050 h, c16051⟩⟩⟩⟩, ⟨⟨⟨⟨c16052, c16056⟩, ⟨c16065 h, c16067⟩⟩, ⟨⟨c16068, c16069⟩, ⟨c16071, c16072⟩⟩⟩, ⟨⟨⟨c16073, c16080 h⟩, ⟨c16081 h, c16082⟩⟩, ⟨⟨c16096 h, c16098⟩, ⟨c16099, c16100⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c16102, c16103⟩, ⟨c16104, c16111 h⟩⟩, ⟨⟨c16127 h, c16129⟩, ⟨c16130, c16133⟩⟩⟩, ⟨⟨⟨c16134, c16142 h⟩, ⟨c16143 h, c16153⟩⟩, ⟨⟨c16155, c16157⟩, ⟨c16158 h, c16160⟩⟩⟩⟩, ⟨⟨⟨⟨c16161, c16164⟩, ⟨c16165, c16173 h⟩⟩, ⟨⟨c16175 h, c16178 h⟩, ⟨c16228, c16257⟩⟩⟩, ⟨⟨⟨c16265, c16272 h⟩, ⟨c16275, c16276⟩⟩, ⟨⟨c16278, c16283 h⟩, ⟨c16284 h, c16285 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c16286, c16289⟩, ⟨c16291, c16294 h⟩⟩, ⟨⟨c16295 h, c16296 h⟩, ⟨c16391 h, c16392 h⟩⟩⟩, ⟨⟨c16393 h, c16394 h⟩, ⟨c16395 h, c16396 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106360
