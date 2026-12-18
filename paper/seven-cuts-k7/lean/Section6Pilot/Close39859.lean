import Section6Pilot.Attach39859
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch05
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39859
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39859 Attach39859 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 615 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩
  | 616 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 0
  | 617 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 3
  | 618 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩
  | 621 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩
  | 624 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩
  | 627 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩
  | 630 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩
  | 631 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 3
  | 632 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 5
  | 633 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩
  | 636 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩
  | 637 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 3
  | 638 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 5
  | 639 => ordFull t A {0,3,5} {1,2,6} 4 6
  | 640 => ordFull t B {0,3,5} {1,2,6} 4 6
  | 659 => ordFull t A {0,4,5} {1,2,6} 3 6
  | 660 => ordFull t B {0,4,5} {1,2,6} 3 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39859.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach39859.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach39859.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach39859.val Selector.valuation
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

private theorem aux615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 615 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩ := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 615 (by decide)]
  rfl

private theorem aux616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 616 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 0 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 616 (by decide)]
  rfl

private theorem aux617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 617 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 3 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 617 (by decide)]
  rfl

private theorem aux618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 618 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩ := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 618 (by decide)]
  rfl

private theorem aux621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 621 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩ := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 621 (by decide)]
  rfl

private theorem aux624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 624 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩ := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 624 (by decide)]
  rfl

private theorem aux627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 627 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩ := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 627 (by decide)]
  rfl

private theorem aux630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 630 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩ := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 630 (by decide)]
  rfl

private theorem aux631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 631 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 3 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 631 (by decide)]
  rfl

private theorem aux632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 632 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 5 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 632 (by decide)]
  rfl

private theorem aux633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 633 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩ := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 633 (by decide)]
  rfl

private theorem aux636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 636 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩ := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 636 (by decide)]
  rfl

private theorem aux637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 637 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 3 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 637 (by decide)]
  rfl

private theorem aux638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 638 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 5 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 638 (by decide)]
  rfl

private theorem aux639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 639 ↔ ordFull t A {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 639 (by decide)]
  rfl

private theorem aux640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 640 ↔ ordFull t B {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 640 (by decide)]
  rfl

private theorem aux659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 659 ↔ ordFull t A {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 659 (by decide)]
  rfl

private theorem aux660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 660 ↔ ordFull t B {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39859.val Selector.valuation
  rw [Membership.selector 660 (by decide)]
  rfl

private theorem c18901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 2 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,6,1,2⟩) h (by decide) (by decide) ((litPat false 1 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 85 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨4,6,1,2⟩) h.flip (by decide) (by decide) ((litPat true 1 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 4 → ¬ v t A B 29 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 4 → ¬ v t A B 29 → ¬ v t A B 1 → ¬ v t A B 615 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux615.mpr h3)

private theorem c18908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux615.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat false 45 [0, 1, 2, 0, 3, 4, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux615.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux615.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux615.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 616 → ¬ v t A B 84 → ¬ v t A B 94 → ¬ v t A B 104 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 70 33) (fun q => TradeIndex.armTest ⟨3,0,4,5⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [84, 94, 104] (by decide +kernel) (aux616.mp p).2

private theorem c18919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 617 → ¬ v t A B 84 → ¬ v t A B 97 → ¬ v t A B 108 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 70 40) (fun q => TradeIndex.armTest ⟨3,0,4,5⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [84, 97, 108] (by decide +kernel) (aux617.mp p).2

private theorem c18920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 616 → ¬ v t A B 617 → ¬ v t A B 84 → False := by
  intro p n0 n1 nb
  rcases (aux615.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux617.mpr hp)
  · exact n0 (aux616.mpr hq)

private theorem c18921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 11 → ¬ v t A B 618 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux618.mpr h3)

private theorem c18922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 75 → False := by
  intro p deny
  exact deny ((litPat false 74 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 74 → False := by
  intro p deny
  exact deny ((litPat false 73 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat false 42 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 42 → False := by
  intro p deny
  exact deny ((litPat false 41 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux618.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 87 → ¬ v t A B 112 → ¬ v t A B 90 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 87 → ¬ v t A B 112 → ¬ v t A B 84 → ¬ v t A B 621 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux621.mpr h3)

private theorem c18939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 45 [0, 1, 2, 0, 3, 4, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 621 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux621.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 87 → ¬ v t A B 90 → ¬ v t A B 94 → ¬ v t A B 624 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux624.mpr h3)

private theorem c18953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 158 → False := by
  intro p deny
  exact deny ((litPat true 74 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 73 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 126 → False := by
  intro p deny
  exact deny ((litPat true 42 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 624 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat true 41 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux624.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 12 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat false 12 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,6,1,2⟩) h (by decide) (by decide) ((litPat false 11 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 12 → ¬ v t A B 53 → ¬ v t A B 13 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide)
    ((litPat false 11 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 52 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 95 → ¬ v t A B 96 → False := by
  intro p deny
  exact deny ((litPat true 12 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,6,1,2⟩) h.flip (by decide) (by decide) ((litPat true 11 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c18979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 14 → ¬ v t A B 25 → ¬ v t A B 17 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide)
    ((litPat false 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 16 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c18980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 14 → ¬ v t A B 25 → ¬ v t A B 11 → ¬ v t A B 627 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux627.mpr h3)

private theorem c18981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 627 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat false 16 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux627.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 627 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat false 59 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux627.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 627 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux627.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c18986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 627 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux627.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c18987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 627 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat false 54 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux627.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c18995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 14 → ¬ v t A B 17 → ¬ v t A B 1 → ¬ v t A B 630 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 16 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux630.mpr h3)

private theorem c18996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 25 → False := by
  intro p deny
  exact deny ((litPat false 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux630.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c18997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 70 → False := by
  intro p deny
  exact deny ((litPat false 69 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux630.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c18998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat false 68 [0, 1, 2, 3, 4, 3, 1] (TradeIndex.paint ⟨3,5,4,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux630.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c19001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat false 55 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux630.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c19002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat false 54 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨3,5,4,0⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux630.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c19006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 631 → ¬ v t A B 84 → ¬ v t A B 87 → ¬ v t A B 90 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 70 9) (fun q => TradeIndex.armTest ⟨3,5,4,0⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [84, 87, 90] (by decide +kernel) (aux631.mp p).2

private theorem c19008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 632 → ¬ v t A B 84 → ¬ v t A B 94 → ¬ v t A B 104 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 70 33) (fun q => TradeIndex.armTest ⟨3,5,4,0⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [84, 94, 104] (by decide +kernel) (aux632.mp p).2

private theorem c19009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 630 → ¬ v t A B 631 → ¬ v t A B 632 → ¬ v t A B 84 → False := by
  intro p n0 n1 nb
  rcases (aux630.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux631.mpr hp)
  · exact n1 (aux632.mpr hq)

private theorem c19010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 97 → ¬ v t A B 108 → ¬ v t A B 100 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 16 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c19011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 97 → ¬ v t A B 108 → ¬ v t A B 94 → ¬ v t A B 633 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 10 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux633.mpr h3)

private theorem c19013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 633 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 59 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux633.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c19017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 633 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux633.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c19026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 97 → ¬ v t A B 100 → ¬ v t A B 84 → ¬ v t A B 636 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 13 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 16 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux636.mpr h3)

private theorem c19027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 636 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat true 24 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux636.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c19028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 636 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 69 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux636.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c19029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 636 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 2, 3, 4, 3, 1] (TradeIndex.paint ⟨3,5,4,0⟩ {2} 3) (by decide) rfl (by decide +kernel)).mpr ((aux636.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c19032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 636 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat true 55 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux636.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c19033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 636 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat true 54 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨3,5,4,0⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux636.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c19036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 637 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat true 20 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux637.mp p).1)

private theorem c19038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 638 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux638.mp p).1)

private theorem c19040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 636 → ¬ v t A B 637 → ¬ v t A B 638 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux636.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux637.mpr hp)
  · exact n1 (aux638.mpr hq)

private theorem c19049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 1 → ¬ v t A B 25 → ¬ v t A B 7 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 24 6 {1,2,6} {0,3,5} 4 3 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 3, 1] rfl (by decide +kernel))

private theorem c19050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 84 → ¬ v t A B 108 → ¬ v t A B 90 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 24 6 {1,2,6} {0,3,5} 4 3 0 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 3, 1] rfl (by decide +kernel))

private theorem c19053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux639.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 25 → False := by
  intro p deny
  have mem := ((aux639.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 24 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux639.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 639 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux639.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 1 → ¬ v t A B 639 → ¬ v t A B 39 → False := by
  intro p na639 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth false 38 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na639 (aux639.mpr hand)

private theorem c19062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 1 → ¬ v t A B 639 → ¬ v t A B 38 → False := by
  intro p na639 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth false 37 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na639 (aux639.mpr hand)

private theorem c19063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 1 → ¬ v t A B 639 → ¬ v t A B 3 → False := by
  intro p na639 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth false 2 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na639 (aux639.mpr hand)

private theorem c19064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 640 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := (aux640.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 640 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux640.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 640 → ¬ v t A B 90 → False := by
  intro p deny
  have mem := ((aux640.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 84 → ¬ v t A B 640 → ¬ v t A B 122 → False := by
  intro p na640 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth true 38 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na640 (aux640.mpr hand)

private theorem c19073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 84 → ¬ v t A B 640 → ¬ v t A B 121 → False := by
  intro p na640 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth true 37 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na640 (aux640.mpr hand)

private theorem c19074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 84 → ¬ v t A B 640 → ¬ v t A B 86 → False := by
  intro p na640 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth true 2 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 4 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 4 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na640 (aux640.mpr hand)

private theorem c19169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux659.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth false 12 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux659.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 659 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux659.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 16 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 11 → ¬ v t A B 659 → ¬ v t A B 52 → False := by
  intro p na659 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth false 51 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na659 (aux659.mpr hand)

private theorem c19178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 11 → ¬ v t A B 659 → ¬ v t A B 51 → False := by
  intro p na659 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth false 50 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na659 (aux659.mpr hand)

private theorem c19179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 11 → ¬ v t A B 659 → ¬ v t A B 13 → False := by
  intro p na659 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth false 12 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na659 (aux659.mpr hand)

private theorem c19180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 96 → False := by
  intro p deny
  have mem := (aux660.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := ((aux660.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 28 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux660.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 20 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 660 → ¬ v t A B 100 → False := by
  intro p deny
  have mem := ((aux660.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 16 (by decide) [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c19188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 94 → ¬ v t A B 660 → ¬ v t A B 135 → False := by
  intro p na660 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth true 51 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na660 (aux660.mpr hand)

private theorem c19189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 94 → ¬ v t A B 660 → ¬ v t A B 134 → False := by
  intro p na660 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth true 50 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na660 (aux660.mpr hand)

private theorem c19190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39859) : v t A B 94 → ¬ v t A B 660 → ¬ v t A B 96 → False := by
  intro p na660 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth true 12 (by decide) [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j = true → ∃ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39859 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39859 3 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na660 (aux660.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39859 i j = true) : False := by
  have agree : Realizes G t 39859 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39859 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39859.unsat (v t A B) (show R39859.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 2 (by decide)⟩, ⟨no 3 (by decide), no 6 (by decide)⟩⟩, ⟨⟨no 10 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 13 (by decide)⟩⟩⟩, ⟨⟨⟨no 16 (by decide), no 20 (by decide)⟩, ⟨no 24 (by decide), no 28 (by decide)⟩⟩, ⟨⟨no 37 (by decide), no 38 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 45 (by decide), no 46 (by decide)⟩, ⟨no 50 (by decide), no 51 (by decide)⟩⟩, ⟨⟨no 52 (by decide), no 54 (by decide)⟩, ⟨no 55 (by decide), no 58 (by decide)⟩⟩⟩, ⟨⟨⟨no 59 (by decide), no 68 (by decide)⟩, ⟨no 69 (by decide), no 73 (by decide)⟩⟩, ⟨⟨no 74 (by decide), row405 h.agree (rest t A B)⟩, ⟨row406 h.agree (rest t A B), row471 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row472 h.agree (rest t A B), row493 h.agree (rest t A B)⟩, ⟨row494 h.agree (rest t A B), row555 h.agree (rest t A B)⟩⟩, ⟨⟨row556 h.agree (rest t A B), row577 h.agree (rest t A B)⟩, ⟨row578 h.agree (rest t A B), row630 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row631 h.agree (rest t A B), row632 h.agree (rest t A B)⟩, ⟨row660 h.agree (rest t A B), row795 h.agree (rest t A B)⟩⟩, ⟨⟨row796 h.agree (rest t A B), row865 h.agree (rest t A B)⟩, ⟨row866 h.agree (rest t A B), row891 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row892 h.agree (rest t A B), row939 h.agree (rest t A B)⟩, ⟨row940 h.agree (rest t A B), row965 h.agree (rest t A B)⟩⟩, ⟨⟨row966 h.agree (rest t A B), row1013 h.agree (rest t A B)⟩, ⟨row1014 h.agree (rest t A B), row1026 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1107 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1108 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1111 h.agree (rest t A B), row1127 h.agree (rest t A B)⟩⟩, ⟨⟨row1128 h.agree (rest t A B), row1184 h.agree (rest t A B)⟩, ⟨row1185 h.agree (rest t A B), row1187 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1211 h.agree (rest t A B), row1212 h.agree (rest t A B)⟩, ⟨row1268 h.agree (rest t A B), row1269 h.agree (rest t A B)⟩⟩, ⟨⟨row1270 h.agree (rest t A B), row1271 h.agree (rest t A B)⟩, ⟨row1295 h.agree (rest t A B), row1296 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1352 h.agree (rest t A B), row1353 h.agree (rest t A B)⟩, ⟨row1354 h.agree (rest t A B), row1358 h.agree (rest t A B)⟩⟩, ⟨⟨row1378 h.agree (rest t A B), row1515 h.agree (rest t A B)⟩, ⟨row1516 h.agree (rest t A B), row1518 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1587 h.agree (rest t A B), row1588 h.agree (rest t A B)⟩, ⟨row1611 h.agree (rest t A B), row1612 h.agree (rest t A B)⟩⟩, ⟨⟨row1625 h.agree (rest t A B), row1661 h.agree (rest t A B)⟩, ⟨row1662 h.agree (rest t A B), row1685 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1686 h.agree (rest t A B), row1735 h.agree (rest t A B)⟩, ⟨row1736 h.agree (rest t A B), row1738 h.agree (rest t A B)⟩⟩, ⟨⟨row1748 h.agree (rest t A B), row1829 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1830 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2543 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2547 h.agree (rest t A B), row2548 h.agree (rest t A B)⟩, ⟨row2617 h.agree (rest t A B), row2618 h.agree (rest t A B)⟩⟩, ⟨⟨row2646 h.agree (rest t A B), row2739 h.agree (rest t A B)⟩, ⟨row2740 h.agree (rest t A B), row2801 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2802 h.agree (rest t A B), row2814 h.agree (rest t A B)⟩, ⟨row2893 h.agree (rest t A B), row2894 h.agree (rest t A B)⟩⟩, ⟨⟨row2971 h.agree (rest t A B), row2972 h.agree (rest t A B)⟩, ⟨row2973 h.agree (rest t A B), row2974 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3071 h.agree (rest t A B), row3072 h.agree (rest t A B)⟩, ⟨row3073 h.agree (rest t A B), row3074 h.agree (rest t A B)⟩⟩, ⟨⟨row3155 h.agree (rest t A B), row3156 h.agree (rest t A B)⟩, ⟨row3221 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3222 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row3227 h.agree (rest t A B), row3228 h.agree (rest t A B)⟩, ⟨row3297 h.agree (rest t A B), row3326 h.agree (rest t A B)⟩⟩, ⟨⟨row3419 h.agree (rest t A B), row3420 h.agree (rest t A B)⟩, ⟨row3483 h.agree (rest t A B), row3494 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3573 h.agree (rest t A B), row3574 h.agree (rest t A B)⟩, ⟨row3653 h.agree (rest t A B), row3654 h.agree (rest t A B)⟩⟩, ⟨⟨row3753 h.agree (rest t A B), row3754 h.agree (rest t A B)⟩, ⟨row3835 h.agree (rest t A B), row3836 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3901 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3902 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3915 h.agree (rest t A B), row3916 h.agree (rest t A B)⟩⟩, ⟨⟨row3971 h.agree (rest t A B), row3975 h.agree (rest t A B)⟩, ⟨row3976 h.agree (rest t A B), row3995 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3996 h.agree (rest t A B), row4055 h.agree (rest t A B)⟩, ⟨row4063 h.agree (rest t A B), row4065 h.agree (rest t A B)⟩⟩, ⟨⟨row4066 h.agree (rest t A B), row4153 h.agree (rest t A B)⟩, ⟨row4154 h.agree (rest t A B), row4155 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4167 h.agree (rest t A B), row4168 h.agree (rest t A B)⟩, ⟨row4229 h.agree (rest t A B), row4230 h.agree (rest t A B)⟩⟩, ⟨⟨row4234 h.agree (rest t A B), row4337 h.agree (rest t A B)⟩, ⟨row4338 h.agree (rest t A B), row4339 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4351 h.agree (rest t A B), row4415 h.agree (rest t A B)⟩, ⟨row4416 h.agree (rest t A B), row4426 h.agree (rest t A B)⟩⟩, ⟨⟨row4555 h.agree (rest t A B), row4556 h.agree (rest t A B)⟩, ⟨row4575 h.agree (rest t A B), row4631 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row4632 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4633 h.agree (rest t A B)⟩, ⟨row4634 h.agree (rest t A B), row4707 h.agree (rest t A B)⟩⟩, ⟨⟨row4708 h.agree (rest t A B), row4714 h.agree (rest t A B)⟩, ⟨row4732 h.agree (rest t A B), row4829 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4830 h.agree (rest t A B), row4891 h.agree (rest t A B)⟩, ⟨row4896 h.agree (rest t A B), row4983 h.agree (rest t A B)⟩⟩, ⟨⟨row4984 h.agree (rest t A B), row5062 h.agree (rest t A B)⟩, ⟨row5063 h.agree (rest t A B), row5161 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5162 h.agree (rest t A B), row5164 h.agree (rest t A B)⟩, ⟨row5245 h.agree (rest t A B), row5246 h.agree (rest t A B)⟩⟩, ⟨⟨row5311 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5312 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5313 h.agree (rest t A B), row5314 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5315 h.agree (rest t A B), row5387 h.agree (rest t A B)⟩, ⟨row5388 h.agree (rest t A B), row5406 h.agree (rest t A B)⟩⟩, ⟨⟨row5412 h.agree (rest t A B), row5416 h.agree (rest t A B)⟩, ⟨row5509 h.agree (rest t A B), row5510 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5519 h.agree (rest t A B), row5571 h.agree (rest t A B)⟩, ⟨row5580 h.agree (rest t A B), row5584 h.agree (rest t A B)⟩⟩, ⟨⟨row5663 h.agree (rest t A B), row5664 h.agree (rest t A B)⟩, ⟨row5741 h.agree (rest t A B), row5742 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5841 h.agree (rest t A B), row5842 h.agree (rest t A B)⟩, ⟨row5844 h.agree (rest t A B), row5925 h.agree (rest t A B)⟩⟩, ⟨⟨row5926 h.agree (rest t A B), row5991 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5992 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6005 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6006 h.agree (rest t A B), row6062 h.agree (rest t A B)⟩, ⟨row6067 h.agree (rest t A B), row6068 h.agree (rest t A B)⟩⟩, ⟨⟨row6081 h.agree (rest t A B), row6082 h.agree (rest t A B)⟩, ⟨row6153 h.agree (rest t A B), row6154 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6155 h.agree (rest t A B), row6156 h.agree (rest t A B)⟩, ⟨row6240 h.agree (rest t A B), row6255 h.agree (rest t A B)⟩⟩, ⟨⟨row6256 h.agree (rest t A B), row6319 h.agree (rest t A B)⟩, ⟨row6328 h.agree (rest t A B), row6424 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6439 h.agree (rest t A B), row6440 h.agree (rest t A B)⟩, ⟨row6503 h.agree (rest t A B), row6504 h.agree (rest t A B)⟩⟩, ⟨⟨row6505 h.agree (rest t A B), row6506 h.agree (rest t A B)⟩, ⟨row6524 h.agree (rest t A B), row6528 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6647 h.agree (rest t A B), row6648 h.agree (rest t A B)⟩, ⟨row6661 h.agree (rest t A B), row6662 h.agree (rest t A B)⟩⟩, ⟨⟨row6721 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6722 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6725 h.agree (rest t A B), row6726 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6823 h.agree (rest t A B), row6824 h.agree (rest t A B)⟩, ⟨row6907 h.agree (rest t A B), row6918 h.agree (rest t A B)⟩⟩, ⟨⟨row6991 h.agree (rest t A B), row6992 h.agree (rest t A B)⟩, ⟨row7053 h.agree (rest t A B), row7055 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row7056 h.agree (rest t A B), row7147 h.agree (rest t A B)⟩, ⟨row7148 h.agree (rest t A B), row7149 h.agree (rest t A B)⟩⟩, ⟨⟨row7231 h.agree (rest t A B), row7233 h.agree (rest t A B)⟩, ⟨row7234 h.agree (rest t A B), row7313 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7316 h.agree (rest t A B), row7363 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7364 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8049 h.agree (rest t A B)⟩⟩, ⟨⟨row8050 h.agree (rest t A B), row8119 h.agree (rest t A B)⟩, ⟨row8120 h.agree (rest t A B), row8148 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8205 h.agree (rest t A B), row8206 h.agree (rest t A B)⟩, ⟨row8269 h.agree (rest t A B), row8270 h.agree (rest t A B)⟩⟩, ⟨⟨row8288 h.agree (rest t A B), row8348 h.agree (rest t A B)⟩, ⟨row8357 h.agree (rest t A B), row8358 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8380 h.agree (rest t A B), row8431 h.agree (rest t A B)⟩, ⟨row8432 h.agree (rest t A B), row8438 h.agree (rest t A B)⟩⟩, ⟨⟨row8488 h.agree (rest t A B), row8547 h.agree (rest t A B)⟩, ⟨row8548 h.agree (rest t A B), row8550 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8580 h.agree (rest t A B), row8627 h.agree (rest t A B)⟩, ⟨row8628 h.agree (rest t A B), row8666 h.agree (rest t A B)⟩⟩, ⟨⟨row8699 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8700 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8701 h.agree (rest t A B), row8702 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8771 h.agree (rest t A B), row8772 h.agree (rest t A B)⟩, ⟨row8855 h.agree (rest t A B), row8857 h.agree (rest t A B)⟩⟩, ⟨⟨row8858 h.agree (rest t A B), row8921 h.agree (rest t A B)⟩, ⟨row8922 h.agree (rest t A B), row9000 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9009 h.agree (rest t A B), row9010 h.agree (rest t A B)⟩, ⟨row9082 h.agree (rest t A B), row9083 h.agree (rest t A B)⟩⟩, ⟨⟨row9084 h.agree (rest t A B), row9102 h.agree (rest t A B)⟩, ⟨row9110 h.agree (rest t A B), row9199 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9200 h.agree (rest t A B), row9202 h.agree (rest t A B)⟩, ⟨row9279 h.agree (rest t A B), row9280 h.agree (rest t A B)⟩⟩, ⟨⟨row9286 h.agree (rest t A B), row9292 h.agree (rest t A B)⟩, ⟨row9351 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9352 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9353 h.agree (rest t A B), row9354 h.agree (rest t A B)⟩, ⟨row9358 h.agree (rest t A B), row9431 h.agree (rest t A B)⟩⟩, ⟨⟨row9432 h.agree (rest t A B), row9493 h.agree (rest t A B)⟩, ⟨row9494 h.agree (rest t A B), row9504 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9623 h.agree (rest t A B), row9624 h.agree (rest t A B)⟩, ⟨row9707 h.agree (rest t A B), row9708 h.agree (rest t A B)⟩⟩, ⟨⟨row9785 h.agree (rest t A B), row9786 h.agree (rest t A B)⟩, ⟨row9875 h.agree (rest t A B), row9876 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9961 h.agree (rest t A B), row9962 h.agree (rest t A B)⟩, ⟨row10021 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10022 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row10023 h.agree (rest t A B), row10091 h.agree (rest t A B)⟩, ⟨row10177 h.agree (rest t A B), row10243 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10321 h.agree (rest t A B), row10411 h.agree (rest t A B)⟩, ⟨row10521 h.agree (rest t A B), row10605 h.agree (rest t A B)⟩⟩, ⟨⟨row10673 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10675 h.agree (rest t A B)⟩, ⟨row10743 h.agree (rest t A B), row10829 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10895 h.agree (rest t A B), row10973 h.agree (rest t A B)⟩, ⟨row11061 h.agree (rest t A B), row11173 h.agree (rest t A B)⟩⟩, ⟨⟨row11255 h.agree (rest t A B), row11325 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11327 h.agree (rest t A B), row11328 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11329 h.agree (rest t A B), row11332 h.agree (rest t A B)⟩, ⟨row11405 h.agree (rest t A B), row11406 h.agree (rest t A B)⟩⟩, ⟨⟨row11465 h.agree (rest t A B), row11466 h.agree (rest t A B)⟩, ⟨row11467 h.agree (rest t A B), row11471 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11474 h.agree (rest t A B), row11587 h.agree (rest t A B)⟩, ⟨row11588 h.agree (rest t A B), row11590 h.agree (rest t A B)⟩⟩, ⟨⟨row11681 h.agree (rest t A B), row11682 h.agree (rest t A B)⟩, ⟨row11749 h.agree (rest t A B), row11750 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11847 h.agree (rest t A B), row11848 h.agree (rest t A B)⟩, ⟨row11935 h.agree (rest t A B), row11936 h.agree (rest t A B)⟩⟩, ⟨⟨row11995 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11996 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12005 h.agree (rest t A B), row12006 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row12008 h.agree (rest t A B), row12076 h.agree (rest t A B)⟩, ⟨row12077 h.agree (rest t A B), row12155 h.agree (rest t A B)⟩⟩, ⟨⟨row12156 h.agree (rest t A B), row12158 h.agree (rest t A B)⟩, ⟨row12231 h.agree (rest t A B), row12234 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12304 h.agree (rest t A B), row12305 h.agree (rest t A B)⟩, ⟨row12306 h.agree (rest t A B), row12324 h.agree (rest t A B)⟩⟩, ⟨⟨row12329 h.agree (rest t A B), row12332 h.agree (rest t A B)⟩, ⟨row12407 h.agree (rest t A B), row12408 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12422 h.agree (rest t A B), row12493 h.agree (rest t A B)⟩, ⟨row12494 h.agree (rest t A B), row12502 h.agree (rest t A B)⟩⟩, ⟨⟨row12504 h.agree (rest t A B), row12505 h.agree (rest t A B)⟩, ⟨row12587 h.agree (rest t A B), row12588 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12655 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12656 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14510 h.agree (rest t A B), row14511 h.agree (rest t A B)⟩⟩, ⟨⟨row14512 h.agree (rest t A B), row14579 h.agree (rest t A B)⟩, ⟨row14580 h.agree (rest t A B), row14631 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14632 h.agree (rest t A B), row14705 h.agree (rest t A B)⟩, ⟨row14707 h.agree (rest t A B), row14708 h.agree (rest t A B)⟩⟩, ⟨⟨row14775 h.agree (rest t A B), row14776 h.agree (rest t A B)⟩, ⟨row14794 h.agree (rest t A B), row14802 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14877 h.agree (rest t A B), row14878 h.agree (rest t A B)⟩, ⟨row14890 h.agree (rest t A B), row14961 h.agree (rest t A B)⟩⟩, ⟨⟨row14962 h.agree (rest t A B), row14963 h.agree (rest t A B)⟩, ⟨row14964 h.agree (rest t A B), row15045 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15046 h.agree (rest t A B), row15109 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15110 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15117 h.agree (rest t A B)⟩⟩, ⟨⟨row15118 h.agree (rest t A B), row15174 h.agree (rest t A B)⟩, ⟨row15175 h.agree (rest t A B), row15176 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15231 h.agree (rest t A B), row15238 h.agree (rest t A B)⟩, ⟨row15303 h.agree (rest t A B), row15324 h.agree (rest t A B)⟩⟩, ⟨⟨row15411 h.agree (rest t A B), row15412 h.agree (rest t A B)⟩, ⟨row15481 h.agree (rest t A B), row15482 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15571 h.agree (rest t A B), row15572 h.agree (rest t A B)⟩, ⟨row15663 h.agree (rest t A B), row15664 h.agree (rest t A B)⟩⟩, ⟨⟨row15747 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15748 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15755 h.agree (rest t A B), row15756 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15813 h.agree (rest t A B), row15814 h.agree (rest t A B)⟩, ⟨row15869 h.agree (rest t A B), row15870 h.agree (rest t A B)⟩⟩, ⟨⟨row15940 h.agree (rest t A B), row15941 h.agree (rest t A B)⟩, ⟨row15942 h.agree (rest t A B), row16049 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16050 h.agree (rest t A B), row16119 h.agree (rest t A B)⟩, ⟨row16120 h.agree (rest t A B), row16209 h.agree (rest t A B)⟩⟩, ⟨⟨row16210 h.agree (rest t A B), row16301 h.agree (rest t A B)⟩, ⟨row16302 h.agree (rest t A B), row16385 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row16386 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16395 h.agree (rest t A B)⟩, ⟨row16396 h.agree (rest t A B), row16465 h.agree (rest t A B)⟩⟩, ⟨⟨row16466 h.agree (rest t A B), row16517 h.agree (rest t A B)⟩, ⟨row16518 h.agree (rest t A B), row16591 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16592 h.agree (rest t A B), row16594 h.agree (rest t A B)⟩, ⟨row16660 h.agree (rest t A B), row16661 h.agree (rest t A B)⟩⟩, ⟨⟨row16662 h.agree (rest t A B), row16686 h.agree (rest t A B)⟩, ⟨row16763 h.agree (rest t A B), row16770 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16772 h.agree (rest t A B), row16776 h.agree (rest t A B)⟩, ⟨row16848 h.agree (rest t A B), row16849 h.agree (rest t A B)⟩⟩, ⟨⟨row16931 h.agree (rest t A B), row16932 h.agree (rest t A B)⟩, ⟨row16995 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16996 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row17004 h.agree (rest t A B), row17060 h.agree (rest t A B)⟩, ⟨row17124 h.agree (rest t A B), row17126 h.agree (rest t A B)⟩⟩, ⟨⟨row17188 h.agree (rest t A B), row17190 h.agree (rest t A B)⟩, ⟨row17294 h.agree (rest t A B), row17368 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17458 h.agree (rest t A B), row17548 h.agree (rest t A B)⟩, ⟨row17634 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17642 h.agree (rest t A B)⟩⟩, ⟨⟨row17698 h.agree (rest t A B), row17762 h.agree (rest t A B)⟩, ⟨row17828 h.agree (rest t A B), row17932 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row18006 h.agree (rest t A B), row18096 h.agree (rest t A B)⟩, ⟨row18186 h.agree (rest t A B), row18272 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row18281 h.agree (rest t A B), row18282 h.agree (rest t A B)⟩, ⟨row18283 h.agree (rest t A B), row18284 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18357 h.agree (rest t A B), row18358 h.agree (rest t A B)⟩, ⟨row18359 h.agree (rest t A B), row18360 h.agree (rest t A B)⟩⟩, ⟨⟨row18431 h.agree (rest t A B), row18432 h.agree (rest t A B)⟩, ⟨row18505 h.agree (rest t A B), row18506 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18516 h.agree (rest t A B), row18582 h.agree (rest t A B)⟩, ⟨row18583 h.agree (rest t A B), row18584 h.agree (rest t A B)⟩⟩, ⟨⟨row18665 h.agree (rest t A B), row18666 h.agree (rest t A B)⟩, ⟨row18741 h.agree (rest t A B), row18742 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18743 h.agree (rest t A B), row18744 h.agree (rest t A B)⟩, ⟨row18825 h.agree (rest t A B), row18826 h.agree (rest t A B)⟩⟩, ⟨⟨row18827 h.agree (rest t A B), row18828 h.agree (rest t A B)⟩, ⟨row18899 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18900 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c18901 h, c18903 h⟩, ⟨c18905 h, c18906 h⟩⟩, ⟨⟨c18908, c18909⟩, ⟨c18912, c18913⟩⟩⟩, ⟨⟨⟨c18917 h, c18919 h⟩, ⟨c18920, c18921 h⟩⟩, ⟨⟨c18922, c18923⟩, ⟨c18924, c18927⟩⟩⟩⟩, ⟨⟨⟨⟨c18928, c18936 h⟩, ⟨c18937 h, c18939⟩⟩, ⟨⟨c18940, c18943⟩, ⟨c18944, c18952 h⟩⟩⟩, ⟨⟨⟨c18953, c18954⟩, ⟨c18955, c18958⟩⟩, ⟨⟨c18959, c18975 h⟩, ⟨c18976 h, c18977 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c18979 h, c18980 h⟩, ⟨c18981, c18982⟩⟩, ⟨⟨c18983, c18986⟩, ⟨c18987, c18995 h⟩⟩⟩, ⟨⟨⟨c18996, c18997⟩, ⟨c18998, c19001⟩⟩, ⟨⟨c19002, c19006 h⟩, ⟨c19008 h, c19009⟩⟩⟩⟩, ⟨⟨⟨⟨c19010 h, c19011 h⟩, ⟨c19013, c19017⟩⟩, ⟨⟨c19026 h, c19027⟩, ⟨c19028, c19029⟩⟩⟩, ⟨⟨⟨c19032, c19033⟩, ⟨c19036, c19038⟩⟩, ⟨⟨c19040, c19049 h⟩, ⟨c19050 h, c19053⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c19054, c19056⟩, ⟨c19058, c19061 h⟩⟩, ⟨⟨c19062 h, c19063 h⟩, ⟨c19064, c19067⟩⟩⟩, ⟨⟨⟨c19069, c19072 h⟩, ⟨c19073 h, c19074 h⟩⟩, ⟨⟨c19169, c19172⟩, ⟨c19174, c19177 h⟩⟩⟩⟩, ⟨⟨⟨⟨c19178 h, c19179 h⟩, ⟨c19180, c19181⟩⟩, ⟨⟨c19183, c19185⟩, ⟨c19188 h, c19189 h⟩⟩⟩, c19190 h⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39859
