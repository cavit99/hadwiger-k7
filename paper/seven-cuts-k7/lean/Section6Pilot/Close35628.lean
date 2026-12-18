import Section6Pilot.Attach35628
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble35628
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask35628 Attach35628 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 803 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩
  | 804 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 2
  | 805 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 5
  | 812 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩
  | 815 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩
  | 816 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2
  | 817 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6
  | 818 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩
  | 887 => ordFull t A {2,5,6} {0,1,4} 3 1
  | 888 => ordFull t B {2,5,6} {0,1,4} 3 1
  | 907 => ordFull t A {3,5,6} {0,1,4} 2 0
  | 908 => ordFull t B {3,5,6} {0,1,4} 2 0
  | 909 => ordFull t A {0,2,5} {1,3,6} 4 1
  | 910 => endFull t A B {0,2,5} {1,3,6} 4 3
  | 917 => ordFull t A {0,2,5} {1,3,6} 4 6
  | 918 => ordFull t B {0,2,5} {1,3,6} 4 1
  | 919 => endFull t B A {0,2,5} {1,3,6} 4 3
  | 926 => ordFull t B {0,2,5} {1,3,6} 4 6
  | 936 => ordFull t B {1,3,6} {0,2,5} 4 0
  | 937 => endFull t B A {1,3,6} {0,2,5} 4 2
  | 944 => ordFull t B {1,3,6} {0,2,5} 4 5
  | 945 => ordFull t A {0,2,5} {1,4,6} 3 1
  | 946 => endFull t A B {0,2,5} {1,4,6} 3 4
  | 953 => ordFull t A {0,2,5} {1,4,6} 3 6
  | 963 => ordFull t A {1,4,6} {0,2,5} 3 5
  | 964 => ordFull t B {1,4,6} {0,2,5} 3 5
  | 965 => ordFull t A {0,4,5} {1,3,6} 2 6
  | 966 => ordFull t B {0,4,5} {1,3,6} 2 6
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach35628.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach35628.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach35628.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach35628.val Selector.valuation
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

private theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩ := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

private theorem aux804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 804 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 2 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 804 (by decide)]
  rfl

private theorem aux805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 805 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 5 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 805 (by decide)]
  rfl

private theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩ := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

private theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩ := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

private theorem aux816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 816 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 816 (by decide)]
  rfl

private theorem aux817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 817 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 817 (by decide)]
  rfl

private theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩ := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

private theorem aux887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 887 ↔ ordFull t A {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 887 (by decide)]
  rfl

private theorem aux888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 888 ↔ ordFull t B {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 888 (by decide)]
  rfl

private theorem aux907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 907 ↔ ordFull t A {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 907 (by decide)]
  rfl

private theorem aux908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 908 ↔ ordFull t B {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 908 (by decide)]
  rfl

private theorem aux909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 909 ↔ ordFull t A {0,2,5} {1,3,6} 4 1 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 909 (by decide)]
  rfl

private theorem aux910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 910 ↔ endFull t A B {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 910 (by decide)]
  rfl

private theorem aux917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 917 ↔ ordFull t A {0,2,5} {1,3,6} 4 6 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 917 (by decide)]
  rfl

private theorem aux918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 918 ↔ ordFull t B {0,2,5} {1,3,6} 4 1 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 918 (by decide)]
  rfl

private theorem aux919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 919 ↔ endFull t B A {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 919 (by decide)]
  rfl

private theorem aux926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 926 ↔ ordFull t B {0,2,5} {1,3,6} 4 6 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 926 (by decide)]
  rfl

private theorem aux936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 936 ↔ ordFull t B {1,3,6} {0,2,5} 4 0 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 936 (by decide)]
  rfl

private theorem aux937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 937 ↔ endFull t B A {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 937 (by decide)]
  rfl

private theorem aux944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 944 ↔ ordFull t B {1,3,6} {0,2,5} 4 5 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 944 (by decide)]
  rfl

private theorem aux945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 945 ↔ ordFull t A {0,2,5} {1,4,6} 3 1 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 945 (by decide)]
  rfl

private theorem aux946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 946 ↔ endFull t A B {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 946 (by decide)]
  rfl

private theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ ordFull t A {0,2,5} {1,4,6} 3 6 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

private theorem aux963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 963 ↔ ordFull t A {1,4,6} {0,2,5} 3 5 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 963 (by decide)]
  rfl

private theorem aux964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 964 ↔ ordFull t B {1,4,6} {0,2,5} 3 5 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 964 (by decide)]
  rfl

private theorem aux965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 965 ↔ ordFull t A {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 965 (by decide)]
  rfl

private theorem aux966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 966 ↔ ordFull t B {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach35628.val Selector.valuation
  rw [Membership.selector 966 (by decide)]
  rfl

private theorem c35580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 152 → ¬ v t A B 158 → ¬ v t A B 151 → ¬ v t A B 803 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux803.mpr h3)

private theorem c35622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 804 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,5,3,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux804.mp p).1)

private theorem c35624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 805 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨2,5,3,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux805.mp p).1)

private theorem c35626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 803 → ¬ v t A B 804 → ¬ v t A B 805 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux803.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux804.mpr hp)
  · exact n1 (aux805.mpr hq)

private theorem c35642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 812 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux812.mpr h3)

private theorem c35659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 812 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux812.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 154 → ¬ v t A B 156 → ¬ v t A B 157 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 154 → ¬ v t A B 156 → ¬ v t A B 151 → ¬ v t A B 815 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux815.mpr h3)

private theorem c35684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 816 → ¬ v t A B 159 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux816.mp p).1)

private theorem c35686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 817 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux817.mp p).1)

private theorem c35688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 815 → ¬ v t A B 816 → ¬ v t A B 817 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux815.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux816.mpr hp)
  · exact n1 (aux817.mpr hq)

private theorem c35689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 154 → ¬ v t A B 157 → ¬ v t A B 155 → ¬ v t A B 818 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux818.mpr h3)

private theorem c35690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 818 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux818.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c35735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 179 → ¬ v t A B 200 → ¬ v t A B 180 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 28 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 49 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 29 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 41 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,2⟩) h (by decide) (by decide) ((litPat false 40 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 191 → ¬ v t A B 194 → False := by
  intro p deny
  exact deny ((litPat true 43 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,2⟩) h.flip (by decide) (by decide) ((litPat true 40 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 42 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat false 118 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((litPat false 41 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 192 → ¬ v t A B 269 → False := by
  intro p deny
  exact deny ((litPat true 118 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((litPat true 41 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 66 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat false 66 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((litPat false 65 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 216 → ¬ v t A B 217 → False := by
  intro p deny
  exact deny ((litPat true 66 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((litPat true 65 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 68 → ¬ v t A B 79 → ¬ v t A B 71 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,5⟩) h (by decide) (by decide)
    ((litPat false 67 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 78 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 70 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c35972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 69 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat false 96 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,4⟩) h (by decide) (by decide) ((litPat false 68 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c35974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 219 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat true 96 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,4⟩) h.flip (by decide) (by decide) ((litPat true 68 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := (aux887.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 96 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux887.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 1 → ¬ v t A B 887 → ¬ v t A B 114 → False := by
  intro p na887 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 113 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na887 (aux887.mpr hand)

private theorem c36091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 1 → ¬ v t A B 887 → ¬ v t A B 97 → False := by
  intro p na887 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 96 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na887 (aux887.mpr hand)

private theorem c36092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 1 → ¬ v t A B 887 → ¬ v t A B 11 → False := by
  intro p na887 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 10 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na887 (aux887.mpr hand)

private theorem c36093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 247 → False := by
  intro p deny
  have mem := (aux888.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 96 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux888.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 151 → ¬ v t A B 888 → ¬ v t A B 264 → False := by
  intro p na888 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 113 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na888 (aux888.mpr hand)

private theorem c36102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 151 → ¬ v t A B 888 → ¬ v t A B 247 → False := by
  intro p na888 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 96 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na888 (aux888.mpr hand)

private theorem c36103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 151 → ¬ v t A B 888 → ¬ v t A B 161 → False := by
  intro p na888 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 10 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na888 (aux888.mpr hand)

private theorem c36198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 119 → False := by
  intro p deny
  have mem := (aux907.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 118 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux907.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux907.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux907.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {3,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 5 → ¬ v t A B 907 → ¬ v t A B 119 → False := by
  intro p na907 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 118 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na907 (aux907.mpr hand)

private theorem c36207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 5 → ¬ v t A B 907 → ¬ v t A B 102 → False := by
  intro p na907 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 101 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na907 (aux907.mpr hand)

private theorem c36208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 5 → ¬ v t A B 907 → ¬ v t A B 16 → False := by
  intro p na907 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na907 (aux907.mpr hand)

private theorem c36209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 908 → ¬ v t A B 269 → False := by
  intro p deny
  have mem := (aux908.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 118 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 908 → ¬ v t A B 159 → False := by
  intro p deny
  have mem := ((aux908.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 155 → ¬ v t A B 908 → ¬ v t A B 269 → False := by
  intro p na908 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 118 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na908 (aux908.mpr hand)

private theorem c36218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 155 → ¬ v t A B 908 → ¬ v t A B 252 → False := by
  intro p na908 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 101 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na908 (aux908.mpr hand)

private theorem c36219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 155 → ¬ v t A B 908 → ¬ v t A B 166 → False := by
  intro p na908 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35628 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na908 (aux908.mpr hand)

private theorem c36223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 909 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := ((aux909.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 74 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := (aux910.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 917 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := ((aux917.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 74 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 28 → ¬ v t A B 909 → ¬ v t A B 910 → ¬ v t A B 917 → ¬ v t A B 48 → False := by
  intro p na909 na910 na917 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 27 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth false 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35628 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na910 (aux910.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na909 (aux909.mpr hand)
    · exact na917 (aux917.mpr hand)

private theorem c36268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 918 → ¬ v t A B 229 → False := by
  intro p deny
  have mem := ((aux918.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := (aux919.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 229 → False := by
  intro p deny
  have mem := ((aux926.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth true 78 (by decide) [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 178 → ¬ v t A B 918 → ¬ v t A B 919 → ¬ v t A B 926 → ¬ v t A B 198 → False := by
  intro p na918 na919 na926 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 27 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth true 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35628 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na919 (aux919.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na918 (aux918.mpr hand)
    · exact na926 (aux926.mpr hand)

private theorem c36364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := ((aux936.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 225 → False := by
  intro p deny
  have mem := (aux937.mp p).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth true 74 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := ((aux944.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 178 → ¬ v t A B 936 → ¬ v t A B 937 → ¬ v t A B 944 → ¬ v t A B 225 → False := by
  intro p na936 na937 na944 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 27 (by decide) [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth true 74 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35628 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na937 (aux937.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na936 (aux936.mpr hand)
    · exact na944 (aux944.mpr hand)

private theorem c36411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 109 → False := by
  intro p deny
  have mem := ((aux945.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 108 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := (aux946.mp p).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth false 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 109 → False := by
  intro p deny
  have mem := ((aux953.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth false 108 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 38 → ¬ v t A B 945 → ¬ v t A B 946 → ¬ v t A B 953 → ¬ v t A B 48 → False := by
  intro p na945 na946 na953 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,4,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 37 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
    exact deny ((litBoth false 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35628 3 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35628 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na946 (aux946.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35628 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na945 (aux945.mpr hand)
    · exact na953 (aux953.mpr hand)

private theorem c36502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := (aux963.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth false 43 (by decide) [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := ((aux963.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth false 49 (by decide) [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := ((aux963.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth false 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 38 → ¬ v t A B 963 → ¬ v t A B 109 → False := by
  intro p na963 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 37 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth false 108 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na963 (aux963.mpr hand)

private theorem c36512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 38 → ¬ v t A B 963 → ¬ v t A B 44 → False := by
  intro p na963 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 37 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth false 43 (by decide) [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na963 (aux963.mpr hand)

private theorem c36513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := (aux964.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth true 43 (by decide) [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := ((aux964.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 188 → ¬ v t A B 964 → ¬ v t A B 259 → False := by
  intro p na964 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 37 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth true 108 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na964 (aux964.mpr hand)

private theorem c36523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 188 → ¬ v t A B 964 → ¬ v t A B 194 → False := by
  intro p na964 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 37 (by decide) [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth true 43 (by decide) [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 3 j = true → ∃ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35628 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35628 3 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na964 (aux964.mpr hand)

private theorem c36524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 965 → ¬ v t A B 67 → False := by
  intro p deny
  have mem := (aux965.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 66 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 965 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := ((aux965.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth false 74 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 65 → ¬ v t A B 965 → ¬ v t A B 92 → False := by
  intro p na965 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 64 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth false 91 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na965 (aux965.mpr hand)

private theorem c36534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 65 → ¬ v t A B 965 → ¬ v t A B 67 → False := by
  intro p na965 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 64 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth false 66 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na965 (aux965.mpr hand)

private theorem c36535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 966 → ¬ v t A B 217 → False := by
  intro p deny
  have mem := (aux966.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 966 → ¬ v t A B 225 → False := by
  intro p deny
  have mem := ((aux966.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth true 74 (by decide) [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c36543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 215 → ¬ v t A B 966 → ¬ v t A B 244 → False := by
  intro p na966 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 64 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth true 93 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na966 (aux966.mpr hand)

private theorem c36544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 215 → ¬ v t A B 966 → ¬ v t A B 242 → False := by
  intro p na966 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 64 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth true 91 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na966 (aux966.mpr hand)

private theorem c36545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35628) : v t A B 215 → ¬ v t A B 966 → ¬ v t A B 217 → False := by
  intro p na966 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 64 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j = true → ∃ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35628 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35628 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na966 (aux966.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 35628 i j = true) : False := by
  have agree : Realizes G t 35628 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 35628 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R35628.unsat (v t A B) (show R35628.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 15 (by decide), no 20 (by decide)⟩⟩, ⟨⟨no 27 (by decide), no 28 (by decide)⟩, ⟨no 29 (by decide), no 37 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 43 (by decide), no 47 (by decide)⟩, ⟨no 49 (by decide), no 64 (by decide)⟩⟩, ⟨⟨no 66 (by decide), no 67 (by decide)⟩, ⟨no 70 (by decide), no 74 (by decide)⟩⟩⟩, ⟨⟨⟨no 78 (by decide), no 91 (by decide)⟩, ⟨no 93 (by decide), no 96 (by decide)⟩⟩, ⟨⟨no 101 (by decide), no 108 (by decide)⟩, ⟨no 112 (by decide), no 113 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 118 (by decide), no 125 (by decide)⟩, ⟨row700 h.agree (rest t A B), row701 h.agree (rest t A B)⟩⟩, ⟨⟨row710 h.agree (rest t A B), row711 h.agree (rest t A B)⟩, ⟨row812 h.agree (rest t A B), row813 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row814 h.agree (rest t A B), row815 h.agree (rest t A B)⟩, ⟨row817 h.agree (rest t A B), row820 h.agree (rest t A B)⟩⟩, ⟨⟨row821 h.agree (rest t A B), row828 h.agree (rest t A B)⟩, ⟨row830 h.agree (rest t A B), row844 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row946 h.agree (rest t A B), row947 h.agree (rest t A B)⟩, ⟨row950 h.agree (rest t A B), row951 h.agree (rest t A B)⟩⟩, ⟨⟨row953 h.agree (rest t A B), row1108 h.agree (rest t A B)⟩, ⟨row1109 h.agree (rest t A B), row1112 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1113 h.agree (rest t A B), row1118 h.agree (rest t A B)⟩, ⟨row1119 h.agree (rest t A B), row1120 h.agree (rest t A B)⟩⟩, ⟨⟨row1121 h.agree (rest t A B), row1226 h.agree (rest t A B)⟩, ⟨row1227 h.agree (rest t A B), row1230 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1231 h.agree (rest t A B), row1233 h.agree (rest t A B)⟩, ⟨row1238 h.agree (rest t A B), row1239 h.agree (rest t A B)⟩⟩, ⟨⟨row1246 h.agree (rest t A B), row1247 h.agree (rest t A B)⟩, ⟨row1388 h.agree (rest t A B), row1390 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1391 h.agree (rest t A B), row1392 h.agree (rest t A B)⟩, ⟨row1394 h.agree (rest t A B), row1396 h.agree (rest t A B)⟩⟩, ⟨⟨row1398 h.agree (rest t A B), row1400 h.agree (rest t A B)⟩, ⟨row1402 h.agree (rest t A B), row1403 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1405 h.agree (rest t A B), row1406 h.agree (rest t A B)⟩, ⟨row1414 h.agree (rest t A B), row1415 h.agree (rest t A B)⟩⟩, ⟨⟨row1436 h.agree (rest t A B), row1438 h.agree (rest t A B)⟩, ⟨row1612 h.agree (rest t A B), row1613 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1614 h.agree (rest t A B), row1615 h.agree (rest t A B)⟩, ⟨row1623 h.agree (rest t A B), row1627 h.agree (rest t A B)⟩⟩, ⟨⟨row1629 h.agree (rest t A B), row1641 h.agree (rest t A B)⟩, ⟨row1780 h.agree (rest t A B), row1781 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1782 h.agree (rest t A B), row1783 h.agree (rest t A B)⟩, ⟨row1784 h.agree (rest t A B), row1785 h.agree (rest t A B)⟩⟩, ⟨⟨row1786 h.agree (rest t A B), row1787 h.agree (rest t A B)⟩, ⟨row1791 h.agree (rest t A B), row1800 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1803 h.agree (rest t A B), row1810 h.agree (rest t A B)⟩, ⟨row1811 h.agree (rest t A B), row1914 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row1915 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1916 h.agree (rest t A B)⟩, ⟨row1917 h.agree (rest t A B), row2037 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2038 h.agree (rest t A B), row2044 h.agree (rest t A B)⟩, ⟨row2068 h.agree (rest t A B), row2069 h.agree (rest t A B)⟩⟩, ⟨⟨row2198 h.agree (rest t A B), row2201 h.agree (rest t A B)⟩, ⟨row2380 h.agree (rest t A B), row2384 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2391 h.agree (rest t A B), row2400 h.agree (rest t A B)⟩, ⟨row2401 h.agree (rest t A B), row2406 h.agree (rest t A B)⟩⟩, ⟨⟨row2512 h.agree (rest t A B), row2514 h.agree (rest t A B)⟩, ⟨row2515 h.agree (rest t A B), row2666 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2667 h.agree (rest t A B), row2670 h.agree (rest t A B)⟩, ⟨row2671 h.agree (rest t A B), row2724 h.agree (rest t A B)⟩⟩, ⟨⟨row2850 h.agree (rest t A B), row2854 h.agree (rest t A B)⟩, ⟨row2855 h.agree (rest t A B), row2995 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3000 h.agree (rest t A B), row3001 h.agree (rest t A B)⟩, ⟨row3104 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3105 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3106 h.agree (rest t A B), row3107 h.agree (rest t A B)⟩, ⟨row3109 h.agree (rest t A B), row3230 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3234 h.agree (rest t A B), row3235 h.agree (rest t A B)⟩, ⟨row3237 h.agree (rest t A B), row3336 h.agree (rest t A B)⟩⟩, ⟨⟨row3337 h.agree (rest t A B), row3343 h.agree (rest t A B)⟩, ⟨row3519 h.agree (rest t A B), row3520 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3526 h.agree (rest t A B), row3532 h.agree (rest t A B)⟩, ⟨row3554 h.agree (rest t A B), row3576 h.agree (rest t A B)⟩⟩, ⟨⟨row3577 h.agree (rest t A B), row3704 h.agree (rest t A B)⟩, ⟨row3705 h.agree (rest t A B), row3706 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3707 h.agree (rest t A B), row3856 h.agree (rest t A B)⟩, ⟨row3858 h.agree (rest t A B), row3859 h.agree (rest t A B)⟩⟩, ⟨⟨row3872 h.agree (rest t A B), row3873 h.agree (rest t A B)⟩, ⟨row3988 h.agree (rest t A B), row3989 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3990 h.agree (rest t A B), row3991 h.agree (rest t A B)⟩, ⟨row4134 h.agree (rest t A B), row4138 h.agree (rest t A B)⟩⟩, ⟨⟨row4139 h.agree (rest t A B), row4164 h.agree (rest t A B)⟩, ⟨row4165 h.agree (rest t A B), row4294 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row4295 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4296 h.agree (rest t A B)⟩, ⟨row4297 h.agree (rest t A B), row4407 h.agree (rest t A B)⟩⟩, ⟨⟨row4416 h.agree (rest t A B), row4419 h.agree (rest t A B)⟩, ⟨row4590 h.agree (rest t A B), row4591 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4707 h.agree (rest t A B), row4710 h.agree (rest t A B)⟩, ⟨row4727 h.agree (rest t A B), row4739 h.agree (rest t A B)⟩⟩, ⟨⟨row4831 h.agree (rest t A B), row4834 h.agree (rest t A B)⟩, ⟨row4837 h.agree (rest t A B), row4855 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4983 h.agree (rest t A B), row4986 h.agree (rest t A B)⟩, ⟨row5150 h.agree (rest t A B), row5151 h.agree (rest t A B)⟩⟩, ⟨⟨row5153 h.agree (rest t A B), row5165 h.agree (rest t A B)⟩, ⟨row5319 h.agree (rest t A B), row5320 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5323 h.agree (rest t A B), row5430 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5431 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5434 h.agree (rest t A B)⟩⟩, ⟨⟨row5435 h.agree (rest t A B), row5436 h.agree (rest t A B)⟩, ⟨row5536 h.agree (rest t A B), row5538 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5539 h.agree (rest t A B), row5658 h.agree (rest t A B)⟩, ⟨row5659 h.agree (rest t A B), row5660 h.agree (rest t A B)⟩⟩, ⟨⟨row5768 h.agree (rest t A B), row5776 h.agree (rest t A B)⟩, ⟨row5778 h.agree (rest t A B), row5781 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5950 h.agree (rest t A B), row5973 h.agree (rest t A B)⟩, ⟨row6102 h.agree (rest t A B), row6104 h.agree (rest t A B)⟩⟩, ⟨⟨row6105 h.agree (rest t A B), row6224 h.agree (rest t A B)⟩, ⟨row6239 h.agree (rest t A B), row6406 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6410 h.agree (rest t A B), row6416 h.agree (rest t A B)⟩, ⟨row6417 h.agree (rest t A B), row6570 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6571 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6572 h.agree (rest t A B)⟩, ⟨row6573 h.agree (rest t A B), row6574 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6692 h.agree (rest t A B), row6693 h.agree (rest t A B)⟩, ⟨row6697 h.agree (rest t A B), row6700 h.agree (rest t A B)⟩⟩, ⟨⟨row6814 h.agree (rest t A B), row6815 h.agree (rest t A B)⟩, ⟨row6826 h.agree (rest t A B), row7000 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7004 h.agree (rest t A B), row7007 h.agree (rest t A B)⟩, ⟨row7020 h.agree (rest t A B), row7021 h.agree (rest t A B)⟩⟩, ⟨⟨row7028 h.agree (rest t A B), row7140 h.agree (rest t A B)⟩, ⟨row7141 h.agree (rest t A B), row7158 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7159 h.agree (rest t A B), row7272 h.agree (rest t A B)⟩, ⟨row7273 h.agree (rest t A B), row7276 h.agree (rest t A B)⟩⟩, ⟨⟨row7294 h.agree (rest t A B), row7410 h.agree (rest t A B)⟩, ⟨row7411 h.agree (rest t A B), row7414 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row7416 h.agree (rest t A B), row7448 h.agree (rest t A B)⟩, ⟨row7449 h.agree (rest t A B), row7600 h.agree (rest t A B)⟩⟩, ⟨⟨row7601 h.agree (rest t A B), row7603 h.agree (rest t A B)⟩, ⟨row7610 h.agree (rest t A B), row7630 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7748 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7749 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7750 h.agree (rest t A B), row7756 h.agree (rest t A B)⟩⟩, ⟨⟨row7757 h.agree (rest t A B), row7864 h.agree (rest t A B)⟩, ⟨row7865 h.agree (rest t A B), row7867 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7870 h.agree (rest t A B), row7871 h.agree (rest t A B)⟩, ⟨row8035 h.agree (rest t A B), row8040 h.agree (rest t A B)⟩⟩, ⟨⟨row8042 h.agree (rest t A B), row8043 h.agree (rest t A B)⟩, ⟨row8161 h.agree (rest t A B), row8163 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8166 h.agree (rest t A B), row8167 h.agree (rest t A B)⟩, ⟨row8296 h.agree (rest t A B), row8299 h.agree (rest t A B)⟩⟩, ⟨⟨row8301 h.agree (rest t A B), row8311 h.agree (rest t A B)⟩, ⟨row8321 h.agree (rest t A B), row8322 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8438 h.agree (rest t A B), row8439 h.agree (rest t A B)⟩, ⟨row8447 h.agree (rest t A B), row8459 h.agree (rest t A B)⟩⟩, ⟨⟨row8644 h.agree (rest t A B), row8645 h.agree (rest t A B)⟩, ⟨row8650 h.agree (rest t A B), row8672 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8709 h.agree (rest t A B), row8800 h.agree (rest t A B)⟩, ⟨row8801 h.agree (rest t A B), row8803 h.agree (rest t A B)⟩⟩, ⟨⟨row8819 h.agree (rest t A B), row8960 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8961 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11178 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11276 h.agree (rest t A B), row11402 h.agree (rest t A B)⟩, ⟨row11522 h.agree (rest t A B), row11680 h.agree (rest t A B)⟩⟩, ⟨⟨row11802 h.agree (rest t A B), row11996 h.agree (rest t A B)⟩, ⟨row12150 h.agree (rest t A B), row12296 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row12302 h.agree (rest t A B), row12304 h.agree (rest t A B)⟩, ⟨row12418 h.agree (rest t A B), row12444 h.agree (rest t A B)⟩⟩, ⟨⟨row12560 h.agree (rest t A B), row12688 h.agree (rest t A B)⟩, ⟨row12836 h.agree (rest t A B), row12950 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13134 h.agree (rest t A B), row13152 h.agree (rest t A B)⟩, ⟨row13284 h.agree (rest t A B), row13304 h.agree (rest t A B)⟩⟩, ⟨⟨row13440 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13452 h.agree (rest t A B)⟩, ⟨row13566 h.agree (rest t A B), row13692 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13848 h.agree (rest t A B), row13972 h.agree (rest t A B)⟩, ⟨row14130 h.agree (rest t A B), row14324 h.agree (rest t A B)⟩⟩, ⟨⟨row14490 h.agree (rest t A B), row14630 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14634 h.agree (rest t A B), row14750 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14910 h.agree (rest t A B), row15018 h.agree (rest t A B)⟩, ⟨row15162 h.agree (rest t A B), row15298 h.agree (rest t A B)⟩⟩, ⟨⟨row15472 h.agree (rest t A B), row15652 h.agree (rest t A B)⟩, ⟨row15770 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16914 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16915 h.agree (rest t A B), row17024 h.agree (rest t A B)⟩, ⟨row17025 h.agree (rest t A B), row17146 h.agree (rest t A B)⟩⟩, ⟨⟨row17147 h.agree (rest t A B), row17149 h.agree (rest t A B)⟩, ⟨row17153 h.agree (rest t A B), row17321 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17322 h.agree (rest t A B), row17323 h.agree (rest t A B)⟩, ⟨row17325 h.agree (rest t A B), row17456 h.agree (rest t A B)⟩⟩, ⟨⟨row17457 h.agree (rest t A B), row17459 h.agree (rest t A B)⟩, ⟨row17596 h.agree (rest t A B), row17597 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17623 h.agree (rest t A B), row17752 h.agree (rest t A B)⟩, ⟨row17753 h.agree (rest t A B), row17775 h.agree (rest t A B)⟩⟩, ⟨⟨row17815 h.agree (rest t A B), row17958 h.agree (rest t A B)⟩, ⟨row17959 h.agree (rest t A B), row17961 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18118 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18119 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18120 h.agree (rest t A B), row18121 h.agree (rest t A B)⟩⟩, ⟨⟨row18124 h.agree (rest t A B), row18126 h.agree (rest t A B)⟩, ⟨row18127 h.agree (rest t A B), row18138 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18141 h.agree (rest t A B), row18238 h.agree (rest t A B)⟩, ⟨row18239 h.agree (rest t A B), row18243 h.agree (rest t A B)⟩⟩, ⟨⟨row18250 h.agree (rest t A B), row18251 h.agree (rest t A B)⟩, ⟨row18280 h.agree (rest t A B), row18424 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row18425 h.agree (rest t A B), row18429 h.agree (rest t A B)⟩, ⟨row18432 h.agree (rest t A B), row18433 h.agree (rest t A B)⟩⟩, ⟨⟨row18436 h.agree (rest t A B), row18548 h.agree (rest t A B)⟩, ⟨row18549 h.agree (rest t A B), row18550 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18551 h.agree (rest t A B), row18688 h.agree (rest t A B)⟩, ⟨row18708 h.agree (rest t A B), row18709 h.agree (rest t A B)⟩⟩, ⟨⟨row18820 h.agree (rest t A B), row18821 h.agree (rest t A B)⟩, ⟨row18827 h.agree (rest t A B), row18843 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18861 h.agree (rest t A B), row19010 h.agree (rest t A B)⟩, ⟨row19011 h.agree (rest t A B), row19016 h.agree (rest t A B)⟩⟩, ⟨⟨row19030 h.agree (rest t A B), row19031 h.agree (rest t A B)⟩, ⟨row19032 h.agree (rest t A B), row19148 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19151 h.agree (rest t A B), row19177 h.agree (rest t A B)⟩, ⟨row19179 h.agree (rest t A B), row19296 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19297 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20383 h.agree (rest t A B)⟩, ⟨row20501 h.agree (rest t A B), row20625 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20781 h.agree (rest t A B), row20915 h.agree (rest t A B)⟩, ⟨row21063 h.agree (rest t A B), row21247 h.agree (rest t A B)⟩⟩, ⟨⟨row21443 h.agree (rest t A B), row21563 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row21571 h.agree (rest t A B), row21673 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21827 h.agree (rest t A B), row21955 h.agree (rest t A B)⟩, ⟨row22103 h.agree (rest t A B), row22219 h.agree (rest t A B)⟩⟩, ⟨⟨row22425 h.agree (rest t A B), row22571 h.agree (rest t A B)⟩, ⟨row22707 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30183 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30195 h.agree (rest t A B), row30303 h.agree (rest t A B)⟩, ⟨row30305 h.agree (rest t A B), row30309 h.agree (rest t A B)⟩⟩, ⟨⟨row30341 h.agree (rest t A B), row30443 h.agree (rest t A B)⟩, ⟨row30445 h.agree (rest t A B), row30581 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30585 h.agree (rest t A B), row30765 h.agree (rest t A B)⟩, ⟨row30773 h.agree (rest t A B), row30905 h.agree (rest t A B)⟩⟩, ⟨⟨row30929 h.agree (rest t A B), row31089 h.agree (rest t A B)⟩, ⟨row31231 h.agree (rest t A B), row31335 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c35580 h, c35612 h⟩, ⟨c35622, c35624⟩⟩, ⟨⟨c35626, c35642 h⟩, ⟨c35658 h, c35659⟩⟩⟩, ⟨⟨⟨c35673 h, c35674 h⟩, ⟨c35684, c35686⟩⟩, ⟨⟨c35688, c35689 h⟩, ⟨c35690, c35735 h⟩⟩⟩⟩, ⟨⟨⟨⟨c35898 h, c35900 h⟩, ⟨c35902 h, c35904 h⟩⟩, ⟨⟨c35906 h, c35908 h⟩, ⟨c35910 h, c35972 h⟩⟩⟩, ⟨⟨⟨c35974 h, c36082⟩, ⟨c36083, c36090 h⟩⟩, ⟨⟨c36091 h, c36092 h⟩, ⟨c36093, c36094⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36101 h, c36102 h⟩, ⟨c36103 h, c36198⟩⟩, ⟨⟨c36199, c36201⟩, ⟨c36203, c36206 h⟩⟩⟩, ⟨⟨⟨c36207 h, c36208 h⟩, ⟨c36209, c36210⟩⟩, ⟨⟨c36217 h, c36218 h⟩, ⟨c36219 h, c36223⟩⟩⟩⟩, ⟨⟨⟨⟨c36228, c36259⟩, ⟨c36265 h, c36268⟩⟩, ⟨⟨c36275, c36304⟩, ⟨c36312 h, c36364⟩⟩⟩, ⟨⟨⟨c36369, c36400⟩, ⟨c36406 h, c36411⟩⟩, ⟨⟨c36416, c36447⟩, ⟨c36453 h, c36502⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c36503, c36505⟩, ⟨c36511 h, c36512 h⟩⟩, ⟨⟨c36513, c36516⟩, ⟨c36522 h, c36523 h⟩⟩⟩, ⟨⟨⟨c36524, c36527⟩, ⟨c36533 h, c36534 h⟩⟩, ⟨⟨c36535, c36538⟩, ⟨c36543 h, c36544 h⟩⟩⟩⟩, c36545 h⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble35628
