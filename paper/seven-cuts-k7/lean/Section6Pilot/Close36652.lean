import Section6Pilot.Attach36652
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch05
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble36652
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask36652 Attach36652 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 737 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩
  | 740 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,5⟩
  | 741 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 3
  | 742 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 6
  | 743 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩
  | 746 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩
  | 749 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,5⟩
  | 750 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 2
  | 751 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 6
  | 752 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩
  | 753 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 3
  | 754 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 5
  | 755 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩
  | 756 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2
  | 757 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6
  | 758 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩
  | 759 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 3
  | 760 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 5
  | 761 => endFull t A B {0,1,4} {2,5,6} 3 2
  | 768 => ordFull t A {0,1,4} {2,5,6} 3 5
  | 769 => ordFull t A {0,1,4} {2,5,6} 3 6
  | 779 => ordFull t A {2,5,6} {0,1,4} 3 1
  | 780 => ordFull t B {2,5,6} {0,1,4} 3 1
  | 799 => ordFull t A {3,5,6} {0,1,4} 2 0
  | 800 => ordFull t B {3,5,6} {0,1,4} 2 0
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach36652.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach36652.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach36652.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach36652.val Selector.valuation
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

private theorem aux737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 737 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩ := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 737 (by decide)]
  rfl

private theorem aux740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 740 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,5⟩ := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 740 (by decide)]
  rfl

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 3 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 6 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩ := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩ := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,5⟩ := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩ := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 3 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 5 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩ := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩ := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 3 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 5 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ endFull t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 768 ↔ ordFull t A {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 768 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ ordFull t A {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ ordFull t A {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ ordFull t B {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ ordFull t A {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

private theorem aux800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 800 ↔ ordFull t B {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach36652.val Selector.valuation
  rw [Membership.selector 800 (by decide)]
  rfl

private theorem c31136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 737 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux737.mpr h3)

private theorem c31139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat false 90 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux737.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 737 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat false 89 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux737.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 740 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face ⟨3,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux740.mpr h3)

private theorem c31155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat false 84 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨3,6,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux740.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat false 76 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨3,6,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux740.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 741 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux741.mp p).1)

private theorem c31164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 742 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.armFace ⟨3,6,2,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux742.mp p).1)

private theorem c31166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 740 → ¬ v t A B 741 → ¬ v t A B 742 → ¬ v t A B 125 → False := by
  intro p n0 n1 nb
  rcases (aux740.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux741.mpr hp)
  · exact n1 (aux742.mpr hq)

private theorem c31167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 122 → ¬ v t A B 128 → ¬ v t A B 123 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 122 → ¬ v t A B 128 → ¬ v t A B 121 → ¬ v t A B 743 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux743.mpr h3)

private theorem c31170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 211 → False := by
  intro p deny
  exact deny ((litPat true 90 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 743 → ¬ v t A B 210 → False := by
  intro p deny
  exact deny ((litPat true 89 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨2,5,3,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux743.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 122 → ¬ v t A B 123 → ¬ v t A B 125 → ¬ v t A B 746 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 2, 0, 1, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.face ⟨3,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux746.mpr h3)

private theorem c31186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 205 → False := by
  intro p deny
  exact deny ((litPat true 84 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨3,6,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c31190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 746 → ¬ v t A B 197 → False := by
  intro p deny
  exact deny ((litPat true 76 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨3,6,2,5⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux746.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c31198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 749 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux749.mpr h3)

private theorem c31201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat false 96 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat false 92 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux749.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux750.mp p).1)

private theorem c31211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 751 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 1, 2, 0, 1, 3] (TradeIndex.armFace ⟨2,6,3,5⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux751.mp p).1)

private theorem c31213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 750 → ¬ v t A B 751 → ¬ v t A B 121 → False := by
  intro p n0 n1 nb
  rcases (aux749.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux750.mpr hp)
  · exact n1 (aux751.mpr hq)

private theorem c31214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 752 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux752.mpr h3)

private theorem c31215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux752.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c31224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨3,5,2,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux753.mp p).1)

private theorem c31225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 753 → ¬ v t A B 122 → ¬ v t A B 125 → ¬ v t A B 128 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 19 72) (fun q => TradeIndex.armTest ⟨3,5,2,6⟩ 3 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [122, 125, 128] (by decide +kernel) (aux753.mp p).2

private theorem c31226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.armFace ⟨3,5,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux754.mp p).1)

private theorem c31227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 754 → ¬ v t A B 121 → ¬ v t A B 125 → ¬ v t A B 129 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 19 96) (fun q => TradeIndex.armTest ⟨3,5,2,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [121, 125, 129] (by decide +kernel) (aux754.mp p).2

private theorem c31228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 752 → ¬ v t A B 753 → ¬ v t A B 754 → ¬ v t A B 125 → False := by
  intro p n0 n1 nb
  rcases (aux752.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux753.mpr hp)
  · exact n1 (aux754.mpr hq)

private theorem c31229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 124 → ¬ v t A B 126 → ¬ v t A B 127 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c31230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 124 → ¬ v t A B 126 → ¬ v t A B 121 → ¬ v t A B 755 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 1, 2, 0, 2, 3] (TradeIndex.face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux755.mpr h3)

private theorem c31232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 217 → False := by
  intro p deny
  exact deny ((litPat true 96 [0, 1, 2, 3, 1, 4, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c31236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 213 → False := by
  intro p deny
  exact deny ((litPat true 92 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,3,5⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux755.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c31241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 756 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 19 36) (fun q => TradeIndex.armTest ⟨2,6,3,5⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 2, 3] (by decide +kernel) (aux756.mp p).2

private theorem c31243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 757 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 19 96) (fun q => TradeIndex.armTest ⟨2,6,3,5⟩ 6 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 9] (by decide +kernel) (aux757.mp p).2

private theorem c31244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 755 → ¬ v t A B 756 → ¬ v t A B 757 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux755.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨2,6,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux756.mpr hp)
  · exact n1 (aux757.mpr hq)

private theorem c31245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 124 → ¬ v t A B 127 → ¬ v t A B 125 → ¬ v t A B 758 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux758.mpr h3)

private theorem c31255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 759 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 2, 0, 3, 3] (TradeIndex.armFace ⟨3,5,2,6⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux759.mp p).1)

private theorem c31257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 760 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 2, 0, 3, 2] (TradeIndex.armFace ⟨3,5,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux760.mp p).1)

private theorem c31259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 758 → ¬ v t A B 759 → ¬ v t A B 760 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux758.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨3,5,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux759.mpr hp)
  · exact n1 (aux760.mpr hq)

private theorem c31284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 36 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat false 93 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((litPat false 35 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 156 → ¬ v t A B 214 → False := by
  intro p deny
  exact deny ((litPat true 93 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((litPat true 35 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 56 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat false 75 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,4⟩) h (by decide) (by decide) ((litPat false 55 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 176 → ¬ v t A B 196 → False := by
  intro p deny
  exact deny ((litPat true 75 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,4⟩) h.flip (by decide) (by decide) ((litPat true 55 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c31301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 121 → ¬ v t A B 127 → ¬ v t A B 123 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,4} {2,5,6} 3 2 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 3] rfl (by decide +kernel))

private theorem c31302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 5 → ¬ v t A B 8 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 7 5 {0,1,4} {3,5,6} 2 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 3] rfl (by decide +kernel))

private theorem c31303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 125 → ¬ v t A B 128 → ¬ v t A B 126 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 7 5 {0,1,4} {3,5,6} 2 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 3] rfl (by decide +kernel))

private theorem c31304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux761.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 89 → False := by
  intro p deny
  have mem := ((aux768.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 88 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 11 → False := by
  intro p deny
  have mem := ((aux768.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 10 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 89 → False := by
  intro p deny
  have mem := ((aux769.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 88 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 769 → ¬ v t A B 11 → False := by
  intro p deny
  have mem := ((aux769.mp p).2.1 4 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 10 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {0,1} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 1 → ¬ v t A B 761 → ¬ v t A B 768 → ¬ v t A B 769 → ¬ v t A B 9 → False := by
  intro p na761 na768 na769 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36652 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 36652 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na761 (aux761.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 36652 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na768 (aux768.mpr hand)
    · exact na769 (aux769.mpr hand)

private theorem c31398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := (aux779.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 75 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux779.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux779.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux779.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 1 → ¬ v t A B 779 → ¬ v t A B 89 → False := by
  intro p na779 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 88 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na779 (aux779.mpr hand)

private theorem c31407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 1 → ¬ v t A B 779 → ¬ v t A B 76 → False := by
  intro p na779 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 75 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na779 (aux779.mpr hand)

private theorem c31408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 1 → ¬ v t A B 779 → ¬ v t A B 11 → False := by
  intro p na779 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 10 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na779 (aux779.mpr hand)

private theorem c31409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 196 → False := by
  intro p deny
  have mem := (aux780.mp p).1
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth true 75 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux780.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 127 → False := by
  intro p deny
  have mem := ((aux780.mp p).2.1 5 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 5 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 2, 0, 3, 1] rfl {2,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux780.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 2, 0, 1, 3] rfl {2,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 121 → ¬ v t A B 780 → ¬ v t A B 209 → False := by
  intro p na780 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 88 (by decide) [0, 1, 2, 3, 1, 2, 2] rfl {2,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na780 (aux780.mpr hand)

private theorem c31418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 121 → ¬ v t A B 780 → ¬ v t A B 196 → False := by
  intro p na780 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 75 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {2,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na780 (aux780.mpr hand)

private theorem c31419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 121 → ¬ v t A B 780 → ¬ v t A B 131 → False := by
  intro p na780 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 10 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 3 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 3 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na780 (aux780.mpr hand)

private theorem c31514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 94 → False := by
  intro p deny
  have mem := (aux799.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth false 93 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 799 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux799.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {3,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 5 → ¬ v t A B 799 → ¬ v t A B 94 → False := by
  intro p na799 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth false 93 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na799 (aux799.mpr hand)

private theorem c31523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 5 → ¬ v t A B 799 → ¬ v t A B 81 → False := by
  intro p na799 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth false 80 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na799 (aux799.mpr hand)

private theorem c31524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 5 → ¬ v t A B 799 → ¬ v t A B 16 → False := by
  intro p na799 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na799 (aux799.mpr hand)

private theorem c31525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 214 → False := by
  intro p deny
  have mem := (aux800.mp p).1
  rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
  exact deny ((litBoth true 93 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux800.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 128 → False := by
  intro p deny
  have mem := ((aux800.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {3,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 800 → ¬ v t A B 126 → False := by
  intro p deny
  have mem := ((aux800.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {3,5} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c31533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 125 → ¬ v t A B 800 → ¬ v t A B 214 → False := by
  intro p na800 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
    exact deny ((litBoth true 93 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na800 (aux800.mpr hand)

private theorem c31534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 125 → ¬ v t A B 800 → ¬ v t A B 201 → False := by
  intro p na800 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
    exact deny ((litBoth true 80 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na800 (aux800.mpr hand)

private theorem c31535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 36652) : v t A B 125 → ¬ v t A B 800 → ¬ v t A B 136 → False := by
  intro p na800 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth true 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j = true → ∃ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 36652 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36652 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na800 (aux800.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 36652 i j = true) : False := by
  have agree : Realizes G t 36652 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 36652 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R36652.unsat (v t A B) (show R36652.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 10 (by decide)⟩, ⟨no 15 (by decide), no 20 (by decide)⟩⟩, ⟨⟨no 75 (by decide), no 76 (by decide)⟩, ⟨no 80 (by decide), no 84 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 87 (by decide), no 88 (by decide)⟩, ⟨no 89 (by decide), no 90 (by decide)⟩⟩, ⟨⟨no 92 (by decide), no 93 (by decide)⟩, ⟨no 96 (by decide), row578 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row579 h.agree (rest t A B), row592 h.agree (rest t A B)⟩, ⟨row593 h.agree (rest t A B), row682 h.agree (rest t A B)⟩⟩, ⟨⟨row683 h.agree (rest t A B), row688 h.agree (rest t A B)⟩, ⟨row689 h.agree (rest t A B), row698 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row699 h.agree (rest t A B), row804 h.agree (rest t A B)⟩, ⟨row805 h.agree (rest t A B), row808 h.agree (rest t A B)⟩⟩, ⟨⟨row810 h.agree (rest t A B), row811 h.agree (rest t A B)⟩, ⟨row813 h.agree (rest t A B), row819 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row831 h.agree (rest t A B), row938 h.agree (rest t A B)⟩, ⟨row939 h.agree (rest t A B), row940 h.agree (rest t A B)⟩⟩, ⟨⟨row941 h.agree (rest t A B), row1030 h.agree (rest t A B)⟩, ⟨row1031 h.agree (rest t A B), row1035 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1036 h.agree (rest t A B), row1037 h.agree (rest t A B)⟩, ⟨row1039 h.agree (rest t A B), row1042 h.agree (rest t A B)⟩⟩, ⟨⟨row1043 h.agree (rest t A B), row1052 h.agree (rest t A B)⟩, ⟨row1180 h.agree (rest t A B), row1181 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1200 h.agree (rest t A B), row1201 h.agree (rest t A B)⟩, ⟨row1202 h.agree (rest t A B), row1203 h.agree (rest t A B)⟩⟩, ⟨⟨row1384 h.agree (rest t A B), row1386 h.agree (rest t A B)⟩, ⟨row1387 h.agree (rest t A B), row1389 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1401 h.agree (rest t A B), row1403 h.agree (rest t A B)⟩, ⟨row1413 h.agree (rest t A B), row1530 h.agree (rest t A B)⟩⟩, ⟨⟨row1531 h.agree (rest t A B), row1540 h.agree (rest t A B)⟩, ⟨row1541 h.agree (rest t A B), row1626 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1627 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1628 h.agree (rest t A B)⟩, ⟨row1629 h.agree (rest t A B), row1632 h.agree (rest t A B)⟩⟩, ⟨⟨row1644 h.agree (rest t A B), row1752 h.agree (rest t A B)⟩, ⟨row1753 h.agree (rest t A B), row1888 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1890 h.agree (rest t A B), row1891 h.agree (rest t A B)⟩, ⟨row1902 h.agree (rest t A B), row1903 h.agree (rest t A B)⟩⟩, ⟨⟨row2050 h.agree (rest t A B), row2051 h.agree (rest t A B)⟩, ⟨row2060 h.agree (rest t A B), row2152 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2153 h.agree (rest t A B), row2290 h.agree (rest t A B)⟩, ⟨row2304 h.agree (rest t A B), row2328 h.agree (rest t A B)⟩⟩, ⟨⟨row2329 h.agree (rest t A B), row2450 h.agree (rest t A B)⟩, ⟨row2451 h.agree (rest t A B), row2556 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2557 h.agree (rest t A B), row2624 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2625 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2626 h.agree (rest t A B)⟩⟩, ⟨⟨row2630 h.agree (rest t A B), row2632 h.agree (rest t A B)⟩, ⟨row2633 h.agree (rest t A B), row2734 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2735 h.agree (rest t A B), row2832 h.agree (rest t A B)⟩, ⟨row2834 h.agree (rest t A B), row2846 h.agree (rest t A B)⟩⟩, ⟨⟨row2847 h.agree (rest t A B), row3006 h.agree (rest t A B)⟩, ⟨row3007 h.agree (rest t A B), row3030 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3031 h.agree (rest t A B), row3164 h.agree (rest t A B)⟩, ⟨row3166 h.agree (rest t A B), row3167 h.agree (rest t A B)⟩⟩, ⟨⟨row3294 h.agree (rest t A B), row3300 h.agree (rest t A B)⟩, ⟨row3301 h.agree (rest t A B), row3311 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3408 h.agree (rest t A B), row3410 h.agree (rest t A B)⟩, ⟨row3411 h.agree (rest t A B), row3540 h.agree (rest t A B)⟩⟩, ⟨⟨row3554 h.agree (rest t A B), row3555 h.agree (rest t A B)⟩, ⟨row3664 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3665 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3666 h.agree (rest t A B), row3667 h.agree (rest t A B)⟩, ⟨row3762 h.agree (rest t A B), row3763 h.agree (rest t A B)⟩⟩, ⟨⟨row3778 h.agree (rest t A B), row3779 h.agree (rest t A B)⟩, ⟨row3812 h.agree (rest t A B), row3813 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3922 h.agree (rest t A B), row3923 h.agree (rest t A B)⟩, ⟨row4032 h.agree (rest t A B), row4033 h.agree (rest t A B)⟩⟩, ⟨⟨row4067 h.agree (rest t A B), row4106 h.agree (rest t A B)⟩, ⟨row4107 h.agree (rest t A B), row4113 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4116 h.agree (rest t A B), row4117 h.agree (rest t A B)⟩, ⟨row4132 h.agree (rest t A B), row4262 h.agree (rest t A B)⟩⟩, ⟨⟨row4263 h.agree (rest t A B), row4284 h.agree (rest t A B)⟩, ⟨row4285 h.agree (rest t A B), row4410 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4412 h.agree (rest t A B), row4413 h.agree (rest t A B)⟩, ⟨row4425 h.agree (rest t A B), row4429 h.agree (rest t A B)⟩⟩, ⟨⟨row4437 h.agree (rest t A B), row4574 h.agree (rest t A B)⟩, ⟨row4575 h.agree (rest t A B), row4576 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4582 h.agree (rest t A B), row4583 h.agree (rest t A B)⟩, ⟨row4674 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4675 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4676 h.agree (rest t A B), row4677 h.agree (rest t A B)⟩, ⟨row4768 h.agree (rest t A B), row4769 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4772 h.agree (rest t A B), row4773 h.agree (rest t A B)⟩, ⟨row4781 h.agree (rest t A B), row4872 h.agree (rest t A B)⟩⟩, ⟨⟨row4873 h.agree (rest t A B), row4875 h.agree (rest t A B)⟩, ⟨row4966 h.agree (rest t A B), row4967 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4982 h.agree (rest t A B), row4983 h.agree (rest t A B)⟩, ⟨row5121 h.agree (rest t A B), row5126 h.agree (rest t A B)⟩⟩, ⟨⟨row5129 h.agree (rest t A B), row5132 h.agree (rest t A B)⟩, ⟨row5264 h.agree (rest t A B), row5265 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5366 h.agree (rest t A B), row5367 h.agree (rest t A B)⟩, ⟨row5383 h.agree (rest t A B), row5388 h.agree (rest t A B)⟩⟩, ⟨⟨row5391 h.agree (rest t A B), row5548 h.agree (rest t A B)⟩, ⟨row5549 h.agree (rest t A B), row5561 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5698 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5699 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row5700 h.agree (rest t A B), row5701 h.agree (rest t A B)⟩⟩, ⟨⟨row5704 h.agree (rest t A B), row5705 h.agree (rest t A B)⟩, ⟨row5712 h.agree (rest t A B), row5713 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5806 h.agree (rest t A B), row5807 h.agree (rest t A B)⟩, ⟨row5808 h.agree (rest t A B), row5809 h.agree (rest t A B)⟩⟩, ⟨⟨row5898 h.agree (rest t A B), row5899 h.agree (rest t A B)⟩, ⟨row5914 h.agree (rest t A B), row5915 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5922 h.agree (rest t A B), row5923 h.agree (rest t A B)⟩, ⟨row6062 h.agree (rest t A B), row6063 h.agree (rest t A B)⟩⟩, ⟨⟨row6064 h.agree (rest t A B), row6065 h.agree (rest t A B)⟩, ⟨row6150 h.agree (rest t A B), row6151 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6166 h.agree (rest t A B), row6167 h.agree (rest t A B)⟩, ⟨row6274 h.agree (rest t A B), row6275 h.agree (rest t A B)⟩⟩, ⟨⟨row6277 h.agree (rest t A B), row6278 h.agree (rest t A B)⟩, ⟨row6279 h.agree (rest t A B), row6280 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6283 h.agree (rest t A B), row6402 h.agree (rest t A B)⟩, ⟨row6403 h.agree (rest t A B), row6406 h.agree (rest t A B)⟩⟩, ⟨⟨row6407 h.agree (rest t A B), row6408 h.agree (rest t A B)⟩, ⟨row6412 h.agree (rest t A B), row6433 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6586 h.agree (rest t A B), row6587 h.agree (rest t A B)⟩, ⟨row6588 h.agree (rest t A B), row6593 h.agree (rest t A B)⟩⟩, ⟨⟨row6597 h.agree (rest t A B), row6605 h.agree (rest t A B)⟩, ⟨row6612 h.agree (rest t A B), row6728 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row6729 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6732 h.agree (rest t A B)⟩, ⟨row6733 h.agree (rest t A B), row6734 h.agree (rest t A B)⟩⟩, ⟨⟨row6735 h.agree (rest t A B), row6743 h.agree (rest t A B)⟩, ⟨row6838 h.agree (rest t A B), row6839 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6840 h.agree (rest t A B), row6841 h.agree (rest t A B)⟩, ⟨row6869 h.agree (rest t A B), row6984 h.agree (rest t A B)⟩⟩, ⟨⟨row6985 h.agree (rest t A B), row6986 h.agree (rest t A B)⟩, ⟨row6987 h.agree (rest t A B), row7096 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row7097 h.agree (rest t A B), row7098 h.agree (rest t A B)⟩, ⟨row7099 h.agree (rest t A B), row7202 h.agree (rest t A B)⟩⟩, ⟨⟨row7203 h.agree (rest t A B), row7218 h.agree (rest t A B)⟩, ⟨row7219 h.agree (rest t A B), row7311 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7315 h.agree (rest t A B), row7316 h.agree (rest t A B)⟩, ⟨row7317 h.agree (rest t A B), row7319 h.agree (rest t A B)⟩⟩, ⟨⟨row7324 h.agree (rest t A B), row7486 h.agree (rest t A B)⟩, ⟨row7487 h.agree (rest t A B), row7491 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7493 h.agree (rest t A B), row7497 h.agree (rest t A B)⟩, ⟨row7630 h.agree (rest t A B), row7631 h.agree (rest t A B)⟩⟩, ⟨⟨row7639 h.agree (rest t A B), row7643 h.agree (rest t A B)⟩, ⟨row7647 h.agree (rest t A B), row7655 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7776 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7777 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10706 h.agree (rest t A B), row10812 h.agree (rest t A B)⟩⟩, ⟨⟨row10928 h.agree (rest t A B), row11036 h.agree (rest t A B)⟩, ⟨row11152 h.agree (rest t A B), row11160 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11254 h.agree (rest t A B), row11258 h.agree (rest t A B)⟩, ⟨row11426 h.agree (rest t A B), row11428 h.agree (rest t A B)⟩⟩, ⟨⟨row11564 h.agree (rest t A B), row11566 h.agree (rest t A B)⟩, ⟨row11718 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12764 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12765 h.agree (rest t A B), row12856 h.agree (rest t A B)⟩, ⟨row12865 h.agree (rest t A B), row13003 h.agree (rest t A B)⟩⟩, ⟨⟨row13018 h.agree (rest t A B), row13019 h.agree (rest t A B)⟩, ⟨row13102 h.agree (rest t A B), row13103 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13199 h.agree (rest t A B), row13204 h.agree (rest t A B)⟩, ⟨row13207 h.agree (rest t A B), row13221 h.agree (rest t A B)⟩⟩, ⟨⟨row13339 h.agree (rest t A B), row13354 h.agree (rest t A B)⟩, ⟨row13355 h.agree (rest t A B), row13510 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13513 h.agree (rest t A B), row13527 h.agree (rest t A B)⟩, ⟨row13541 h.agree (rest t A B), row13661 h.agree (rest t A B)⟩⟩, ⟨⟨row13668 h.agree (rest t A B), row13669 h.agree (rest t A B)⟩, ⟨row13752 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13753 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13754 h.agree (rest t A B), row13755 h.agree (rest t A B)⟩, ⟨row13764 h.agree (rest t A B), row13765 h.agree (rest t A B)⟩⟩, ⟨⟨row13848 h.agree (rest t A B), row13849 h.agree (rest t A B)⟩, ⟨row13850 h.agree (rest t A B), row13856 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13857 h.agree (rest t A B), row13862 h.agree (rest t A B)⟩, ⟨row13863 h.agree (rest t A B), row13944 h.agree (rest t A B)⟩⟩, ⟨⟨row13945 h.agree (rest t A B), row13950 h.agree (rest t A B)⟩, ⟨row13951 h.agree (rest t A B), row13952 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14052 h.agree (rest t A B), row14053 h.agree (rest t A B)⟩, ⟨row14066 h.agree (rest t A B), row14067 h.agree (rest t A B)⟩⟩, ⟨⟨row14074 h.agree (rest t A B), row14075 h.agree (rest t A B)⟩, ⟨row14198 h.agree (rest t A B), row14199 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14202 h.agree (rest t A B), row14204 h.agree (rest t A B)⟩, ⟨row14205 h.agree (rest t A B), row14206 h.agree (rest t A B)⟩⟩, ⟨⟨row14207 h.agree (rest t A B), row14208 h.agree (rest t A B)⟩, ⟨row14209 h.agree (rest t A B), row14221 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14330 h.agree (rest t A B), row14331 h.agree (rest t A B)⟩, ⟨row14344 h.agree (rest t A B), row14345 h.agree (rest t A B)⟩⟩, ⟨⟨row14383 h.agree (rest t A B), row14444 h.agree (rest t A B)⟩, ⟨row14445 h.agree (rest t A B), row14446 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14458 h.agree (rest t A B), row14459 h.agree (rest t A B)⟩, ⟨row14460 h.agree (rest t A B), row14461 h.agree (rest t A B)⟩⟩, ⟨⟨row14463 h.agree (rest t A B), row14468 h.agree (rest t A B)⟩, ⟨row14475 h.agree (rest t A B), row14594 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14595 h.agree (rest t A B), row14611 h.agree (rest t A B)⟩, ⟨row14634 h.agree (rest t A B), row14635 h.agree (rest t A B)⟩⟩, ⟨⟨row14687 h.agree (rest t A B), row14764 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14765 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14768 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14769 h.agree (rest t A B), row14772 h.agree (rest t A B)⟩, ⟨row14773 h.agree (rest t A B), row14790 h.agree (rest t A B)⟩⟩, ⟨⟨row14862 h.agree (rest t A B), row14863 h.agree (rest t A B)⟩, ⟨row14872 h.agree (rest t A B), row14873 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row14878 h.agree (rest t A B), row14879 h.agree (rest t A B)⟩, ⟨row14964 h.agree (rest t A B), row14965 h.agree (rest t A B)⟩⟩, ⟨⟨row14968 h.agree (rest t A B), row14969 h.agree (rest t A B)⟩, ⟨row15121 h.agree (rest t A B), row15128 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15129 h.agree (rest t A B), row15130 h.agree (rest t A B)⟩, ⟨row15131 h.agree (rest t A B), row15236 h.agree (rest t A B)⟩⟩, ⟨⟨row15237 h.agree (rest t A B), row15238 h.agree (rest t A B)⟩, ⟨row15239 h.agree (rest t A B), row15256 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15257 h.agree (rest t A B), row15372 h.agree (rest t A B)⟩, ⟨row15373 h.agree (rest t A B), row15375 h.agree (rest t A B)⟩⟩, ⟨⟨row15379 h.agree (rest t A B), row15380 h.agree (rest t A B)⟩, ⟨row15382 h.agree (rest t A B), row15384 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15393 h.agree (rest t A B), row15498 h.agree (rest t A B)⟩, ⟨row15499 h.agree (rest t A B), row15502 h.agree (rest t A B)⟩⟩, ⟨⟨row15503 h.agree (rest t A B), row15507 h.agree (rest t A B)⟩, ⟨row15513 h.agree (rest t A B), row15533 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15680 h.agree (rest t A B), row15681 h.agree (rest t A B)⟩, ⟨row15682 h.agree (rest t A B), row15687 h.agree (rest t A B)⟩⟩, ⟨⟨row15697 h.agree (rest t A B), row15698 h.agree (rest t A B)⟩, ⟨row15711 h.agree (rest t A B), row15800 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row15801 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15806 h.agree (rest t A B)⟩, ⟨row15807 h.agree (rest t A B), row15812 h.agree (rest t A B)⟩⟩, ⟨⟨row15813 h.agree (rest t A B), row15914 h.agree (rest t A B)⟩, ⟨row15915 h.agree (rest t A B), row15922 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15923 h.agree (rest t A B), row16074 h.agree (rest t A B)⟩, ⟨row16075 h.agree (rest t A B), row16076 h.agree (rest t A B)⟩⟩, ⟨⟨row16077 h.agree (rest t A B), row16185 h.agree (rest t A B)⟩, ⟨row16196 h.agree (rest t A B), row16197 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16198 h.agree (rest t A B), row16199 h.agree (rest t A B)⟩, ⟨row16316 h.agree (rest t A B), row16317 h.agree (rest t A B)⟩⟩, ⟨⟨row16326 h.agree (rest t A B), row16327 h.agree (rest t A B)⟩, ⟨row16424 h.agree (rest t A B), row16425 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16431 h.agree (rest t A B), row16436 h.agree (rest t A B)⟩, ⟨row16574 h.agree (rest t A B), row16575 h.agree (rest t A B)⟩⟩, ⟨⟨row16579 h.agree (rest t A B), row16580 h.agree (rest t A B)⟩, ⟨row16581 h.agree (rest t A B), row16583 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16694 h.agree (rest t A B), row16696 h.agree (rest t A B)⟩, ⟨row16697 h.agree (rest t A B), row16711 h.agree (rest t A B)⟩⟩, ⟨⟨row16808 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16809 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row22576 h.agree (rest t A B), row22577 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22584 h.agree (rest t A B), row22676 h.agree (rest t A B)⟩, ⟨row22677 h.agree (rest t A B), row22748 h.agree (rest t A B)⟩⟩, ⟨⟨row22749 h.agree (rest t A B), row22902 h.agree (rest t A B)⟩, ⟨row22903 h.agree (rest t A B), row23022 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23023 h.agree (rest t A B), row23160 h.agree (rest t A B)⟩, ⟨row23161 h.agree (rest t A B), row23256 h.agree (rest t A B)⟩⟩, ⟨⟨row23265 h.agree (rest t A B), row23266 h.agree (rest t A B)⟩, ⟨row23406 h.agree (rest t A B), row23421 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row23428 h.agree (rest t A B), row23536 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23537 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23540 h.agree (rest t A B)⟩⟩, ⟨⟨row23541 h.agree (rest t A B), row23543 h.agree (rest t A B)⟩, ⟨row23548 h.agree (rest t A B), row23626 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23627 h.agree (rest t A B), row23646 h.agree (rest t A B)⟩, ⟨row23722 h.agree (rest t A B), row23723 h.agree (rest t A B)⟩⟩, ⟨⟨row23820 h.agree (rest t A B), row23821 h.agree (rest t A B)⟩, ⟨row23844 h.agree (rest t A B), row23845 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23978 h.agree (rest t A B), row23979 h.agree (rest t A B)⟩, ⟨row24079 h.agree (rest t A B), row24080 h.agree (rest t A B)⟩⟩, ⟨⟨row24081 h.agree (rest t A B), row24210 h.agree (rest t A B)⟩, ⟨row24217 h.agree (rest t A B), row24219 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24220 h.agree (rest t A B), row24221 h.agree (rest t A B)⟩, ⟨row24326 h.agree (rest t A B), row24328 h.agree (rest t A B)⟩⟩, ⟨⟨row24343 h.agree (rest t A B), row24351 h.agree (rest t A B)⟩, ⟨row24462 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24463 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row24464 h.agree (rest t A B), row24544 h.agree (rest t A B)⟩, ⟨row24640 h.agree (rest t A B), row24736 h.agree (rest t A B)⟩⟩, ⟨⟨row24888 h.agree (rest t A B), row25004 h.agree (rest t A B)⟩, ⟨row25134 h.agree (rest t A B), row25268 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25404 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26379 h.agree (rest t A B)⟩, ⟨row26380 h.agree (rest t A B), row26395 h.agree (rest t A B)⟩⟩, ⟨⟨row26398 h.agree (rest t A B), row26491 h.agree (rest t A B)⟩, ⟨row26494 h.agree (rest t A B), row26496 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26497 h.agree (rest t A B), row26618 h.agree (rest t A B)⟩, ⟨row26619 h.agree (rest t A B), row26708 h.agree (rest t A B)⟩⟩, ⟨⟨row26709 h.agree (rest t A B), row26710 h.agree (rest t A B)⟩, ⟨row26865 h.agree (rest t A B), row26874 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26876 h.agree (rest t A B), row26877 h.agree (rest t A B)⟩, ⟨row26999 h.agree (rest t A B), row27018 h.agree (rest t A B)⟩⟩, ⟨⟨row27019 h.agree (rest t A B), row27148 h.agree (rest t A B)⟩, ⟨row27149 h.agree (rest t A B), row27248 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row27253 h.agree (rest t A B), row27258 h.agree (rest t A B)⟩, ⟨row27259 h.agree (rest t A B), row27376 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row27377 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c31136 h⟩, ⟨c31137 h, c31139⟩⟩⟩, ⟨⟨⟨c31143, c31152 h⟩, ⟨c31155, c31159⟩⟩, ⟨⟨c31162, c31164⟩, ⟨c31166, c31167 h⟩⟩⟩⟩, ⟨⟨⟨⟨c31168 h, c31170⟩, ⟨c31174, c31183 h⟩⟩, ⟨⟨c31186, c31190⟩, ⟨c31198 h, c31199 h⟩⟩⟩, ⟨⟨⟨c31201, c31205⟩, ⟨c31209, c31211⟩⟩, ⟨⟨c31213, c31214 h⟩, ⟨c31215, c31224⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c31225 h, c31226⟩, ⟨c31227 h, c31228⟩⟩, ⟨⟨c31229 h, c31230 h⟩, ⟨c31232, c31236⟩⟩⟩, ⟨⟨⟨c31241 h, c31243 h⟩, ⟨c31244, c31245 h⟩⟩, ⟨⟨c31255, c31257⟩, ⟨c31259, c31284 h⟩⟩⟩⟩, ⟨⟨⟨⟨c31286 h, c31296 h⟩, ⟨c31298 h, c31301 h⟩⟩, ⟨⟨c31302 h, c31303 h⟩, ⟨c31304, c31333⟩⟩⟩, ⟨⟨⟨c31337, c31341⟩, ⟨c31345, c31348 h⟩⟩, ⟨⟨c31398, c31399⟩, ⟨c31401, c31403⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c31406 h, c31407 h⟩, ⟨c31408 h, c31409⟩⟩, ⟨⟨c31410, c31412⟩, ⟨c31414, c31417 h⟩⟩⟩, ⟨⟨⟨c31418 h, c31419 h⟩, ⟨c31514, c31515⟩⟩, ⟨⟨c31517, c31519⟩, ⟨c31522 h, c31523 h⟩⟩⟩⟩, ⟨⟨⟨c31524 h, c31525⟩, ⟨c31526, c31528⟩⟩, ⟨⟨c31530, c31533 h⟩, ⟨c31534 h, c31535 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble36652
