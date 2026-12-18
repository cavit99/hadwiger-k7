import Section6Pilot.Attach106210
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch07
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106210
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106210 Attach106210 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 665 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩
  | 668 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩
  | 669 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,2,4⟩ 5
  | 670 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,2,4⟩ 6
  | 671 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩
  | 672 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 2
  | 673 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 4
  | 674 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩
  | 677 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩
  | 680 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩
  | 681 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 4
  | 682 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 5
  | 683 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,5,4⟩
  | 684 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,5,4⟩ 2
  | 685 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,5,4⟩ 6
  | 686 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩
  | 687 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 4
  | 688 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 5
  | 689 => endFull t A B {0,1,3} {2,4,6} 5 2
  | 696 => ordFull t A {0,1,3} {2,4,6} 5 4
  | 697 => ordFull t A {0,1,3} {2,4,6} 5 6
  | 707 => ordFull t A {2,4,6} {0,1,3} 5 3
  | 708 => ordFull t B {2,4,6} {0,1,3} 5 3
  | 709 => ordFull t A {0,1,3} {4,5,6} 2 4
  | 710 => endFull t A B {0,1,3} {4,5,6} 2 5
  | 717 => ordFull t A {0,1,3} {4,5,6} 2 6
  | 727 => ordFull t A {4,5,6} {0,1,3} 2 1
  | 728 => ordFull t B {4,5,6} {0,1,3} 2 1
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach106210.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach106210.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach106210.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach106210.val Selector.valuation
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

private theorem aux665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 665 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,6⟩ := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 665 (by decide)]
  rfl

private theorem aux668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 668 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,6,2,4⟩ := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 668 (by decide)]
  rfl

private theorem aux669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 669 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,2,4⟩ 5 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 669 (by decide)]
  rfl

private theorem aux670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 670 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,6,2,4⟩ 6 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 670 (by decide)]
  rfl

private theorem aux671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 671 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,6⟩ := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 671 (by decide)]
  rfl

private theorem aux672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 672 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 2 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 672 (by decide)]
  rfl

private theorem aux673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 673 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,4,5,6⟩ 4 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 673 (by decide)]
  rfl

private theorem aux674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 674 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,6,2,4⟩ := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 674 (by decide)]
  rfl

private theorem aux677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 677 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,5,4⟩ := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 677 (by decide)]
  rfl

private theorem aux680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 680 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,6⟩ := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 680 (by decide)]
  rfl

private theorem aux681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 681 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 4 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 681 (by decide)]
  rfl

private theorem aux682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 682 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,4,2,6⟩ 5 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 682 (by decide)]
  rfl

private theorem aux683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 683 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,5,4⟩ := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 683 (by decide)]
  rfl

private theorem aux684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 684 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,5,4⟩ 2 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 684 (by decide)]
  rfl

private theorem aux685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 685 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,5,4⟩ 6 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 685 (by decide)]
  rfl

private theorem aux686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 686 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,6⟩ := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 686 (by decide)]
  rfl

private theorem aux687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 687 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 4 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 687 (by decide)]
  rfl

private theorem aux688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 688 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,4,2,6⟩ 5 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 688 (by decide)]
  rfl

private theorem aux689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 689 ↔ endFull t A B {0,1,3} {2,4,6} 5 2 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 689 (by decide)]
  rfl

private theorem aux696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 696 ↔ ordFull t A {0,1,3} {2,4,6} 5 4 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 696 (by decide)]
  rfl

private theorem aux697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 697 ↔ ordFull t A {0,1,3} {2,4,6} 5 6 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 697 (by decide)]
  rfl

private theorem aux707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 707 ↔ ordFull t A {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 707 (by decide)]
  rfl

private theorem aux708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 708 ↔ ordFull t B {2,4,6} {0,1,3} 5 3 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 708 (by decide)]
  rfl

private theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ ordFull t A {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

private theorem aux710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 710 ↔ endFull t A B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 710 (by decide)]
  rfl

private theorem aux717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 717 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 717 (by decide)]
  rfl

private theorem aux727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 727 ↔ ordFull t A {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 727 (by decide)]
  rfl

private theorem aux728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 728 ↔ ordFull t B {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach106210.val Selector.valuation
  rw [Membership.selector 728 (by decide)]
  rfl

private theorem c21926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 2 → ¬ v t A B 9 → ¬ v t A B 1 → ¬ v t A B 665 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux665.mpr h3)

private theorem c21929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat false 57 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux665.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 48 → False := by
  intro p deny
  exact deny ((litPat false 47 [0, 1, 2, 0, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux665.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux665.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 665 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat false 46 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux665.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 5 → ¬ v t A B 668 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux668.mpr h3)

private theorem c21944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 668 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat false 63 [0, 1, 2, 1, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux668.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 668 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat false 28 [0, 0, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux668.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 668 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat false 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.paint ⟨5,6,2,4⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux668.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c21948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 668 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat false 56 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux668.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 668 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat false 15 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux668.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c21952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 669 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,6,2,4⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux669.mp p).1)

private theorem c21954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 670 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.armFace ⟨5,6,2,4⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux670.mp p).1)

private theorem c21956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 668 → ¬ v t A B 669 → ¬ v t A B 670 → ¬ v t A B 89 → False := by
  intro p n0 n1 nb
  rcases (aux668.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux669.mpr hp)
  · exact n1 (aux670.mpr hq)

private theorem c21957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 86 → ¬ v t A B 93 → ¬ v t A B 87 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 86 → ¬ v t A B 93 → ¬ v t A B 85 → ¬ v t A B 671 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux671.mpr h3)

private theorem c21959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 671 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.paint ⟨2,4,5,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux671.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 671 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat true 57 [0, 1, 2, 1, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux671.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 671 → ¬ v t A B 132 → False := by
  intro p deny
  exact deny ((litPat true 47 [0, 1, 2, 0, 2, 3, 4] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux671.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 671 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux671.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 671 → ¬ v t A B 131 → False := by
  intro p deny
  exact deny ((litPat true 46 [0, 1, 2, 0, 2, 3, 3] (TradeIndex.paint ⟨2,4,5,6⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux671.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c21968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 672 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨2,4,5,6⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux672.mp p).1)

private theorem c21969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 672 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 7 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 11 68) (fun q => TradeIndex.armTest ⟨2,4,5,6⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 4, 7] (by decide +kernel) (aux672.mp p).2

private theorem c21970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 673 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨2,4,5,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux673.mp p).1)

private theorem c21971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 673 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 11 80) (fun q => TradeIndex.armTest ⟨2,4,5,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 8] (by decide +kernel) (aux673.mp p).2

private theorem c21972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 671 → ¬ v t A B 672 → ¬ v t A B 673 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux671.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,4,5,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux672.mpr hp)
  · exact n1 (aux673.mpr hq)

private theorem c21973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 86 → ¬ v t A B 87 → ¬ v t A B 89 → ¬ v t A B 674 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,6,2,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 1 [0, 0, 1, 0, 1, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.face ⟨5,6,2,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,6,2,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux674.mpr h3)

private theorem c21975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 674 → ¬ v t A B 148 → False := by
  intro p deny
  exact deny ((litPat true 63 [0, 1, 2, 1, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux674.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 674 → ¬ v t A B 113 → False := by
  intro p deny
  exact deny ((litPat true 28 [0, 0, 1, 2, 3, 4, 4] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 3) (by decide) rfl (by decide +kernel)).mpr ((aux674.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c21979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 674 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat true 56 [0, 1, 2, 1, 2, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux674.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 674 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat true 15 [0, 0, 1, 2, 1, 3, 3] (TradeIndex.paint ⟨5,6,2,4⟩ {3} 2) (by decide) rfl (by decide +kernel)).mpr ((aux674.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c21988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c21989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 1 → ¬ v t A B 677 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,5,4⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux677.mpr h3)

private theorem c21990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨2,6,5,4⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux677.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c21991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat false 61 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux677.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c21992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat false 51 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux677.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c21994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.paint ⟨2,6,5,4⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux677.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c21995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux677.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c21996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 677 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat false 48 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux677.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 5 → ¬ v t A B 680 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux680.mpr h3)

private theorem c22005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 680 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat false 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨5,4,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux680.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 680 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat false 60 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux680.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 680 → ¬ v t A B 59 → False := by
  intro p deny
  exact deny ((litPat false 58 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux680.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 681 → ¬ v t A B 9 → False := by
  intro p deny
  exact deny ((litPat false 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨5,4,2,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux681.mp p).1)

private theorem c22015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 681 → ¬ v t A B 85 → ¬ v t A B 89 → ¬ v t A B 92 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 11 80) (fun q => TradeIndex.armTest ⟨5,4,2,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [85, 89, 92] (by decide +kernel) (aux681.mp p).2

private theorem c22016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 682 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat false 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,4,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux682.mp p).1)

private theorem c22017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 682 → ¬ v t A B 86 → ¬ v t A B 89 → ¬ v t A B 93 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := ps.length) h.agree checked matched outB
    (RawIndex.armRaw 11 96) (fun q => TradeIndex.armTest ⟨5,4,2,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [86, 89, 93] (by decide +kernel) (aux682.mp p).2

private theorem c22018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 680 → ¬ v t A B 681 → ¬ v t A B 682 → ¬ v t A B 89 → False := by
  intro p n0 n1 nb
  rcases (aux680.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux682.mpr hp)
  · exact n0 (aux681.mpr hq)

private theorem c22019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 88 → ¬ v t A B 90 → ¬ v t A B 91 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c22020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 88 → ¬ v t A B 90 → ¬ v t A B 85 → ¬ v t A B 683 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,5,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,5,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux683.mpr h3)

private theorem c22022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 683 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat true 61 [0, 1, 2, 1, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux683.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 683 → ¬ v t A B 136 → False := by
  intro p deny
  exact deny ((litPat true 51 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux683.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c22026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 683 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux683.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 683 → ¬ v t A B 133 → False := by
  intro p deny
  exact deny ((litPat true 48 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨2,6,5,4⟩ {1} 2) (by decide) rfl (by decide +kernel)).mpr ((aux683.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c22030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 684 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨2,6,5,4⟩ 2) (by decide) rfl (by decide +kernel)).mpr (aux684.mp p).1)

private theorem c22032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 685 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat true 2 [0, 0, 1, 0, 1, 2, 3] (TradeIndex.armFace ⟨2,6,5,4⟩ 6) (by decide) rfl (by decide +kernel)).mpr (aux685.mp p).1)

private theorem c22034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 683 → ¬ v t A B 684 → ¬ v t A B 685 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux683.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 0 [0, 0, 1, 0, 1, 2, 1] (TradeIndex.face ⟨2,6,5,4⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n0 (aux684.mpr hp)
  · exact n1 (aux685.mpr hq)

private theorem c22035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 88 → ¬ v t A B 91 → ¬ v t A B 89 → ¬ v t A B 686 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨5,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux686.mpr h3)

private theorem c22036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨5,4,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux686.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c22037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 145 → False := by
  intro p deny
  exact deny ((litPat true 60 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux686.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c22040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 88 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.paint ⟨5,4,2,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux686.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c22041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat true 58 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,6⟩ {0} 2) (by decide) rfl (by decide +kernel)).mpr ((aux686.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c22045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 687 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat true 8 [0, 0, 1, 0, 2, 3, 3] (TradeIndex.armFace ⟨5,4,2,6⟩ 4) (by decide) rfl (by decide +kernel)).mpr (aux687.mp p).1)

private theorem c22046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 687 → ¬ v t A B 1 → ¬ v t A B 5 → ¬ v t A B 8 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 11 80) (fun q => TradeIndex.armTest ⟨5,4,2,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [1, 5, 8] (by decide +kernel) (aux687.mp p).2

private theorem c22047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 688 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat true 7 [0, 0, 1, 0, 2, 3, 2] (TradeIndex.armFace ⟨5,4,2,6⟩ 5) (by decide) rfl (by decide +kernel)).mpr (aux688.mp p).1)

private theorem c22048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 688 → ¬ v t A B 2 → ¬ v t A B 5 → ¬ v t A B 9 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 11 96) (fun q => TradeIndex.armTest ⟨5,4,2,6⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [2, 5, 9] (by decide +kernel) (aux688.mp p).2

private theorem c22049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 686 → ¬ v t A B 687 → ¬ v t A B 688 → ¬ v t A B 5 → False := by
  intro p n0 n1 nb
  rcases (aux686.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat false 4 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨5,4,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux688.mpr hp)
  · exact n0 (aux687.mpr hq)

private theorem c22050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 11 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat false 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,1⟩) h (by decide) (by decide) ((litPat false 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 95 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat true 13 [0, 0, 1, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨3,5,0,1⟩) h.flip (by decide) (by decide) ((litPat true 10 [0, 0, 1, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 31 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat false 49 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((litPat false 30 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 115 → ¬ v t A B 134 → False := by
  intro p deny
  exact deny ((litPat true 49 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((litPat true 30 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c22066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,3} {2,4,6} 5 2 4 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c22067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 85 → ¬ v t A B 91 → ¬ v t A B 87 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,3} {2,4,6} 5 2 4 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 1, 2, 3] rfl (by decide +kernel))

private theorem c22068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 5 → ¬ v t A B 9 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 8 5 {0,1,3} {4,5,6} 2 5 4 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 3] rfl (by decide +kernel))

private theorem c22069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 89 → ¬ v t A B 93 → ¬ v t A B 90 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 8 5 {0,1,3} {4,5,6} 2 5 4 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 3] rfl (by decide +kernel))

private theorem c22070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 689 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := (aux689.mp p).1
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 696 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := ((aux696.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 697 → ¬ v t A B 56 → False := by
  intro p deny
  have mem := ((aux697.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth false 55 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 1 → ¬ v t A B 689 → ¬ v t A B 696 → ¬ v t A B 697 → ¬ v t A B 8 → False := by
  intro p na689 na696 na697 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {2,4,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {0,1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
    exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 106210 5 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 106210 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na689 (aux689.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 106210 5 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na696 (aux696.mpr hand)
    · exact na697 (aux697.mpr hand)

private theorem c22164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 14 → False := by
  intro p deny
  have mem := (aux707.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux707.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux707.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 707 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux707.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 1 → ¬ v t A B 707 → ¬ v t A B 56 → False := by
  intro p na707 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 55 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na707 (aux707.mpr hand)

private theorem c22173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 1 → ¬ v t A B 707 → ¬ v t A B 46 → False := by
  intro p na707 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 45 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na707 (aux707.mpr hand)

private theorem c22174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 1 → ¬ v t A B 707 → ¬ v t A B 14 → False := by
  intro p na707 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na707 (aux707.mpr hand)

private theorem c22175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := (aux708.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 92 → False := by
  intro p deny
  have mem := ((aux708.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux708.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth true 6 (by decide) [0, 0, 1, 0, 2, 3, 1] rfl {2,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 708 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux708.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth true 2 (by decide) [0, 0, 1, 0, 1, 2, 3] rfl {2,4} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 85 → ¬ v t A B 708 → ¬ v t A B 140 → False := by
  intro p na708 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 55 (by decide) [0, 1, 2, 1, 2, 3, 2] rfl {2,4,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na708 (aux708.mpr hand)

private theorem c22184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 85 → ¬ v t A B 708 → ¬ v t A B 130 → False := by
  intro p na708 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 45 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na708 (aux708.mpr hand)

private theorem c22185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 85 → ¬ v t A B 708 → ¬ v t A B 98 → False := by
  intro p na708 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,1,3} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 0 (by decide) [0, 0, 1, 0, 1, 2, 1] rfl {2,4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 13 (by decide) [0, 0, 1, 2, 1, 3, 1] rfl {2,4,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 5 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 5 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na708 (aux708.mpr hand)

private theorem c22191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 709 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux709.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 710 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := (aux710.mp p).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 717 → ¬ v t A B 24 → False := by
  intro p deny
  have mem := ((aux717.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 5 → ¬ v t A B 709 → ¬ v t A B 710 → ¬ v t A B 717 → ¬ v t A B 8 → False := by
  intro p na709 na710 na717 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106210 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 106210 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na710 (aux710.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106210 2 j ≠ true → j = 4 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na709 (aux709.mpr hand)
    · exact na717 (aux717.mpr hand)

private theorem c22280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := (aux727.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 49 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux727.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := ((aux727.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 727 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux727.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth false 5 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 5 → ¬ v t A B 727 → ¬ v t A B 60 → False := by
  intro p na727 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth false 59 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na727 (aux727.mpr hand)

private theorem c22289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 5 → ¬ v t A B 727 → ¬ v t A B 50 → False := by
  intro p na727 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 49 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na727 (aux727.mpr hand)

private theorem c22290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 5 → ¬ v t A B 727 → ¬ v t A B 24 → False := by
  intro p na727 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na727 (aux727.mpr hand)

private theorem c22291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := (aux728.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 49 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 93 → False := by
  intro p deny
  have mem := ((aux728.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 92 → False := by
  intro p deny
  have mem := ((aux728.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth true 7 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 728 → ¬ v t A B 90 → False := by
  intro p deny
  have mem := ((aux728.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth true 5 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 89 → ¬ v t A B 728 → ¬ v t A B 144 → False := by
  intro p na728 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 59 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na728 (aux728.mpr hand)

private theorem c22300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 89 → ¬ v t A B 728 → ¬ v t A B 134 → False := by
  intro p na728 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 49 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na728 (aux728.mpr hand)

private theorem c22301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 106210) : v t A B 89 → ¬ v t A B 728 → ¬ v t A B 108 → False := by
  intro p na728 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 23 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 106210 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106210 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na728 (aux728.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106210 i j = true) : False := by
  have agree : Realizes G t 106210 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106210 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R106210.unsat (v t A B) (show R106210.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 13 (by decide)⟩, ⟨no 15 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 28 (by decide), no 30 (by decide)⟩, ⟨no 35 (by decide), no 39 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 45 (by decide), no 46 (by decide)⟩, ⟨no 47 (by decide), no 48 (by decide)⟩⟩, ⟨⟨no 49 (by decide), no 51 (by decide)⟩, ⟨no 55 (by decide), no 56 (by decide)⟩⟩⟩, ⟨⟨⟨no 57 (by decide), no 58 (by decide)⟩, ⟨no 59 (by decide), no 60 (by decide)⟩⟩, ⟨⟨no 61 (by decide), no 62 (by decide)⟩, ⟨no 63 (by decide), row400 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row401 h.agree (rest t A B), row402 h.agree (rest t A B)⟩, ⟨row403 h.agree (rest t A B), row405 h.agree (rest t A B)⟩⟩, ⟨⟨row411 h.agree (rest t A B), row414 h.agree (rest t A B)⟩, ⟨row415 h.agree (rest t A B), row484 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row485 h.agree (rest t A B), row536 h.agree (rest t A B)⟩, ⟨row539 h.agree (rest t A B), row541 h.agree (rest t A B)⟩⟩, ⟨⟨row542 h.agree (rest t A B), row543 h.agree (rest t A B)⟩, ⟨row549 h.agree (rest t A B), row567 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row664 h.agree (rest t A B), row682 h.agree (rest t A B)⟩, ⟨row683 h.agree (rest t A B), row763 h.agree (rest t A B)⟩⟩, ⟨⟨row766 h.agree (rest t A B), row767 h.agree (rest t A B)⟩, ⟨row771 h.agree (rest t A B), row806 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row807 h.agree (rest t A B), row866 h.agree (rest t A B)⟩, ⟨row867 h.agree (rest t A B), row868 h.agree (rest t A B)⟩⟩, ⟨⟨row869 h.agree (rest t A B), row871 h.agree (rest t A B)⟩, ⟨row898 h.agree (rest t A B), row899 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row940 h.agree (rest t A B), row941 h.agree (rest t A B)⟩, ⟨row942 h.agree (rest t A B), row943 h.agree (rest t A B)⟩⟩, ⟨⟨row952 h.agree (rest t A B), row1024 h.agree (rest t A B)⟩, ⟨row1025 h.agree (rest t A B), row1040 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1041 h.agree (rest t A B), row1088 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1089 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1091 h.agree (rest t A B)⟩⟩, ⟨⟨row1112 h.agree (rest t A B), row1113 h.agree (rest t A B)⟩, ⟨row1169 h.agree (rest t A B), row1170 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1171 h.agree (rest t A B), row1247 h.agree (rest t A B)⟩, ⟨row1248 h.agree (rest t A B), row1249 h.agree (rest t A B)⟩⟩, ⟨⟨row1321 h.agree (rest t A B), row1330 h.agree (rest t A B)⟩, ⟨row1331 h.agree (rest t A B), row1434 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1435 h.agree (rest t A B), row1439 h.agree (rest t A B)⟩, ⟨row1441 h.agree (rest t A B), row1455 h.agree (rest t A B)⟩⟩, ⟨⟨row1545 h.agree (rest t A B), row1567 h.agree (rest t A B)⟩, ⟨row1568 h.agree (rest t A B), row1612 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1615 h.agree (rest t A B), row1617 h.agree (rest t A B)⟩, ⟨row1625 h.agree (rest t A B), row1635 h.agree (rest t A B)⟩⟩, ⟨⟨row1637 h.agree (rest t A B), row1737 h.agree (rest t A B)⟩, ⟨row1742 h.agree (rest t A B), row1743 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1757 h.agree (rest t A B), row1792 h.agree (rest t A B)⟩, ⟨row1832 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1833 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2556 h.agree (rest t A B), row2557 h.agree (rest t A B)⟩, ⟨row2618 h.agree (rest t A B), row2628 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2630 h.agree (rest t A B), row2631 h.agree (rest t A B)⟩, ⟨row2705 h.agree (rest t A B), row2712 h.agree (rest t A B)⟩⟩, ⟨⟨row2713 h.agree (rest t A B), row2714 h.agree (rest t A B)⟩, ⟨row2715 h.agree (rest t A B), row2749 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2752 h.agree (rest t A B), row2753 h.agree (rest t A B)⟩, ⟨row2802 h.agree (rest t A B), row2804 h.agree (rest t A B)⟩⟩, ⟨⟨row2805 h.agree (rest t A B), row2821 h.agree (rest t A B)⟩, ⟨row2824 h.agree (rest t A B), row2825 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2880 h.agree (rest t A B), row2881 h.agree (rest t A B)⟩, ⟨row2882 h.agree (rest t A B), row2883 h.agree (rest t A B)⟩⟩, ⟨⟨row2884 h.agree (rest t A B), row2958 h.agree (rest t A B)⟩, ⟨row2961 h.agree (rest t A B), row2964 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2965 h.agree (rest t A B), row2972 h.agree (rest t A B)⟩, ⟨row2985 h.agree (rest t A B), row3086 h.agree (rest t A B)⟩⟩, ⟨⟨row3087 h.agree (rest t A B), row3090 h.agree (rest t A B)⟩, ⟨row3091 h.agree (rest t A B), row3113 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3184 h.agree (rest t A B), row3185 h.agree (rest t A B)⟩, ⟨row3186 h.agree (rest t A B), row3187 h.agree (rest t A B)⟩⟩, ⟨⟨row3195 h.agree (rest t A B), row3264 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3265 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3266 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3267 h.agree (rest t A B), row3330 h.agree (rest t A B)⟩, ⟨row3331 h.agree (rest t A B), row3416 h.agree (rest t A B)⟩⟩, ⟨⟨row3417 h.agree (rest t A B), row3496 h.agree (rest t A B)⟩, ⟨row3497 h.agree (rest t A B), row3570 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3571 h.agree (rest t A B), row3638 h.agree (rest t A B)⟩, ⟨row3661 h.agree (rest t A B), row3750 h.agree (rest t A B)⟩⟩, ⟨⟨row3751 h.agree (rest t A B), row3755 h.agree (rest t A B)⟩, ⟨row3856 h.agree (rest t A B), row3857 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3928 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3929 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3930 h.agree (rest t A B), row3931 h.agree (rest t A B)⟩⟩, ⟨⟨row3933 h.agree (rest t A B), row3936 h.agree (rest t A B)⟩, ⟨row3952 h.agree (rest t A B), row4010 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4020 h.agree (rest t A B), row4021 h.agree (rest t A B)⟩, ⟨row4042 h.agree (rest t A B), row4096 h.agree (rest t A B)⟩⟩, ⟨⟨row4097 h.agree (rest t A B), row4172 h.agree (rest t A B)⟩, ⟨row4173 h.agree (rest t A B), row4188 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4191 h.agree (rest t A B), row4256 h.agree (rest t A B)⟩, ⟨row4257 h.agree (rest t A B), row4262 h.agree (rest t A B)⟩⟩, ⟨⟨row4265 h.agree (rest t A B), row4268 h.agree (rest t A B)⟩, ⟨row4272 h.agree (rest t A B), row4386 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4387 h.agree (rest t A B), row4396 h.agree (rest t A B)⟩, ⟨row4474 h.agree (rest t A B), row4502 h.agree (rest t A B)⟩⟩, ⟨⟨row4503 h.agree (rest t A B), row4586 h.agree (rest t A B)⟩, ⟨row4587 h.agree (rest t A B), row4604 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4648 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4649 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4650 h.agree (rest t A B), row4651 h.agree (rest t A B)⟩⟩, ⟨⟨row4712 h.agree (rest t A B), row4713 h.agree (rest t A B)⟩, ⟨row4715 h.agree (rest t A B), row4723 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4725 h.agree (rest t A B), row4786 h.agree (rest t A B)⟩, ⟨row4787 h.agree (rest t A B), row4790 h.agree (rest t A B)⟩⟩, ⟨⟨row4791 h.agree (rest t A B), row4872 h.agree (rest t A B)⟩, ⟨row4873 h.agree (rest t A B), row4874 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4875 h.agree (rest t A B), row4942 h.agree (rest t A B)⟩, ⟨row4943 h.agree (rest t A B), row4945 h.agree (rest t A B)⟩⟩, ⟨⟨row4947 h.agree (rest t A B), row4950 h.agree (rest t A B)⟩, ⟨row4951 h.agree (rest t A B), row4956 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4957 h.agree (rest t A B), row5020 h.agree (rest t A B)⟩, ⟨row5021 h.agree (rest t A B), row5025 h.agree (rest t A B)⟩⟩, ⟨⟨row5029 h.agree (rest t A B), row5033 h.agree (rest t A B)⟩, ⟨row5045 h.agree (rest t A B), row5118 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5123 h.agree (rest t A B), row5132 h.agree (rest t A B)⟩, ⟨row5133 h.agree (rest t A B), row5240 h.agree (rest t A B)⟩⟩, ⟨⟨row5242 h.agree (rest t A B), row5243 h.agree (rest t A B)⟩, ⟨row5316 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5317 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row5318 h.agree (rest t A B), row5319 h.agree (rest t A B)⟩, ⟨row5389 h.agree (rest t A B), row5399 h.agree (rest t A B)⟩⟩, ⟨⟨row5400 h.agree (rest t A B), row5401 h.agree (rest t A B)⟩, ⟨row5417 h.agree (rest t A B), row5492 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5493 h.agree (rest t A B), row5495 h.agree (rest t A B)⟩, ⟨row5501 h.agree (rest t A B), row5503 h.agree (rest t A B)⟩⟩, ⟨⟨row5577 h.agree (rest t A B), row5583 h.agree (rest t A B)⟩, ⟨row5604 h.agree (rest t A B), row5605 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5659 h.agree (rest t A B), row5681 h.agree (rest t A B)⟩, ⟨row5682 h.agree (rest t A B), row5683 h.agree (rest t A B)⟩⟩, ⟨⟨row5745 h.agree (rest t A B), row5766 h.agree (rest t A B)⟩, ⟨row5767 h.agree (rest t A B), row5822 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5823 h.agree (rest t A B), row5825 h.agree (rest t A B)⟩, ⟨row5827 h.agree (rest t A B), row5831 h.agree (rest t A B)⟩⟩, ⟨⟨row5967 h.agree (rest t A B), row5971 h.agree (rest t A B)⟩, ⟨row5978 h.agree (rest t A B), row5979 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6054 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6055 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6056 h.agree (rest t A B), row6060 h.agree (rest t A B)⟩⟩, ⟨⟨row6061 h.agree (rest t A B), row6134 h.agree (rest t A B)⟩, ⟨row6136 h.agree (rest t A B), row6137 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6204 h.agree (rest t A B), row6205 h.agree (rest t A B)⟩, ⟨row6290 h.agree (rest t A B), row6291 h.agree (rest t A B)⟩⟩, ⟨⟨row6301 h.agree (rest t A B), row6378 h.agree (rest t A B)⟩, ⟨row6394 h.agree (rest t A B), row6395 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6468 h.agree (rest t A B), row6470 h.agree (rest t A B)⟩, ⟨row6471 h.agree (rest t A B), row6536 h.agree (rest t A B)⟩⟩, ⟨⟨row6537 h.agree (rest t A B), row6548 h.agree (rest t A B)⟩, ⟨row6549 h.agree (rest t A B), row6562 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6658 h.agree (rest t A B), row6661 h.agree (rest t A B)⟩, ⟨row6681 h.agree (rest t A B), row6764 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6765 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6766 h.agree (rest t A B)⟩, ⟨row6776 h.agree (rest t A B), row6842 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6938 h.agree (rest t A B), row7028 h.agree (rest t A B)⟩, ⟨row7112 h.agree (rest t A B), row7114 h.agree (rest t A B)⟩⟩, ⟨⟨row7196 h.agree (rest t A B), row7204 h.agree (rest t A B)⟩, ⟨row7288 h.agree (rest t A B), row7438 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7524 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7526 h.agree (rest t A B)⟩, ⟨row7527 h.agree (rest t A B), row7584 h.agree (rest t A B)⟩⟩, ⟨⟨row7585 h.agree (rest t A B), row7588 h.agree (rest t A B)⟩, ⟨row7596 h.agree (rest t A B), row7668 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7669 h.agree (rest t A B), row7742 h.agree (rest t A B)⟩, ⟨row7743 h.agree (rest t A B), row7818 h.agree (rest t A B)⟩⟩, ⟨⟨row7819 h.agree (rest t A B), row7888 h.agree (rest t A B)⟩, ⟨row7889 h.agree (rest t A B), row7916 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7972 h.agree (rest t A B), row7973 h.agree (rest t A B)⟩, ⟨row8112 h.agree (rest t A B), row8113 h.agree (rest t A B)⟩⟩, ⟨⟨row8200 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8201 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8204 h.agree (rest t A B), row8206 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8207 h.agree (rest t A B), row8270 h.agree (rest t A B)⟩, ⟨row8271 h.agree (rest t A B), row8275 h.agree (rest t A B)⟩⟩, ⟨⟨row8291 h.agree (rest t A B), row8380 h.agree (rest t A B)⟩, ⟨row8381 h.agree (rest t A B), row8452 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8453 h.agree (rest t A B), row8454 h.agree (rest t A B)⟩, ⟨row8526 h.agree (rest t A B), row8528 h.agree (rest t A B)⟩⟩, ⟨⟨row8529 h.agree (rest t A B), row8602 h.agree (rest t A B)⟩, ⟨row8603 h.agree (rest t A B), row8613 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8615 h.agree (rest t A B), row8706 h.agree (rest t A B)⟩, ⟨row8707 h.agree (rest t A B), row8708 h.agree (rest t A B)⟩⟩, ⟨⟨row8709 h.agree (rest t A B), row8711 h.agree (rest t A B)⟩, ⟨row8715 h.agree (rest t A B), row8790 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8791 h.agree (rest t A B), row8802 h.agree (rest t A B)⟩, ⟨row8803 h.agree (rest t A B), row8886 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row8887 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8892 h.agree (rest t A B)⟩, ⟨row8893 h.agree (rest t A B), row8964 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8965 h.agree (rest t A B), row9042 h.agree (rest t A B)⟩, ⟨row9045 h.agree (rest t A B), row9124 h.agree (rest t A B)⟩⟩, ⟨⟨row9125 h.agree (rest t A B), row9219 h.agree (rest t A B)⟩, ⟨row9225 h.agree (rest t A B), row9228 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9341 h.agree (rest t A B), row9364 h.agree (rest t A B)⟩, ⟨row9365 h.agree (rest t A B), row9406 h.agree (rest t A B)⟩⟩, ⟨⟨row9419 h.agree (rest t A B), row9529 h.agree (rest t A B)⟩, ⟨row9537 h.agree (rest t A B), row9574 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row9575 h.agree (rest t A B), row9628 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9629 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10344 h.agree (rest t A B)⟩⟩, ⟨⟨row10345 h.agree (rest t A B), row10418 h.agree (rest t A B)⟩, ⟨row10420 h.agree (rest t A B), row10421 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10494 h.agree (rest t A B), row10495 h.agree (rest t A B)⟩, ⟨row10496 h.agree (rest t A B), row10497 h.agree (rest t A B)⟩⟩, ⟨⟨row10512 h.agree (rest t A B), row10513 h.agree (rest t A B)⟩, ⟨row10580 h.agree (rest t A B), row10581 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10590 h.agree (rest t A B), row10591 h.agree (rest t A B)⟩, ⟨row10652 h.agree (rest t A B), row10653 h.agree (rest t A B)⟩⟩, ⟨⟨row10654 h.agree (rest t A B), row10659 h.agree (rest t A B)⟩, ⟨row10660 h.agree (rest t A B), row10724 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10727 h.agree (rest t A B), row10733 h.agree (rest t A B)⟩, ⟨row10843 h.agree (rest t A B), row10846 h.agree (rest t A B)⟩⟩, ⟨⟨row10902 h.agree (rest t A B), row10903 h.agree (rest t A B)⟩, ⟨row10948 h.agree (rest t A B), row10950 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10951 h.agree (rest t A B), row11034 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11035 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11037 h.agree (rest t A B)⟩⟩, ⟨⟨row11101 h.agree (rest t A B), row11165 h.agree (rest t A B)⟩, ⟨row11249 h.agree (rest t A B), row11315 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11391 h.agree (rest t A B), row11495 h.agree (rest t A B)⟩, ⟨row11605 h.agree (rest t A B), row11683 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12392 h.agree (rest t A B), row12393 h.agree (rest t A B)⟩, ⟨row12408 h.agree (rest t A B), row12409 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12476 h.agree (rest t A B), row12477 h.agree (rest t A B)⟩, ⟨row12484 h.agree (rest t A B), row12485 h.agree (rest t A B)⟩⟩, ⟨⟨row12542 h.agree (rest t A B), row12543 h.agree (rest t A B)⟩, ⟨row12636 h.agree (rest t A B), row12637 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12638 h.agree (rest t A B), row12639 h.agree (rest t A B)⟩, ⟨row12717 h.agree (rest t A B), row12732 h.agree (rest t A B)⟩⟩, ⟨⟨row12733 h.agree (rest t A B), row12805 h.agree (rest t A B)⟩, ⟨row12806 h.agree (rest t A B), row12807 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12898 h.agree (rest t A B), row12899 h.agree (rest t A B)⟩, ⟨row12904 h.agree (rest t A B), row12906 h.agree (rest t A B)⟩⟩, ⟨⟨row12907 h.agree (rest t A B), row12992 h.agree (rest t A B)⟩, ⟨row12995 h.agree (rest t A B), row13000 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13001 h.agree (rest t A B), row13013 h.agree (rest t A B)⟩, ⟨row13114 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13115 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13124 h.agree (rest t A B), row13125 h.agree (rest t A B)⟩, ⟨row13194 h.agree (rest t A B), row13195 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13244 h.agree (rest t A B), row13245 h.agree (rest t A B)⟩, ⟨row13338 h.agree (rest t A B), row13339 h.agree (rest t A B)⟩⟩, ⟨⟨row13340 h.agree (rest t A B), row13426 h.agree (rest t A B)⟩, ⟨row13427 h.agree (rest t A B), row13508 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13509 h.agree (rest t A B), row13580 h.agree (rest t A B)⟩, ⟨row13588 h.agree (rest t A B), row13593 h.agree (rest t A B)⟩⟩, ⟨⟨row13607 h.agree (rest t A B), row13680 h.agree (rest t A B)⟩, ⟨row13703 h.agree (rest t A B), row13715 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13792 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13793 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row15110 h.agree (rest t A B), row15112 h.agree (rest t A B)⟩⟩, ⟨⟨row15176 h.agree (rest t A B), row15290 h.agree (rest t A B)⟩, ⟨row15362 h.agree (rest t A B), row15364 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15448 h.agree (rest t A B), row15520 h.agree (rest t A B)⟩, ⟨row15536 h.agree (rest t A B), row15538 h.agree (rest t A B)⟩⟩, ⟨⟨row15616 h.agree (rest t A B), row15622 h.agree (rest t A B)⟩, ⟨row15690 h.agree (rest t A B), row15760 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row15766 h.agree (rest t A B), row15767 h.agree (rest t A B)⟩, ⟨row15768 h.agree (rest t A B), row15770 h.agree (rest t A B)⟩⟩, ⟨⟨row15820 h.agree (rest t A B), row15821 h.agree (rest t A B)⟩, ⟨row15830 h.agree (rest t A B), row15831 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15848 h.agree (rest t A B), row15849 h.agree (rest t A B)⟩, ⟨row15914 h.agree (rest t A B), row15915 h.agree (rest t A B)⟩⟩, ⟨⟨row15917 h.agree (rest t A B), row15920 h.agree (rest t A B)⟩, ⟨row15922 h.agree (rest t A B), row15996 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row15997 h.agree (rest t A B), row16010 h.agree (rest t A B)⟩, ⟨row16011 h.agree (rest t A B), row16032 h.agree (rest t A B)⟩⟩, ⟨⟨row16080 h.agree (rest t A B), row16081 h.agree (rest t A B)⟩, ⟨row16082 h.agree (rest t A B), row16085 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16086 h.agree (rest t A B), row16087 h.agree (rest t A B)⟩, ⟨row16170 h.agree (rest t A B), row16171 h.agree (rest t A B)⟩⟩, ⟨⟨row16184 h.agree (rest t A B), row16185 h.agree (rest t A B)⟩, ⟨row16260 h.agree (rest t A B), row16261 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16263 h.agree (rest t A B), row16266 h.agree (rest t A B)⟩, ⟨row16269 h.agree (rest t A B), row16270 h.agree (rest t A B)⟩⟩, ⟨⟨row16273 h.agree (rest t A B), row16274 h.agree (rest t A B)⟩, ⟨row16278 h.agree (rest t A B), row16396 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16397 h.agree (rest t A B), row16408 h.agree (rest t A B)⟩, ⟨row16409 h.agree (rest t A B), row16472 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row16473 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16474 h.agree (rest t A B)⟩, ⟨row16475 h.agree (rest t A B), row16542 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16543 h.agree (rest t A B), row16546 h.agree (rest t A B)⟩, ⟨row16604 h.agree (rest t A B), row16605 h.agree (rest t A B)⟩⟩, ⟨⟨row16698 h.agree (rest t A B), row16699 h.agree (rest t A B)⟩, ⟨row16700 h.agree (rest t A B), row16774 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16775 h.agree (rest t A B), row16862 h.agree (rest t A B)⟩, ⟨row16869 h.agree (rest t A B), row16942 h.agree (rest t A B)⟩⟩, ⟨⟨row16952 h.agree (rest t A B), row16955 h.agree (rest t A B)⟩, ⟨row16968 h.agree (rest t A B), row17056 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17079 h.agree (rest t A B), row17146 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17147 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17148 h.agree (rest t A B)⟩⟩, ⟨⟨row17164 h.agree (rest t A B), row17165 h.agree (rest t A B)⟩, ⟨row17224 h.agree (rest t A B), row17225 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17226 h.agree (rest t A B), row17296 h.agree (rest t A B)⟩, ⟨row17297 h.agree (rest t A B), row17298 h.agree (rest t A B)⟩⟩, ⟨⟨row17384 h.agree (rest t A B), row17385 h.agree (rest t A B)⟩, ⟨row17398 h.agree (rest t A B), row17474 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row17475 h.agree (rest t A B), row17566 h.agree (rest t A B)⟩, ⟨row17592 h.agree (rest t A B), row17593 h.agree (rest t A B)⟩⟩, ⟨⟨row17658 h.agree (rest t A B), row17659 h.agree (rest t A B)⟩, ⟨row17770 h.agree (rest t A B), row17771 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17792 h.agree (rest t A B), row17878 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row17879 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17884 h.agree (rest t A B)⟩⟩, ⟨⟨row17885 h.agree (rest t A B), row17938 h.agree (rest t A B)⟩, ⟨row17939 h.agree (rest t A B), row17941 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18006 h.agree (rest t A B), row18007 h.agree (rest t A B)⟩, ⟨row18074 h.agree (rest t A B), row18075 h.agree (rest t A B)⟩⟩, ⟨⟨row18087 h.agree (rest t A B), row18160 h.agree (rest t A B)⟩, ⟨row18163 h.agree (rest t A B), row18173 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18232 h.agree (rest t A B), row18233 h.agree (rest t A B)⟩, ⟨row18316 h.agree (rest t A B), row18325 h.agree (rest t A B)⟩⟩, ⟨⟨row18349 h.agree (rest t A B), row18444 h.agree (rest t A B)⟩, ⟨row18445 h.agree (rest t A B), row18532 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18533 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18536 h.agree (rest t A B)⟩, ⟨row18537 h.agree (rest t A B), row18538 h.agree (rest t A B)⟩⟩, ⟨⟨row18539 h.agree (rest t A B), row18602 h.agree (rest t A B)⟩, ⟨row18603 h.agree (rest t A B), row18607 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18619 h.agree (rest t A B), row18621 h.agree (rest t A B)⟩, ⟨row18625 h.agree (rest t A B), row18633 h.agree (rest t A B)⟩⟩, ⟨⟨row18688 h.agree (rest t A B), row18689 h.agree (rest t A B)⟩, ⟨row18690 h.agree (rest t A B), row18691 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18764 h.agree (rest t A B), row18765 h.agree (rest t A B)⟩, ⟨row18771 h.agree (rest t A B), row18777 h.agree (rest t A B)⟩⟩, ⟨⟨row18858 h.agree (rest t A B), row18859 h.agree (rest t A B)⟩, ⟨row18930 h.agree (rest t A B), row18931 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18932 h.agree (rest t A B), row18933 h.agree (rest t A B)⟩, ⟨row19016 h.agree (rest t A B), row19019 h.agree (rest t A B)⟩⟩, ⟨⟨row19022 h.agree (rest t A B), row19023 h.agree (rest t A B)⟩, ⟨row19024 h.agree (rest t A B), row19025 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row19027 h.agree (rest t A B), row19030 h.agree (rest t A B)⟩, ⟨row19031 h.agree (rest t A B), row19086 h.agree (rest t A B)⟩⟩, ⟨⟨row19087 h.agree (rest t A B), row19090 h.agree (rest t A B)⟩, ⟨row19091 h.agree (rest t A B), row19108 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19109 h.agree (rest t A B), row19192 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row19193 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19205 h.agree (rest t A B)⟩⟩, ⟨⟨row19207 h.agree (rest t A B), row19285 h.agree (rest t A B)⟩, ⟨row19347 h.agree (rest t A B), row19361 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19421 h.agree (rest t A B), row19423 h.agree (rest t A B)⟩, ⟨row19529 h.agree (rest t A B), row19629 h.agree (rest t A B)⟩⟩, ⟨⟨row19633 h.agree (rest t A B), row19637 h.agree (rest t A B)⟩, ⟨row19733 h.agree (rest t A B), row19735 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19809 h.agree (rest t A B), row19819 h.agree (rest t A B)⟩, ⟨row19821 h.agree (rest t A B), row19829 h.agree (rest t A B)⟩⟩, ⟨⟨row19929 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19930 h.agree (rest t A B)⟩, ⟨row19931 h.agree (rest t A B), row19998 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19999 h.agree (rest t A B), row20060 h.agree (rest t A B)⟩, ⟨row20061 h.agree (rest t A B), row20124 h.agree (rest t A B)⟩⟩, ⟨⟨row20125 h.agree (rest t A B), row20222 h.agree (rest t A B)⟩, ⟨row20223 h.agree (rest t A B), row20302 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20309 h.agree (rest t A B), row20382 h.agree (rest t A B)⟩, ⟨row20398 h.agree (rest t A B), row20400 h.agree (rest t A B)⟩⟩, ⟨⟨row20401 h.agree (rest t A B), row20472 h.agree (rest t A B)⟩, ⟨row20497 h.agree (rest t A B), row20594 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row20595 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20596 h.agree (rest t A B)⟩, ⟨row20694 h.agree (rest t A B), row20696 h.agree (rest t A B)⟩⟩, ⟨⟨row20748 h.agree (rest t A B), row20836 h.agree (rest t A B)⟩, ⟨row20838 h.agree (rest t A B), row20932 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21012 h.agree (rest t A B), row21096 h.agree (rest t A B)⟩, ⟨row21178 h.agree (rest t A B), row21260 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row21278 h.agree (rest t A B), row21279 h.agree (rest t A B)⟩, ⟨row21346 h.agree (rest t A B), row21362 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row21363 h.agree (rest t A B), row21434 h.agree (rest t A B)⟩, ⟨row21435 h.agree (rest t A B), row21488 h.agree (rest t A B)⟩⟩, ⟨⟨row21489 h.agree (rest t A B), row21490 h.agree (rest t A B)⟩, ⟨row21582 h.agree (rest t A B), row21583 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21664 h.agree (rest t A B), row21671 h.agree (rest t A B)⟩, ⟨row21673 h.agree (rest t A B), row21677 h.agree (rest t A B)⟩⟩, ⟨⟨row21748 h.agree (rest t A B), row21749 h.agree (rest t A B)⟩, ⟨row21750 h.agree (rest t A B), row21751 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21818 h.agree (rest t A B), row21839 h.agree (rest t A B)⟩, ⟨row21841 h.agree (rest t A B), row21851 h.agree (rest t A B)⟩⟩, ⟨⟨row21924 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21925 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c21926 h, c21927 h⟩⟩⟩, ⟨⟨⟨c21929, c21930⟩, ⟨c21933, c21934⟩⟩, ⟨⟨c21942 h, c21944⟩, ⟨c21946, c21947⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c21948, c21950⟩, ⟨c21952, c21954⟩⟩, ⟨⟨c21956, c21957 h⟩, ⟨c21958 h, c21959⟩⟩⟩, ⟨⟨⟨c21960, c21961⟩, ⟨c21964, c21965⟩⟩, ⟨⟨c21968, c21969 h⟩, ⟨c21970, c21971 h⟩⟩⟩⟩, ⟨⟨⟨⟨c21972, c21973 h⟩, ⟨c21975, c21977⟩⟩, ⟨⟨c21979, c21981⟩, ⟨c21988 h, c21989 h⟩⟩⟩, ⟨⟨⟨c21990, c21991⟩, ⟨c21992, c21994⟩⟩, ⟨⟨c21995, c21996⟩, ⟨c22004 h, c22005⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c22006, c22010⟩, ⟨c22014, c22015 h⟩⟩, ⟨⟨c22016, c22017 h⟩, ⟨c22018, c22019 h⟩⟩⟩, ⟨⟨⟨c22020 h, c22022⟩, ⟨c22023, c22026⟩⟩, ⟨⟨c22027, c22030⟩, ⟨c22032, c22034⟩⟩⟩⟩, ⟨⟨⟨⟨c22035 h, c22036⟩, ⟨c22037, c22040⟩⟩, ⟨⟨c22041, c22045⟩, ⟨c22046 h, c22047⟩⟩⟩, ⟨⟨⟨c22048 h, c22049⟩, ⟨c22050 h, c22052 h⟩⟩, ⟨⟨c22062 h, c22064 h⟩, ⟨c22066 h, c22067 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c22068 h, c22069 h⟩, ⟨c22070, c22099⟩⟩, ⟨⟨c22107, c22114 h⟩, ⟨c22164, c22165⟩⟩⟩, ⟨⟨⟨c22167, c22169⟩, ⟨c22172 h, c22173 h⟩⟩, ⟨⟨c22174 h, c22175⟩, ⟨c22176, c22178⟩⟩⟩⟩, ⟨⟨⟨⟨c22180, c22183 h⟩, ⟨c22184 h, c22185 h⟩⟩, ⟨⟨c22191, c22194⟩, ⟨c22227, c22231 h⟩⟩⟩, ⟨⟨⟨c22280, c22281⟩, ⟨c22283, c22285⟩⟩, ⟨⟨c22288 h, c22289 h⟩, ⟨c22290 h, c22291⟩⟩⟩⟩⟩⟩, ⟨⟨⟨c22292, c22294⟩, ⟨c22296, c22299 h⟩⟩, ⟨c22300 h, c22301 h⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106210
