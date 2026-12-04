module

public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section3c

/-! The rerouting at a trivalent junction in KNTWlarge Theorem 10.1. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09

private theorem eq_of_mem_inter_singleton {V : Type} {X Y : Set V} {z w : V}
    (h : X ∩ Y = {w}) (hzX : z ∈ X) (hzY : z ∈ Y) : z = w :=
  mem_singleton_iff.mp (h ▸ (show z ∈ X ∩ Y from ⟨hzX, hzY⟩))

/-- Shortcut the first two arms at `x` and `y`, moving the junction from
`w` to `y`. The first arm's entire prefix from `w` to `x` is removed. -/
theorem reroute_trivalent_junction_removes_prefix {V E : Type}
    {G A B C Q : Graph V E} {w a b c x y : V}
    (hA : IsGraphPathWithEnds G A w a) (hB : IsGraphPathWithEnds G B w b)
    (hC : IsGraphPathWithEnds G C w c)
    (hab : V(A) ∩ V(B) = {w}) (hac : V(A) ∩ V(C) = {w}) (hbc : V(B) ∩ V(C) = {w})
    (hx : x ∈ V(A)) (hy : y ∈ V(B)) (hxw : x ≠ w) (hyw : y ≠ w)
    (hQ : IsGraphPathWithEnds G Q x y)
    (hQint : V(Q) ∩ (V(A) ∪ V(B) ∪ V(C)) ⊆ {x, y}) :
    ∃ A' B' C',
      IsGraphPathWithEnds G A' y a ∧ IsGraphPathWithEnds G B' y b ∧
      IsGraphPathWithEnds G C' y c ∧
      V(A') ∩ V(B') = {y} ∧ V(A') ∩ V(C') = {y} ∧ V(B') ∩ V(C') = {y} ∧
      V(A') ∪ V(B') ∪ V(C') ⊆ V(A) ∪ V(B) ∪ V(C) ∪ V(Q) ∧
      E(A') ∪ E(B') ∪ E(C') ⊆ E(A) ∪ E(B) ∪ E(C) ∪ E(Q) ∧
      ∃ I, IsGraphPathWithEnds A I w x ∧ Disjoint E(I) (E(A') ∪ E(B') ∪ E(C')) := by
  obtain ⟨I, A₁, hIA, h₁A, hI, h₁, _, hI₁, hIe⟩ := hA.exists_split_at hx
  obtain ⟨J, B₁, hJB, h₁B, hJ, h₂, _, hJ₂, _⟩ := hB.exists_split_at hy
  have hAx : x ∉ V(B) := fun h => hxw (eq_of_mem_inter_singleton hab hx h)
  have hAy : y ∉ V(A) := fun h => hyw (eq_of_mem_inter_singleton hab h hy)
  have hCx : x ∉ V(C) := fun h => hxw (eq_of_mem_inter_singleton hac hx h)
  have hCy : y ∉ V(C) := fun h => hyw (eq_of_mem_inter_singleton hbc hy h)
  have hwA₁ : w ∉ V(A₁) := fun h => hxw.symm (eq_of_mem_inter_singleton hI₁ hI.left_mem h)
  have hwB₁ : w ∉ V(B₁) := fun h => hyw.symm (eq_of_mem_inter_singleton hJ₂ hJ.left_mem h)
  have hd₁B : Disjoint V(A₁) V(B) := Set.disjoint_left.mpr fun z h₁ h₂ =>
    hwA₁ (eq_of_mem_inter_singleton hab (h₁A.vertexSet_mono h₁) h₂ ▸ h₁)
  have hd₁C : Disjoint V(A₁) V(C) := Set.disjoint_left.mpr fun z h₁ h₂ =>
    hwA₁ (eq_of_mem_inter_singleton hac (h₁A.vertexSet_mono h₁) h₂ ▸ h₁)
  have hd₂C : Disjoint V(B₁) V(C) := Set.disjoint_left.mpr fun z h₁ h₂ =>
    hwB₁ (eq_of_mem_inter_singleton hbc (h₁B.vertexSet_mono h₁) h₂ ▸ h₁)
  have hQA : V(Q) ∩ V(A) ⊆ {x} := by
    rintro z ⟨hzQ, hzA⟩
    rcases hQint ⟨hzQ, Or.inl (Or.inl hzA)⟩ with rfl | rfl
    · rfl
    · exact (hAy hzA).elim
  have hQB : V(Q) ∩ V(B) ⊆ {y} := by
    rintro z ⟨hzQ, hzB⟩
    rcases hQint ⟨hzQ, Or.inl (Or.inr hzB)⟩ with rfl | rfl
    · exact (hAx hzB).elim
    · rfl
  have hQC : Disjoint V(Q) V(C) := by
    refine Set.disjoint_left.mpr (fun z hzQ hzC => ?_)
    rcases hQint ⟨hzQ, Or.inr hzC⟩ with rfl | rfl
    · exact hCx hzC
    · exact hCy hzC
  let A' := subgraphUnion G Q A₁
  let C' := subgraphUnion G J C
  have hQA₁ : V(Q) ∩ V(A₁) = {x} :=
    subset_antisymm ((inter_subset_inter_right _ h₁A.vertexSet_mono).trans hQA)
      (singleton_subset_iff.mpr ⟨hQ.left_mem, h₁.left_mem⟩)
  have hJC : V(J) ∩ V(C) = {w} :=
    subset_antisymm ((inter_subset_inter_left _ hJB.vertexSet_mono).trans hbc.subset)
      (singleton_subset_iff.mpr ⟨hJ.left_mem, hC.left_mem⟩)
  have hA' : IsGraphPathWithEnds G A' y a := hQ.symm.subgraphUnion (h₁.mono hA.le) hQA₁
  have hC' : IsGraphPathWithEnds G C' y c := (hJ.mono hB.le).symm.subgraphUnion hC hJC
  refine ⟨A', B₁, C', hA', h₂.mono hB.le, hC', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hA'.left_mem, h₂.left_mem⟩)
    rintro z ⟨(hzQ | hzA), hzB⟩
    · exact hQB ⟨hzQ, h₁B.vertexSet_mono hzB⟩
    · exact (Set.disjoint_left.mp hd₁B hzA (h₁B.vertexSet_mono hzB)).elim
  · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hA'.left_mem, hC'.left_mem⟩)
    rintro z ⟨(hzQ | hzA), (hzJ | hzC)⟩
    · exact hQB ⟨hzQ, hJB.vertexSet_mono hzJ⟩
    · exact (Set.disjoint_left.mp hQC hzQ hzC).elim
    · exact (Set.disjoint_left.mp hd₁B hzA (hJB.vertexSet_mono hzJ)).elim
    · exact (Set.disjoint_left.mp hd₁C hzA hzC).elim
  · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨h₂.left_mem, hC'.left_mem⟩)
    rintro z ⟨hzB, (hzJ | hzC)⟩
    · exact hJ₂ ▸ (show z ∈ V(J) ∩ V(B₁) from ⟨hzJ, hzB⟩)
    · exact (Set.disjoint_left.mp hd₂C hzB hzC).elim
  · rintro z (((hzQ | hzA) | hzB) | (hzJ | hzC))
    · exact Or.inr hzQ
    · exact Or.inl (Or.inl (Or.inl (h₁A.vertexSet_mono hzA)))
    · exact Or.inl (Or.inl (Or.inr (h₁B.vertexSet_mono hzB)))
    · exact Or.inl (Or.inl (Or.inr (hJB.vertexSet_mono hzJ)))
    · exact Or.inl (Or.inr hzC)
  · rw [show E(A') = E(Q) ∪ E(A₁) from edgeSet_subgraphUnion hQ.le (h₁A.trans hA.le),
      show E(C') = E(J) ∪ E(C) from edgeSet_subgraphUnion (hJB.trans hB.le) hC.le]
    rintro e (((heQ | heA) | heB) | (heJ | heC))
    · exact Or.inr heQ
    · exact Or.inl (Or.inl (Or.inl (h₁A.edgeSet_mono heA)))
    · exact Or.inl (Or.inl (Or.inr (h₁B.edgeSet_mono heB)))
    · exact Or.inl (Or.inl (Or.inr (hJB.edgeSet_mono heJ)))
    · exact Or.inl (Or.inr heC)
  · refine ⟨I, hI, Set.disjoint_left.mpr ?_⟩
    rw [show E(A') = E(Q) ∪ E(A₁) from edgeSet_subgraphUnion hQ.le (h₁A.trans hA.le),
      show E(C') = E(J) ∪ E(C) from edgeSet_subgraphUnion (hJB.trans hB.le) hC.le]
    have hdIB := disjoint_edgeSet_of_inter_singleton (hI.mono hA.le) hB.le
      ((inter_subset_inter_left _ hIA.vertexSet_mono).trans hab.subset)
    have hdIC := disjoint_edgeSet_of_inter_singleton (hI.mono hA.le) hC.le
      ((inter_subset_inter_left _ hIA.vertexSet_mono).trans hac.subset)
    have hdQI := disjoint_edgeSet_of_inter_singleton hQ (hIA.trans hA.le)
      ((inter_subset_inter_right _ hIA.vertexSet_mono).trans hQA)
    rintro e he (((heQ | heA) | heB) | (heJ | heC))
    · exact Set.disjoint_left.mp hdQI heQ he
    · exact Set.disjoint_left.mp hIe he heA
    · exact Set.disjoint_left.mp hdIB he (h₁B.edgeSet_mono heB)
    · exact Set.disjoint_left.mp hdIB he (hJB.edgeSet_mono heJ)
    · exact Set.disjoint_left.mp hdIC he heC

/-- Shortcut two arms at contacts `x` and `y`. Move the common end
from `w` to `y`, retaining the three prescribed ends and removing an
edge between `w` and `x`. -/
theorem reroute_trivalent_junction {V E : Type}
    {G A B C Q : Graph V E} {w a b c x y : V}
    (hA : IsGraphPathWithEnds G A w a) (hB : IsGraphPathWithEnds G B w b)
    (hC : IsGraphPathWithEnds G C w c)
    (hab : V(A) ∩ V(B) = {w}) (hac : V(A) ∩ V(C) = {w}) (hbc : V(B) ∩ V(C) = {w})
    (hx : x ∈ V(A)) (hy : y ∈ V(B)) (hxw : x ≠ w) (hyw : y ≠ w)
    (hQ : IsGraphPathWithEnds G Q x y)
    (hQint : V(Q) ∩ (V(A) ∪ V(B) ∪ V(C)) ⊆ {x, y}) :
    ∃ A' B' C',
      IsGraphPathWithEnds G A' y a ∧ IsGraphPathWithEnds G B' y b ∧
      IsGraphPathWithEnds G C' y c ∧
      V(A') ∩ V(B') = {y} ∧ V(A') ∩ V(C') = {y} ∧ V(B') ∩ V(C') = {y} ∧
      E(A') ∪ E(B') ∪ E(C') ⊆ E(A) ∪ E(B) ∪ E(C) ∪ E(Q) ∧
      ∃ e ∈ E(A), e ∉ E(A') ∪ E(B') ∪ E(C') := by
  obtain ⟨A', B', C', hA', hB', hC', hAB, hAC, hBC, _, hE, I, hI, hd⟩ :=
    reroute_trivalent_junction_removes_prefix hA hB hC hab hac hbc hx hy hxw hyw hQ hQint
  obtain ⟨e, he, _⟩ := hI.exists_inc_left_of_ne hxw.symm
  exact ⟨A', B', C', hA', hB', hC', hAB, hAC, hBC, hE, e, hI.le.edgeSet_mono he,
    fun he' => Set.disjoint_left.mp hd he he'⟩

end Paper2.ExtLinkages
