module

public import GraphMinor.Surface.ArcTools
public import GraphMinor.Surface.PlaneDisc
public import GraphMinor.Surface.SurfaceGraph

@[expose] public section

namespace Paper2.ExtGST

open Set GraphMinor Surface

private theorem inter_eq_singleton_of_arc {P I A : Set ℂ} {x y : ℂ}
    (hPI : P ∩ I = {x}) (hAI : A ⊆ I) (hxP : x ∈ P)
    (hA : IsLineWithEnds A x y) : P ∩ A = {x} :=
  subset_antisymm (hPI ▸ inter_subset_inter_right _ hAI)
    (singleton_subset_iff.2 ⟨hxP, hA.left_mem⟩)

/-- Two disjoint proper rungs joined by an arc of the inner rim give a
cross-cut of the outer rim. Its sides are Jordan domains. -/
theorem annular_crosscut {F I P Q A : Set ℂ} {a b s t : ℂ}
    (hF : IsOArc F) (ha : a ∈ F) (hb : b ∈ F)
    (hP : IsLineWithEnds P a s) (hQ : IsLineWithEnds Q b t)
    (hA : IsLineWithEnds A s t) (hAI : A ⊆ I) (hIF : I ⊆ inner F)
    (hPI : P ∩ I = {s}) (hQI : Q ∩ I = {t}) (hPQ : Disjoint P Q)
    (hPF : P \ {a} ⊆ inner F) (hQF : Q \ {b} ⊆ inner F) :
    ∃ J₁ J₂ : Set ℂ, IsOArc J₁ ∧ IsOArc J₂ ∧
      J₁ ⊆ F ∪ (P ∪ A ∪ Q) ∧ J₂ ⊆ F ∪ (P ∪ A ∪ Q) ∧
      inner J₁ ⊆ inner F ∧ inner J₂ ⊆ inner F ∧
      Disjoint (inner J₁) (inner J₂) ∧
      inner F \ (P ∪ A ∪ Q) = inner J₁ ∪ inner J₂ := by
  obtain ⟨φ⟩ := hF
  have haP := hP.left_mem
  have hbQ := hQ.left_mem
  have hab : a ≠ b := fun he => disjoint_left.1 hPQ haP (he.symm ▸ hbQ)
  have hPA := inter_eq_singleton_of_arc hPI hAI hP.right_mem hA
  have hQA := inter_eq_singleton_of_arc hQI hAI hQ.right_mem hA.symm
  have hPAQ : (P ∪ A) ∩ Q = {t} := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hPQ, empty_union, inter_comm]
    exact hQA
  have hC : IsLineWithEnds (P ∪ A ∪ Q) a b := (hP.union hA hPA).union hQ.symm hPAQ
  obtain ⟨e, he, hE, h0, h1⟩ := hC.exists_arc
  have heIn (r : unitInterval) (hr0 : r ≠ 0) (hr1 : r ≠ 1) : e r ∈ inner F := by
    have hne₀ : e r ≠ a := fun h => hr0 (he.2 (h.trans h0.symm))
    have hne₁ : e r ≠ b := fun h => hr1 (he.2 (h.trans h1.symm))
    have hr : e r ∈ P ∪ A ∪ Q := hE ▸ mem_range_self r
    rcases hr with (hr | hr) | hr
    · exact hPF ⟨hr, hne₀⟩
    · exact hIF (hAI hr)
    · exact hQF ⟨hr, hne₁⟩
  obtain ⟨f, g, cut⟩ := exists_isCut φ he (by simpa [h0, h1] using hab)
    (h0.symm ▸ ha) (h1.symm ▸ hb) heIn
  have theta := cut.isTheta (isJordanParts φ)
  refine ⟨side f e, side g e, cut.oArc_side, cut.symm.oArc_side, ?_, ?_,
    theta.inner_subset₁, theta.symm.inner_subset₁, theta.disjoint_inner, ?_⟩
  · exact union_subset_union (cut.union ▸ subset_union_left) hE.subset
  · exact union_subset_union (cut.union ▸ subset_union_right) hE.subset
  · rw [← hE]
    exact theta.inner_sdiff

end Paper2.ExtGST
