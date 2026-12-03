module

public import Paper2.ExtGST.Sectors

@[expose] public section

namespace Paper2.ExtGST

open Set GraphMinor Surface

private theorem jordan_connected {F : Set ℂ} (hF : IsOArc F) : IsConnected F := by
  obtain ⟨f⟩ := hF
  rw [← Subtype.range_val (s := F), ← f.surjective.range_comp]
  exact isConnected_range (continuous_subtype_val.comp f.continuous)

/-- A Jordan curve drawn inside another bounds a closed domain contained
in the other's interior. -/
theorem closedInner_subset_inner_of_boundary {F J : Set ℂ}
    (hF : IsOArc F) (hJ : IsOArc J) (hJF : J ⊆ Surface.inner F) :
    closedInner J ⊆ Surface.inner F := by
  obtain ⟨f⟩ := hF
  obtain ⟨j⟩ := hJ
  have HF := isJordanParts f
  have HJ := isJordanParts j
  have hO : outer F ⊆ outer J := by
    refine HJ.subset_outer HF.isConnected_outer.isPreconnected
      (HF.disjoint.symm.mono_right hJF) ?_
    by_contra hn
    apply HF.not_isBounded_outer
    apply HJ.isBounded_inner.subset
    intro z hz
    have hparts : z ∈ Surface.inner J ∪ outer J := HJ.union_eq.symm ▸
      (show z ∈ Jᶜ from fun h => disjoint_left.1 HF.disjoint (hJF h) hz)
    exact hparts.resolve_right fun h => hn ⟨z, hz, h⟩
  have hB : F ⊆ outer J := by
    intro z hz
    have hcl : z ∈ closure (outer F) := HF.closure_outer.symm ▸ Or.inr hz
    exact HJ.mem_outer_of_mem_closure (closure_mono hO hcl) fun h => (hJF h).1 hz
  rintro z (hz | hz)
  · have hp : z ∈ Surface.inner F ∪ outer F := HF.union_eq.symm ▸
      (show z ∈ Fᶜ from fun h => disjoint_left.1 HJ.disjoint hz (hB h))
    exact hp.resolve_right fun h => disjoint_left.1 HJ.disjoint hz (hO h)
  · exact hJF hz

/-- Disjoint Jordan boundaries whose interiors meet bound strictly
nested closed domains. -/
theorem nested_of_disjoint_jordan {F J : Set ℂ} (hF : IsOArc F) (hJ : IsOArc J)
    (hD : Disjoint F J) (hMeet : (Surface.inner F ∩ Surface.inner J).Nonempty) :
    closedInner F ⊆ Surface.inner J ∨ closedInner J ⊆ Surface.inner F := by
  obtain ⟨f⟩ := hF
  obtain ⟨j⟩ := hJ
  have HF := isJordanParts f
  have HJ := isJordanParts j
  have hSide {A B : Set ℂ} (hA : IsOArc A) (HB : IsJordanParts B) (hAB : Disjoint A B) :
      A ⊆ Surface.inner B ∨ A ⊆ outer B := by
    apply (jordan_connected hA).isPreconnected.subset_or_subset HB.isOpen_inner HB.isOpen_outer
      HB.disjoint
    rw [HB.union_eq]
    exact fun z hz h => disjoint_left.1 hAB hz h
  rcases hSide ⟨f⟩ HJ hD with h | h
  · exact Or.inl (closedInner_subset_inner_of_boundary ⟨j⟩ ⟨f⟩ h)
  rcases hSide ⟨j⟩ HF hD.symm with h' | h'
  · exact Or.inr (closedInner_subset_inner_of_boundary ⟨f⟩ ⟨j⟩ h')
  · obtain ⟨z, hzF, hzJ⟩ := hMeet
    have hi : Surface.inner J ⊆ Surface.inner F := HF.subset_inner HJ.isConnected_inner.isPreconnected
      (HJ.disjoint.mono_right h) ⟨z, hzJ, hzF⟩
    have hc : closedInner J ⊆ closedInner F := by
      rw [closedInner, closedInner, ← HF.closure_inner, ← HJ.closure_inner]
      exact closure_mono hi
    obtain ⟨w, hw⟩ := (jordan_connected ⟨j⟩).nonempty
    exact ((hc (Or.inr hw)).elim
      (fun hwF => disjoint_left.1 HF.disjoint hwF (h' hw))
      (fun hwF => (h' hw).1 hwF)).elim

end Paper2.ExtGST
