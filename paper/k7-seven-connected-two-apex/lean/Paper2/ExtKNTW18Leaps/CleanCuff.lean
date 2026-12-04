module

public import Paper2.ExtKNTW18Leaps.NormalDisc
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section10g

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

variable {V E : Type}

/-- Shrink an inner cuff while fixing the drawn feet. The full drawing
stays in place, and the shrunken disc meets it only at those feet.
Shrinking the cuff preserves every circuit and its nest order. -/
theorem shrink_presented_cuff {N : Neighborhood V E} (P : Presentation N)
    (hD : IsClosedDisc P.Δ₀) {s : ℕ} {C : Fin s → Graph V E} (hN : N.IsNest P C) :
    ∃ R : Presentation N, R.Γ = P.Γ ∧ R.Δ = P.Δ ∧ R.Δ₀ ⊆ P.Δ₀ ∧
      IsClosedDisc R.Δ₀ ∧
      R.Γ.drawing.U ∩ R.Δ₀ = ⋃ v ∈ N.Ω₀.bar, graphDrawingVertexSet P.Γ v ∧
      N.IsNest R C := by
  let F := ⋃ v ∈ N.Ω₀.bar, graphDrawingVertexSet P.Γ v
  have hF : IsClosed F := by
    refine N.Ω₀.finite_bar.isClosed_biUnion fun v hv => ?_
    rw [graphDrawingVertexSet_eq_singleton P.Γ (N.bar₀_subset hv)]
    exact isClosed_singleton
  have hFb : F ⊆ subBd P.Δ₀ := by
    intro x hx
    obtain ⟨v, hv, hx'⟩ := mem_iUnion₂.mp hx
    exact (P.mem_bd_Δ₀_iff v (N.bar₀_subset hv)).mpr hv hx'
  have hFU : F ⊆ P.Γ.drawing.U := by
    intro x hx
    obtain ⟨v, hv, hx'⟩ := mem_iUnion₂.mp hx
    exact graphDrawingSubgraphU_subset_U P.Γ N.G
      (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ (N.bar₀_subset hv) hx')
  have hBD := subBd_eq_discBd_plane hD
  obtain ⟨f, g, K, hf, hg, hleft, hinj, hsub, hfix, hinto, hKc, hK0, hK1, hKi⟩ :=
    exists_disc_shrink_map_with_homotopy hD hF (hBD ▸ hFb)
  let D := f '' P.Δ₀
  obtain ⟨hD', hbd'⟩ := hD.image hf hg hleft
  have hbd : subBd D = f '' subBd P.Δ₀ := by
    rw [subBd_eq_discBd_plane hD', hBD, hbd']
  have hInt : interior D = f '' interior P.Δ₀ := by
    rw [interior_eq_discInt_plane hD', interior_eq_discInt_plane hD]
    change D \ discBd D = _
    rw [hbd']
    exact (InjOn.image_sdiff_subset hinj (discBd_subset _)).symm
  have hmeet : P.Γ.drawing.U ∩ D = F := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz, y, hy, rfl⟩
      by_cases hyF : y ∈ F
      · rw [hfix y hyF]; exact hyF
      · have hyint := hinto y ⟨hy, hyF⟩
        rw [← discInt, ← interior_eq_discInt_plane hD] at hyint
        exact ((P.U_subset hz).2 hyint).elim
    · intro z hz
      exact ⟨hFU hz, ⟨z, discBd_subset _ (hBD ▸ hFb hz), hfix z hz⟩⟩
  have hboundary (v : V) (hv : v ∈ V(N.G)) :
      graphDrawingVertexSet P.Γ v ⊆ subBd D ↔ v ∈ N.Ω₀.bar := by
    constructor
    · intro h
      apply (P.mem_bd_Δ₀_iff v hv).mp
      intro z hz
      have hd := subBd_subset_of_isClosed hD'.isCompact.isClosed (h hz)
      exact hFb (hmeet ▸ ⟨graphDrawingSubgraphU_subset_U P.Γ N.G
        (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv hz), hd⟩)
    · intro h
      rw [hbd]
      intro z hz
      exact ⟨z, (P.mem_bd_Δ₀_iff v hv).mpr h hz, hfix z (mem_iUnion₂.mpr ⟨v, h, hz⟩)⟩
  have hinner : ∃ φ : Circle ≃ₜ subBd P.Δ₀,
      IsClockwiseDiscHomeo P.Δ₀ φ ∧ DrawingAgreesWithOArcHomeo P.Γ N.Ω₀ (subBd P.Δ₀) φ := by
    rcases P.agrees_Δ₀ with h | ⟨_, h⟩
    · obtain ⟨x, hx⟩ := hD.nonempty_discInt
      exact (show x ∈ (∅ : Set EuclideanPlane) from h.1 ▸ (discInt_subset _ hx)).elim
    · exact h
  obtain ⟨φ, hφ, hag⟩ := hinner
  have hDom : subBd P.Δ₀ ⊆ P.Δ₀ := subBd_subset_of_isClosed hD.isCompact.isClosed
  have hfixV (v : V) (hv : v ∈ N.Ω₀.bar) :
      graphDrawingVertexSet P.Γ v = f '' graphDrawingVertexSet P.Γ v := by
    refine subset_antisymm (fun x hx => ⟨x, hx, hfix x (mem_iUnion₂.mpr ⟨v, hv, hx⟩)⟩) ?_
    rintro x ⟨y, hy, rfl⟩
    rw [hfix y (mem_iUnion₂.mpr ⟨v, hv, hy⟩)]
    exact hy
  obtain ⟨φ', hφ'val, hag'⟩ := drawingAgreesWithOArcHomeo_of_image P.Γ P.Γ φ
    (hf.mono hDom) (hg.mono (image_mono hDom)) (hleft.mono hDom) hbd hfixV hag
  have hφ' := isClockwiseDiscHomeo_of_homotopy hD Subset.rfl hInt rfl φ φ' hφ'val hKc hK0 hK1 hKi hφ
  let R : Presentation N := {P with
    Δ₀ := D
    Δ₀_subset_Δ := hsub.trans P.Δ₀_subset_Δ
    U_subset := fun x hx => ⟨(P.U_subset hx).1, fun h => (P.U_subset hx).2 (interior_mono hsub h)⟩
    mem_bd_Δ₀_iff := hboundary
    agrees_Δ₀ := Or.inr ⟨hD', φ', hφ', hag'⟩ }
  obtain ⟨Q, hQ, hQsub, hQmono⟩ := hN.2.2
  exact ⟨R, rfl, rfl, hsub, hD', hmeet, hN.1, hN.2.1, Q, hQ,
    fun i => ⟨hsub.trans (hQsub i).1, (hQsub i).2⟩, hQmono⟩

end Paper2.ExtKNTW18Leaps
