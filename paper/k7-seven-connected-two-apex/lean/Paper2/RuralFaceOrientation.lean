module

public import Paper2.RuralFaceNesting

/-! Make the face bounded by a specified cycle the unbounded face. -/

public section

namespace Paper2.RuralStrip

open Set Metric SimpleGraph GraphMinor Topology DrawnPath

variable {V : Type} {G : SimpleGraph V} {X : Set V}
variable (E : HP25.PlaneEmbedding G X)

private theorem drawing_isClosed : IsClosed E.U := by
  apply IsCompact.isClosed
  refine (E.finite.image _).isCompact.union ?_
  refine E.finite.isCompact_biUnion fun u hu => E.finite.isCompact_biUnion fun v hv => ?_
  by_cases h : G.Adj u v
  · simp only [h, iUnion_true]
    obtain ⟨f, _, _⟩ := E.isLine u hu v hv h
    have eq : range (fun t => (f t).val) = E.line u v := by
      ext x
      constructor
      · rintro ⟨t, ht⟩
        exact ht ▸ (f t).property
      · intro hx
        exact ⟨f.symm ⟨x, hx⟩, congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)⟩
    rw [← eq]
    exact isCompact_range (continuous_subtype_val.comp f.continuous)
  · simp [h]

/-- If the frontier of a face is a drawn Jordan curve, the face is one of its two sides. -/
theorem face_eq_jordan_side {F r : Set ℂ} (J : Surface.IsJordanParts F)
    (hF : F ⊆ E.U) (hf : r ∈ E.faces) (hFront : frontier r = F) :
    r = Surface.inner F ∨ r = Surface.outer F := by
  have hrOpen : IsOpen r := by
    obtain ⟨z, _, rfl⟩ := hf
    rw [← compl_eq_univ_sdiff]
    exact (drawing_isClosed E).isOpen_compl.connectedComponentIn
  obtain ⟨z, hz, eq⟩ := hf
  have zr : z ∈ r := eq ▸ mem_connectedComponentIn hz
  have rp : IsPreconnected r := eq ▸ isPreconnected_connectedComponentIn
  have hSub : r ⊆ E.Uᶜ := by
    rw [← eq, ← compl_eq_univ_sdiff]
    exact connectedComponentIn_subset _ _
  have rzF : r ⊆ Fᶜ := fun _ h hF' => hSub h (hF hF')
  have rr : r = connectedComponentIn Fᶜ z := by
    refine Subset.antisymm (rp.subset_connectedComponentIn zr rzF) ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hrOpen
      ⟨z, mem_connectedComponentIn (rzF zr), zr⟩ ?_
    rintro w ⟨hw₀, hw₁⟩
    rw [closure_eq_self_union_frontier, hFront] at hw₀
    exact hw₀.resolve_right (connectedComponentIn_subset _ _ hw₁)
  have hzSide : z ∈ Surface.inner F ∪ Surface.outer F := J.union_eq.symm ▸ rzF zr
  rcases hzSide with hi | ho
  · apply Or.inl
    refine Subset.antisymm ?_ ?_
    · exact J.subset_inner rp (disjoint_compl_left.mono_left rzF) ⟨z, zr, hi⟩
    · rw [rr]
      exact J.isConnected_inner.isPreconnected.subset_connectedComponentIn hi J.inner_subset_compl
  · apply Or.inr
    refine Subset.antisymm ?_ ?_
    · exact J.subset_outer rp (disjoint_compl_left.mono_left rzF) ⟨z, zr, ho⟩
    · rw [rr]
      exact J.isConnected_outer.isPreconnected.subset_connectedComponentIn ho J.outer_subset_compl

private theorem map_lines {u v : V} (p : G.Walk u v) (f : ℂ → ℂ)
    (hf : ContinuousOn f E.U) (hi : InjOn f E.U) :
    lines (ClawDrawing.mapEmbedding E f hf hi) p p.length = f '' lines E p p.length := by
  simp only [lines, ClawDrawing.mapEmbedding, image_iUnion]

/-- Draw the designated facial cycle on the unit circle and all of the
graph in the closed unit disc. The labeled vertices and edges are
preserved through a continuous injection on the original drawing. -/
theorem round_facial_cycle {u : V} (c : G.Walk u u) (hX : walkVertices c ⊆ X)
    (hC : Surface.IsOArc (lines E c c.length))
    {r : Set ℂ} (hr : r ∈ E.faces) (hFront : frontier r = lines E c c.length) :
    ∃ (E' : HP25.PlaneEmbedding G X) (f : ℂ → ℂ),
      ContinuousOn f E.U ∧ InjOn f E.U ∧
        (∀ x, E'.pt x = f (E.pt x)) ∧
        (∀ x y, E'.line x y = f '' E.line x y) ∧
        lines E' c c.length = sphere (0 : ℂ) 1 ∧ E'.U ⊆ closedBall (0 : ℂ) 1 := by
  let F := lines E c c.length
  have hF : F ⊆ E.U := lines_subset_drawing E c hX
  obtain ⟨e⟩ := hC
  have J := Surface.isJordanParts e
  have face_avoids : r ⊆ E.Uᶜ := by
    obtain ⟨z, _, rfl⟩ := hr
    rw [← compl_eq_univ_sdiff]
    exact connectedComponentIn_subset _ _
  rcases face_eq_jordan_side E J hF hr hFront with hInner | hOuter
  · obtain ⟨H, hSphere, hDisc⟩ := map_circle_disc (F := F) ⟨e⟩
    let f (z : ℂ) := (H.symm z)⁻¹
    have outside {z : ℂ} (hz : z ∈ E.U) : 1 ≤ ‖H.symm z‖ := by
      by_contra! h
      have hZ : z ∈ Surface.inner F := hDisc ▸
        ⟨H.symm z, mem_ball_zero_iff.mpr h, H.apply_symm_apply z⟩
      exact face_avoids (hInner.symm ▸ hZ) hz
    have nonzero {z : ℂ} (hz : z ∈ E.U) : H.symm z ≠ 0 := by
      intro eq
      have h := outside hz
      rw [eq, norm_zero] at h
      exact one_ne_zero (le_antisymm h (by norm_num))
    have hf : ContinuousOn f E.U :=
      H.symm.continuous.continuousOn.inv₀ (fun _ hz => nonzero hz)
    have hi : InjOn f E.U := fun _ _ _ _ h => H.symm.injective (inv_injective h)
    let E' := ClawDrawing.mapEmbedding E f hf hi
    refine ⟨E', f, hf, hi, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    ·
      rw [map_lines]
      change f '' F = sphere (0 : ℂ) 1
      rw [← hSphere, image_image]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        change (H.symm (H w))⁻¹ ∈ sphere (0 : ℂ) 1
        rw [H.symm_apply_apply, mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.mp hw, inv_one]
      · intro hz
        refine ⟨z⁻¹, ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.mp hz, inv_one]
        · change (H.symm (H z⁻¹))⁻¹ = z
          rw [H.symm_apply_apply, inv_inv]
    · rw [ClawDrawing.mapEmbedding_U]
      rintro z ⟨w, hw, rfl⟩
      rw [mem_closedBall_zero_iff]
      change ‖(H.symm w)⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (outside hw)
  · obtain ⟨H, hSphere, hDisc⟩ := map_circle_disc (F := F) ⟨e⟩
    have inside : E.U ⊆ Surface.closedInner F := by
      intro z hz
      by_cases hf : z ∈ F
      · exact Or.inr hf
      have h : z ∈ Surface.inner F ∪ Surface.outer F := J.union_eq.symm ▸ hf
      exact Or.inl (h.resolve_right (fun ho => face_avoids (hOuter.symm ▸ ho) hz))
    let f : ℂ → ℂ := H.symm
    have hf : ContinuousOn f E.U := H.symm.continuous.continuousOn
    have hi : InjOn f E.U := H.symm.injective.injOn
    let E' := ClawDrawing.mapEmbedding E f hf hi
    have curve : f '' F = sphere (0 : ℂ) 1 := by
      rw [← hSphere, image_image]
      change (fun z => H.symm (H z)) '' sphere (0 : ℂ) 1 = _
      simp
    have disc : f '' Surface.inner F = ball (0 : ℂ) 1 := by
      rw [← hDisc, image_image]
      change (fun z => H.symm (H z)) '' ball (0 : ℂ) 1 = _
      simp
    refine ⟨E', f, hf, hi, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · exact (map_lines E c f hf hi).trans curve
    · rw [ClawDrawing.mapEmbedding_U]
      calc
        f '' E.U ⊆ f '' Surface.closedInner F := image_mono inside
        _ = ball (0 : ℂ) 1 ∪ sphere 0 1 := by rw [Surface.closedInner, image_union, curve, disc]
        _ ⊆ _ := union_subset ball_subset_closedBall sphere_subset_closedBall

/-- Reorient the embedding so the designated facial cycle encloses the
drawing. -/
theorem orient_facial_cycle {u : V} (c : G.Walk u u) (hX : walkVertices c ⊆ X)
    (hC : Surface.IsOArc (lines E c c.length))
    {r : Set ℂ} (hr : r ∈ E.faces) (hFront : frontier r = lines E c c.length) :
    ∃ (E' : HP25.PlaneEmbedding G X) (f : ℂ → ℂ),
      ContinuousOn f E.U ∧ InjOn f E.U ∧
        (∀ x, E'.pt x = f (E.pt x)) ∧
        (∀ x y, E'.line x y = f '' E.line x y) ∧
        E'.U ⊆ Surface.closedInner (lines E' c c.length) := by
  obtain ⟨E', f, hf, hi, p, l, curve, disc⟩ := round_facial_cycle E c hX hC hr hFront
  refine ⟨E', f, hf, hi, p, l, ?_⟩
  rwa [curve, Surface.closedInner_sphere]

namespace MarkedRimPair

variable {q n : ℕ} {D : RailDecomp G q (n + 1)} (P : MarkedRimPair D)

/-- Close the rural case with either orientation of the facial cycle
containing the extreme rail. -/
theorem two_apex_of_facial_walk [Finite V] (hom : D.Homogeneous)
    (euler : BipartiteEulerBound) (E : HP25.PlaneEmbedding G (range P.apices)ᶜ)
    (back : G.Walk (D.contact P.F.innerRight (P.rails 0)) (D.contact P.F.innerLeft (P.rails 0)))
    {r : Set ℂ} (hr : r ∈ E.faces) :
    let c := (D.route P.F.middleOrder (P.rails 0)).append back
    c.IsCycle → walkVertices c ⊆ (range P.apices)ᶜ →
    frontier r = lines E c c.length →
    (G.induce (walkVertices c ∪ range P.apices)ᶜ).Connected → (¬ HasK7Minor G) → IsTwoApex G := by
  dsimp only
  intro cyc cX front conn noMinor
  let p := D.route P.F.middleOrder (P.rails 0)
  let c := p.append back
  have oArc : Surface.IsOArc (lines E c c.length) :=
    (cycle_append_geometry E p back cyc (P.middleRail_advances hom 0) (P.middleRail_length hom 0) cX).1
  obtain ⟨E', _, _, _, _, _, inside⟩ := orient_facial_cycle E c cX oArc hr front
  exact P.two_apex_of_outer_facial_cycle hom euler E' back cyc cX inside conn noMinor

end MarkedRimPair

end Paper2.RuralStrip
