module

public import GraphMinor.GM16.SpanTransport
public import GraphMinor.GM19.UniverseLift2

@[expose] public section

namespace Paper2.Integration

open GraphMinor Surface GM07 GM10 GM11 GM12 GM14 GM16 Set

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
variable (ψ : X ≃ₜ Z) (D : Drawing X)

private theorem drawingLength_map :
    (mapDrawingHomeo ψ D).length = D.length := by
  unfold Drawing.length
  rw [mapDrawingHomeo_edges]
  exact ncard_image_of_injective _ (image_injective.mpr ψ.injective)

private theorem drawingAtoms_map :
    (mapDrawingHomeo ψ D).A = (image ψ) '' D.A := by
  have hs : (fun x : Z => ({x} : Set Z)) '' (ψ '' D.V) =
      (image ψ) '' ((fun x : X => ({x} : Set X)) '' D.V) := by
    rw [image_image, image_image]
    exact image_congr (fun x _ => (image_singleton (f := ψ) (a := x)).symm)
  unfold Drawing.A
  rw [map_V, mapDrawingHomeo_edges, map_R, image_union, image_union, hs]

private theorem preRadial_map {K : Drawing X}
    (h : (PaintingOrDrawing.drawing D).IsPreRadialDrawing K) :
    (PaintingOrDrawing.drawing (mapDrawingHomeo ψ D)).IsPreRadialDrawing (mapDrawingHomeo ψ K) := by
  have h' : GM19.IsPreRadial D.U D.V K := by
    simpa only [GM19.IsPreRadial, PaintingOrDrawing.IsPreRadialDrawing, PaintingOrDrawing.U,
      PaintingOrDrawing.V, PaintingOrDrawing.R, Drawing.R, compl_eq_univ_sdiff] using h
  simpa only [GM19.IsPreRadial, PaintingOrDrawing.IsPreRadialDrawing, PaintingOrDrawing.U,
    PaintingOrDrawing.V, PaintingOrDrawing.R, Drawing.R, compl_eq_univ_sdiff, map_U, map_V]
    using GM19.isPreRadial_mapHomeo ψ h'

private theorem radial_map {K : Drawing X}
    (h : (PaintingOrDrawing.drawing D).IsRadialDrawing K) :
    (PaintingOrDrawing.drawing (mapDrawingHomeo ψ D)).IsRadialDrawing (mapDrawingHomeo ψ K) := by
  refine ⟨isTwoCell_map ψ h.1, preRadial_map ψ D h.2.1, ?_⟩
  intro K' hPre hSub
  have hPre' := preRadial_map ψ.symm (mapDrawingHomeo ψ D) hPre
  rw [mapDrawingHomeo_symm] at hPre'
  have hSub' := GM19.isSubdrawing_mapDrawingHomeo ψ.symm hSub
  rw [mapDrawingHomeo_symm] at hSub'
  have hMax := GM19.isSubdrawing_mapDrawingHomeo ψ (h.2.2 _ hPre' hSub')
  have hInv : mapDrawingHomeo ψ (mapDrawingHomeo ψ.symm K') = K' := by
    simpa only [Homeomorph.symm_symm] using mapDrawingHomeo_symm ψ.symm K'
  rwa [hInv] at hMax

/-- Move each inside disc by the same surface homeomorphism that moves
the circuit determining it. -/
def mapSlope (ins : Drawing X → Set X) (C : Drawing Z) : Set Z :=
  ψ '' ins (mapDrawingHomeo ψ.symm C)

theorem mapSlope_image (ins : Drawing X → Set X) (C : Drawing X) :
    mapSlope ψ ins (mapDrawingHomeo ψ C) = ψ '' ins C := by
  rw [mapSlope, mapDrawingHomeo_symm]

private theorem mapSlope_symm (ins : Drawing X → Set X) :
    mapSlope ψ.symm (mapSlope ψ ins) = ins := by
  funext C
  rw [mapSlope, Homeomorph.symm_symm, mapSlope_image, symm_image_image]

variable [T1Space X] [T1Space Z]

private theorem derivedSlope_map {K : Drawing X} {θ : ℕ}
    {T : Set (Hypergraph X (Set X) × Hypergraph X (Set X))}
    {ins : Drawing X → Set X}
    (h : IsDerivedSlope (PaintingOrDrawing.drawing D) K θ T ins) :
    IsDerivedSlope (PaintingOrDrawing.drawing (mapDrawingHomeo ψ D))
      (mapDrawingHomeo ψ K) θ (mapT ψ T) (mapSlope ψ ins) := by
  intro C hC hSub hlen
  have hSub' := GM19.isSubdrawing_mapDrawingHomeo ψ.symm hSub
  rw [mapDrawingHomeo_symm] at hSub'
  obtain ⟨hDisc, hBd, hMem⟩ := h (mapDrawingHomeo ψ.symm C)
    (GM19.isCircuit_mapDrawingHomeo ψ.symm hC) hSub' ((drawingLength_map ψ.symm C).symm ▸ hlen)
  rw [mapSlope]
  refine ⟨isClosedDisc_image ψ hDisc, ?_, ?_⟩
  · rw [subBd_image, hBd, map_U, image_symm_image]
  · rw [inter_map, interOutside_map]
    exact (mem_mapT ψ).mpr hMem

omit [T1Space X] [T1Space Z] in
private theorem correspondingAtom_map {K : Drawing X} {x y : Set X}
    (h : IsCorrespondingAtom D K x y) :
    IsCorrespondingAtom (mapDrawingHomeo ψ D) (mapDrawingHomeo ψ K) (ψ '' x) (ψ '' y) := by
  refine ⟨drawingAtoms_map ψ D ▸ mem_image_of_mem _ h.1,
    drawingAtoms_map ψ K ▸ mem_image_of_mem _ h.2.1, ?_⟩
  rcases h.2.2 with ⟨v, hv, rfl, rfl⟩ | ⟨he, hr, hsub⟩ | ⟨hr, v, hv, rfl⟩
  · left
    exact ⟨ψ v, mem_image_of_mem _ hv, image_singleton, image_singleton⟩
  · right
    left
    exact ⟨(mapDrawingHomeo_edges ψ D).symm ▸ mem_image_of_mem _ he,
      (map_R ψ K).symm ▸ mem_image_of_mem _ hr, image_mono hsub⟩
  · right
    right
    exact ⟨(map_R ψ D).symm ▸ mem_image_of_mem _ hr, ψ v,
      ⟨mem_image_of_mem _ hv.1, mem_image_of_mem _ hv.2⟩, image_singleton⟩

omit [T1Space X] [T1Space Z] in
private theorem map_insOf (ins : Drawing X → Set X) :
    insOf (mapSlope ψ ins) (mapDrawingHomeo ψ D) = ψ '' insOf ins D := by
  unfold insOf
  rw [image_union, ← map_U]
  congr 1
  apply subset_antisymm
  · intro x hx
    simp only [mem_iUnion, mem_ofPred_eq] at hx
    obtain ⟨C, ⟨hCircuit, hSub⟩, hx⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hSub' := GM19.isSubdrawing_mapDrawingHomeo ψ.symm hSub
    rw [mapDrawingHomeo_symm] at hSub'
    exact mem_image_of_mem _ (mem_iUnion₂.mpr ⟨mapDrawingHomeo ψ.symm C,
      ⟨GM19.isCircuit_mapDrawingHomeo ψ.symm hCircuit, hSub'⟩, hy⟩)
  · rintro _ ⟨y, hy, rfl⟩
    simp only [mem_iUnion, mem_ofPred_eq] at hy
    obtain ⟨C, ⟨hCircuit, hSub⟩, hy⟩ := hy
    refine mem_iUnion₂.mpr ⟨mapDrawingHomeo ψ C,
      ⟨GM19.isCircuit_mapDrawingHomeo ψ hCircuit, GM19.isSubdrawing_mapDrawingHomeo ψ hSub⟩, ?_⟩
    rw [mapSlope_image]
    exact mem_image_of_mem _ hy

private theorem walkDrawing_map {x y : X} (W : GraphWalk D.toGraph x y)
    {W' : GraphWalk (mapDrawingHomeo ψ D).toGraph (ψ x) (ψ y)}
    (hV : W'.support = W.support.map ψ) (hE : W'.edges = W.edges.map (image ψ)) :
    walkDrawing (mapDrawingHomeo ψ D) W' = mapDrawingHomeo ψ (walkDrawing D W) := by
  apply Drawing.ext_of_V_E
  · rw [walkDrawing_V, map_V, walkDrawing_V, hV]
    ext x
    simp
  · rw [walkDrawing_E, mapDrawingHomeo_edges, walkDrawing_E, hE]
    ext e
    simp

private theorem metricWitness_map {K : Drawing X} {ins : Drawing X → Set X}
    {p : ℕ → Prop} {a b : Set X}
    (h : ∃ (u : X) (W : GraphWalk K.toGraph u u) (a' b' : Set X),
      IsCorrespondingAtom D K a a' ∧ IsCorrespondingAtom D K b b' ∧
      p W.length ∧ a' ⊆ insWalk ins K W ∧ b' ⊆ insWalk ins K W) :
    ∃ (u : Z) (W : GraphWalk (mapDrawingHomeo ψ K).toGraph u u) (a' b' : Set Z),
      IsCorrespondingAtom (mapDrawingHomeo ψ D) (mapDrawingHomeo ψ K) (ψ '' a) a' ∧
      IsCorrespondingAtom (mapDrawingHomeo ψ D) (mapDrawingHomeo ψ K) (ψ '' b) b' ∧
      p W.length ∧ a' ⊆ insWalk (mapSlope ψ ins) (mapDrawingHomeo ψ K) W ∧
      b' ⊆ insWalk (mapSlope ψ ins) (mapDrawingHomeo ψ K) W := by
  obtain ⟨u, W, a', b', ha, hb, hp, hInA, hInB⟩ := h
  obtain ⟨W', hv, he⟩ := GM16.exists_walk_map ψ K W
  have hLen : W'.length = W.length := by
    change W'.edges.length = W.edges.length
    rw [he, List.length_map]
  refine ⟨ψ u, W', ψ '' a', ψ '' b', correspondingAtom_map ψ D ha,
    correspondingAtom_map ψ D hb, hLen.symm ▸ hp, ?_, ?_⟩
  · unfold insWalk
    rw [walkDrawing_map ψ K W hv he, map_insOf]
    exact image_mono hInA
  · unfold insWalk
    rw [walkDrawing_map ψ K W hv he, map_insOf]
    exact image_mono hInB

private def MetricWalkWitness {S : Type} [TopologicalSpace S] [T1Space S] (D K : Drawing S)
    (ins : Drawing S → Set S) (p : ℕ → Prop) (a b : Set S) : Prop :=
  ∃ (u : S) (W : GraphWalk K.toGraph u u) (a' b' : Set S),
    IsCorrespondingAtom D K a a' ∧ IsCorrespondingAtom D K b b' ∧
    p W.length ∧ a' ⊆ insWalk ins K W ∧ b' ⊆ insWalk ins K W

private theorem metricWitness_map_iff {K : Drawing X} {ins : Drawing X → Set X}
    {p : ℕ → Prop} {a b : Set X} :
    (∃ (u : Z) (W : GraphWalk (mapDrawingHomeo ψ K).toGraph u u) (a' b' : Set Z),
      IsCorrespondingAtom (mapDrawingHomeo ψ D) (mapDrawingHomeo ψ K) (ψ '' a) a' ∧
      IsCorrespondingAtom (mapDrawingHomeo ψ D) (mapDrawingHomeo ψ K) (ψ '' b) b' ∧
      p W.length ∧ a' ⊆ insWalk (mapSlope ψ ins) (mapDrawingHomeo ψ K) W ∧
      b' ⊆ insWalk (mapSlope ψ ins) (mapDrawingHomeo ψ K) W) ↔
    (∃ (u : X) (W : GraphWalk K.toGraph u u) (a' b' : Set X),
      IsCorrespondingAtom D K a a' ∧ IsCorrespondingAtom D K b b' ∧
      p W.length ∧ a' ⊆ insWalk ins K W ∧ b' ⊆ insWalk ins K W) := by
  refine ⟨fun h => ?_, metricWitness_map ψ D⟩
  have h' := metricWitness_map ψ.symm (mapDrawingHomeo ψ D) h
  change MetricWalkWitness (mapDrawingHomeo ψ.symm (mapDrawingHomeo ψ D))
    (mapDrawingHomeo ψ.symm (mapDrawingHomeo ψ K)) (mapSlope ψ.symm (mapSlope ψ ins)) p
    (ψ.symm '' (ψ '' a)) (ψ.symm '' (ψ '' b)) at h'
  rw [mapDrawingHomeo_symm, mapDrawingHomeo_symm, mapSlope_symm,
    symm_image_image, symm_image_image] at h'
  exact h'

private theorem tangleMetric_map (K : Drawing X) (ins : Drawing X → Set X) (θ : ℕ)
    (a b : Set X) :
    tangleMetric (mapDrawingHomeo ψ D) (mapDrawingHomeo ψ K) (mapSlope ψ ins) θ (ψ '' a) (ψ '' b) =
      tangleMetric D K ins θ a b := by
  classical
  simp only [tangleMetric, (image_injective.mpr ψ.injective).eq_iff]
  split
  · rfl
  · rw [metricWitness_map_iff (p := fun n => n < 2 * θ)]
    by_cases h : ∃ (u : X) (W : GraphWalk K.toGraph u u) (a' b' : Set X),
        IsCorrespondingAtom D K a a' ∧ IsCorrespondingAtom D K b b' ∧
        W.length < 2 * θ ∧ a' ⊆ insWalk ins K W ∧ b' ⊆ insWalk ins K W
    · rw [ite_eq_left h, ite_eq_left h]
      apply congrArg sInf
      ext k
      simpa only [and_assoc, mem_ofPred_eq] using
        (metricWitness_map_iff ψ D (K := K) (ins := ins) (a := a) (b := b)
          (p := fun n => n < 2 * θ ∧ n = 2 * k))
    · rw [ite_eq_right h, ite_eq_right h]

/-- The respectful metric is invariant under a homeomorphism of the
underlying surface. -/
theorem hasTangleMetric_map {θ : ℕ} {T : Set (Hypergraph X (Set X) × Hypergraph X (Set X))}
    {d : Set X → Set X → ℕ} (h : HasTangleMetric D θ T d) :
    HasTangleMetric (mapDrawingHomeo ψ D) θ (mapT ψ T)
      (fun a b => d (ψ.symm '' a) (ψ.symm '' b)) := by
  obtain ⟨⟨hCell, hT, hResp⟩, K, ins, hRad, hSlope, hDist⟩ := h
  refine ⟨⟨isTwoCell_map ψ hCell, ?_, isRespectful_map ψ hResp⟩,
    mapDrawingHomeo ψ K, mapSlope ψ ins, radial_map ψ D hRad, derivedSlope_map ψ D hSlope, ?_⟩
  · rw [toHypergraph_map]
    exact isTangle_mapT ψ hT
  · rw [drawingAtoms_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    change d (ψ.symm '' (ψ '' a)) (ψ.symm '' (ψ '' b)) = _
    rw [symm_image_image, symm_image_image, hDist a ha b hb, tangleMetric_map]

end Paper2.Integration
