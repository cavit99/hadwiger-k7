module

public import Paper2.HighTangle.ReceiverShellCollar
public import Paper2.HighTangle.CleanDiscMetric
import Paper2.HighTangle.PlaneSphereDrawing

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface

variable {n q : ℕ}

/-- A fixed receiver in the wall hole gives a marked minor model alongside
a literal subdivision of the collar, with adjacency at every inward leaf. -/
theorem WallRectangle.plant_receiver_shell (R : WallRectangle n) (a : Fin q ↪ ℕ)
    (left : ∀ i, R.left + 1 < a i) (right : ∀ i, a i < R.right)
    (parity : ∀ i, ¬ Even (a i + R.top.val))
    {U : Type} [Finite U] {K : SimpleGraph U} (catalogue : PlaneEmbedding K univ) (slot : Fin q ↪ U)
    (below : ∀ z ∈ catalogue.U, z ∈ R.holePlane ∧ z.im ≤ (R.top.val : ℝ) - 1 / 2)
    (atSlot : ∀ i, catalogue.pt (slot i) = ⟨a i, (R.top.val : ℝ) - 1 / 2⟩)
    (dt : DT2014_27) :
    let C := ↥R.interiorᶜ ⊕ Fin q
    let rank : C ≃ Fin (Nat.card C) := Finite.equivFinOfCardEq rfl
    let order : LinearOrder C := LinearOrder.lift' rank rank.injective
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      (D : SurfaceGraphDrawing SphereSpace G) {θ : ℕ}
      {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
      {dist : Set SphereSpace → Set SphereSpace → ℕ}, GM14.HasTangleMetric D.drawing θ t dist →
      d ≤ θ → ∀ supply : Set V, Nat.card U ≤ supply.ncard →
        Separated (fun x y => dist {D.vertexPoint x} {D.vertexPoint y}) (2 * d + 1) supply →
        ∃ (J : @TemplateSubdivision C V order (R.receiverCollar a right) G)
          (M : MinorModel K G) (root : U ↪ V),
          (∀ u, root u ∈ supply ∧ root u ∈ M.bag u) ∧
          (∀ u, Disjoint J.support (M.bag u)) ∧
          ∀ i, ∃ x ∈ M.bag (slot i), G.Adj (J.vertex (receiverCollarLeaf R q i)) x := by
  intro C rank order
  let : LinearOrder C := order
  let collar := R.receiverCollar a right
  let leaves := receiverCollarLeaf R q
  let H := receiverMatchedSum collar K leaves slot
  obtain ⟨d, _, _, _⟩ := R.receiverShell_place a left right catalogue slot below atSlot
  obtain ⟨e⟩ := sphereSpace_isSphere
  obtain ⟨j, hj, _⟩ := exists_plane_chart_omitting sphereSpace_isSphere (e.symm OnePoint.infty)
  obtain ⟨Γ, _, _⟩ := drawing_of_plane_embedding_in_chart (G := H) d j hj.isEmbedding
  obtain ⟨deg, nonisolated, leafDegree⟩ := R.receiverCollar_degrees a left right parity
  have hL : ∀ l : range leaves, ∃ i, leaves i = l.val := fun l => l.property
  choose index hi using hL
  have label (i : Fin q) : index ⟨leaves i, mem_range_self i⟩ = i :=
    leaves.injective (hi ⟨leaves i, mem_range_self i⟩)
  have leftGraph : H.comap Sum.inl = collar := by ext u v; rfl
  have rightGraph : H.comap Sum.inr = K := by ext u v; rfl
  have d₁ (c : C) : Paper2.degree (H.comap Sum.inl) c ≤ 3 := leftGraph.symm ▸ deg c
  have nonisolated' (c : C) : ∃ v, (H.comap Sum.inl).Adj c v := leftGraph.symm ▸ nonisolated c
  have leaves' (l : range leaves) : Paper2.degree (H.comap Sum.inl) l.val ≤ 1 := by
    rw [leftGraph, ← hi l]
    exact leafDegree (index l)
  have attach (l : range leaves) : H.Adj (Sum.inl l.val) (Sum.inr (slot (index l))) :=
    ⟨index l, hi l, rfl⟩
  obtain ⟨d₀, hd₀, plant⟩ := plant_marked_receiver_and_literal_collar dt sphereSpace_isClosedSurface
    (SurfaceGraphDrawing.ofGraphDrawing Γ) d₁ nonisolated' (range leaves) (slot ∘ index) leaves' attach
  refine ⟨d₀, hd₀, ?_⟩
  intro V _ G D θ t dist metric large supply cardinal separated
  have laws := vertex_tangle_distance sphereSpace_isClosedSurface metric
  obtain ⟨J, M, root, marked, disjoint, port⟩ := plant D metric large
    (fun x => laws.1 (D.vertex x)) (fun x y => laws.2.1 (D.vertex x) (D.vertex y))
    (fun x y z => laws.2.2 (D.vertex x) (D.vertex y) (D.vertex z)) supply cardinal separated
  refine ⟨J, M, root, marked, disjoint, ?_⟩
  intro i
  have h := port ⟨leaves i, mem_range_self i⟩
  simpa only [Function.comp_apply, label] using h

end Paper2.HighTangle
