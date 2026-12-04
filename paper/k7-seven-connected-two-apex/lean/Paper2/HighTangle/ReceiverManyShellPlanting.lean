module

public import Paper2.HighTangle.ReceiverManyShellDegrees
public import Paper2.HighTangle.CleanDiscMetric
import Paper2.HighTangle.PlaneSphereDrawing

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface

variable {n q : ℕ} {I U : Type}

/-- A single respectful threshold plants all marked catalogue copies and
their shared subcubic collar in the same drawing. Each inward leaf
retains its adjacency to its prescribed receiver bag. -/
theorem plant_receiver_many_shells [Finite I] [Finite U] (hole : I → WallRectangle n)
    (column : I → Fin q ↪ ℕ) (left : ∀ i j, (hole i).left + 1 < column i j)
    (right : ∀ i j, column i j < (hole i).right)
    (sep : Pairwise fun i j => (hole i).right < (hole j).left ∨ (hole j).right < (hole i).left)
    (odd : ∀ i j, ¬ Even (column i j + (hole i).top.val))
    {K : SimpleGraph U} (catalogue : I → PlaneEmbedding K univ) (slot : Fin q ↪ U)
    (below : ∀ i z, z ∈ (catalogue i).U → z ∈ (hole i).holePlane ∧ z.im ≤ ((hole i).top.val : ℝ) - 1 / 2)
    (atSlot : ∀ i j, (catalogue i).pt (slot j) = ⟨column i j, ((hole i).top.val : ℝ) - 1 / 2⟩)
    (dt : DT2014_27) :
    let C := ↥(receiverMultiOutside hole) ⊕ (I × Fin q)
    let rank : C ≃ Fin (Nat.card C) := Finite.equivFinOfCardEq rfl
    let order : LinearOrder C := LinearOrder.lift' rank rank.injective
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      (D : SurfaceGraphDrawing SphereSpace G) {θ : ℕ}
      {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
      {dist : Set SphereSpace → Set SphereSpace → ℕ}, GM14.HasTangleMetric D.drawing θ t dist →
      d ≤ θ → ∀ supply : Set V, Nat.card (I × U) ≤ supply.ncard →
        Separated (fun x y => dist {D.vertexPoint x} {D.vertexPoint y}) (2 * d + 1) supply →
        ∃ (J : @TemplateSubdivision C V order (receiverManyCollar hole column left right sep) G)
          (M : MinorModel (receiverCopiesGraph I K) G) (root : (I × U) ↪ V),
          (∀ u, root u ∈ supply ∧ root u ∈ M.bag u) ∧
          (∀ u, Disjoint J.support (M.bag u)) ∧
          ∀ i j, ∃ x ∈ M.bag (i, slot j), G.Adj (J.vertex (receiverManyLeaf hole q (i, j))) x := by
  intro C rank order
  let : LinearOrder C := order
  let collar := receiverManyCollar hole column left right sep
  let leaves := receiverManyLeaf hole q
  let R := receiverCopiesGraph I K
  let contact := receiverManySlot I slot
  let H := receiverMatchedSum collar R leaves contact
  obtain ⟨plane, _, _, _⟩ := receiver_many_shell_placement hole column left right sep catalogue slot below atSlot
  obtain ⟨e⟩ := sphereSpace_isSphere
  obtain ⟨j, hj, _⟩ := exists_plane_chart_omitting sphereSpace_isSphere (e.symm OnePoint.infty)
  obtain ⟨Γ, _, _⟩ := drawing_of_plane_embedding_in_chart (G := H) plane j hj.isEmbedding
  obtain ⟨deg, nonisolated, leafDegree⟩ := receiver_matched_leaves_degrees
    (receiverMultiShell hole) (receiverMultiGateway hole column left right sep) (receiverMultiShell_degree hole)
    (receiverMultiGateway_degree hole column left right sep odd) (receiverMultiShell_nonisolated hole sep)
  have hL : ∀ l : range leaves, ∃ i, leaves i = l.val := fun l => l.property
  choose index hi using hL
  have label (i : I × Fin q) : index ⟨leaves i, mem_range_self i⟩ = i :=
    leaves.injective (hi ⟨leaves i, mem_range_self i⟩)
  have leftGraph : H.comap Sum.inl = collar := by ext u v; rfl
  have d₁ (c : C) : Paper2.degree (H.comap Sum.inl) c ≤ 3 := leftGraph.symm ▸ deg c
  have nonisolated' (c : C) : ∃ v, (H.comap Sum.inl).Adj c v := leftGraph.symm ▸ nonisolated c
  have leaves' (l : range leaves) : Paper2.degree (H.comap Sum.inl) l.val ≤ 1 := by
    rw [leftGraph, ← hi l]
    exact leafDegree (index l)
  have attach (l : range leaves) : H.Adj (Sum.inl l.val) (Sum.inr (contact (index l))) :=
    ⟨index l, hi l, rfl⟩
  obtain ⟨d₀, hd₀, plant⟩ := plant_marked_receiver_and_literal_collar dt sphereSpace_isClosedSurface
    (SurfaceGraphDrawing.ofGraphDrawing Γ) d₁ nonisolated' (range leaves) (contact ∘ index) leaves' attach
  refine ⟨d₀, hd₀, ?_⟩
  intro V _ G D θ t dist metric large supply cardinal separated
  have laws := vertex_tangle_distance sphereSpace_isClosedSurface metric
  obtain ⟨J, M, root, marked, disjoint, port⟩ := plant D metric large
    (fun x => laws.1 (D.vertex x)) (fun x y => laws.2.1 (D.vertex x) (D.vertex y))
    (fun x y z => laws.2.2 (D.vertex x) (D.vertex y) (D.vertex z)) supply cardinal separated
  refine ⟨J, M, root, marked, disjoint, ?_⟩
  intro i j
  have h := port ⟨leaves (i, j), mem_range_self (i, j)⟩
  change ∃ x ∈ M.bag (contact (i, j)), G.Adj (J.vertex (leaves (i, j))) x
  simpa only [Function.comp_apply, label] using h

end Paper2.HighTangle
