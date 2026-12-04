module

public import Paper2.Integration.SurfaceDrawings
import GraphMinor.GM17.Section2
import GraphMinor.Surface.DiscFan

@[expose] public section

namespace Paper2.Integration

open GraphMinor GM10 GM14 GM17 Surface SimpleGraph Set HighTangle

/-- The labelled arrangement produced by Dvořák–Thomas (28). The
segregation and the conformal skeleton minor retain the host orientation. -/
structure CappedArrangement {V : Type} [Finite V] (G : SimpleGraph V) (η : ℕ)
    (T : Set (Hypergraph V (Sym2 V) × Hypergraph V (Sym2 V))) where
  apices : Set V
  portrayal : Portrayal ((asHypergraph G).deleteVertices apices)
  width : ℕ
  Space : Type
  [topology : TopologicalSpace Space]
  [hausdorff : T2Space Space]
  cap : GM19.IsCappedSurface portrayal.S Space
  surfaceModel : ∃ b ≤ 2, Nonempty (Space ≃ₜ SurfaceModel 0 b 0)
  excludesDrawing : ¬ CanBeDrawn Space (asHypergraph (clique 7))
  segregation : ExtDT2014.CappedLinkedSegregation portrayal cap
    (deleteVerticesTangle (asHypergraph G) apices T η) width
  drawing : Drawing Space
  vertices : drawing.V = cap.emb '' portrayal.Γ.N
  order : ℕ
  ordinaryVertices : drawing.V = (⋃ c : ExtDT2014.InternalPortrayalCell portrayal,
    segregation.point '' ExtDT2014.portrayalPartBoundary portrayal (.inl c))
  ordinaryEdges : ∀ e ∈ drawing.E,
    ∃ (c : ExtDT2014.InternalPortrayalCell portrayal) (L : Set portrayal.S) (u v : portrayal.S),
      portrayal.Γ.IsGap c.val L u v ∧ e = cap.emb '' (L \ portrayal.Γ.N) ∧
      closure e ∩ drawing.V = {segregation.point (portrayal.nodeVertex u),
        segregation.point (portrayal.nodeVertex v)} ∧ e ⊆ segregation.disc (some (.inl c))
  ordinaryGaps : ∀ (c : ExtDT2014.InternalPortrayalCell portrayal) u,
    u ∈ tilde c.val → ∀ v ∈ tilde c.val, u ≠ v →
    ∃! L, portrayal.Γ.IsGap c.val L u v ∧ cap.emb '' (L \ portrayal.Γ.N) ∈ drawing.E
  orientation : Set (Hypergraph Space (Set Space) × Hypergraph Space (Set Space))
  dist : Set Space → Set Space → ℕ
  metric : HasTangleMetric drawing order orientation dist
  minor : MinorModel drawing.toGraph.toSimpleGraph ((asHypergraph G).deleteVertices apices).skeleton
  retains : ∀ v (hv : v ∈ portrayal.Γ.N), portrayal.nodeVertex v ∈
    minor.bag ⟨cap.emb v, show cap.emb v ∈ drawing.V from vertices.symm ▸ mem_image_of_mem _ hv⟩
  representatives : ExtDT2014.DrawingEdgeRepresentatives drawing minor
  representatives_injective : Function.Injective representatives.edge
  conformal : ExtDT2014.DrawingMinorConformal representatives order
    (deleteVerticesTangle (asHypergraph G) apices T η) orientation
  vortexFace : ExtDT2014.exceptionalPortrayalParts portrayal → drawing.R
  vortexFace_injective : Function.Injective vortexFace
  vortexInterior : ∀ i, discInt (segregation.disc i.val) ⊆ (vortexFace i).val

theorem exists_cappedArrangement :
    ∃ p k : ℕ, ∀ φ : ℕ → ℕ, ∃ Θ α : ℕ, α < Θ ∧
      ∀ {V : Type} [Finite V] (G : SimpleGraph V) (η : ℕ)
        (T : Set (Hypergraph V (Sym2 V) × Hypergraph V (Sym2 V))),
        IsTangle (asHypergraph G) η T → Θ ≤ η → ¬ HasK7Minor G →
        ∃ A : CappedArrangement G η T, A.width ≤ p ∧
          (ExtDT2014.exceptionalPortrayalParts A.portrayal).ncard ≤ k ∧
          A.apices.ncard ≤ α ∧ φ A.apices.ncard ≤ A.order ∧
          ∀ i j, i ≠ j → A.order ≤ A.dist (A.vortexFace i).val (A.vortexFace j).val := by
  obtain ⟨p, k, h⟩ := ExtDT2014.DT2014_28
  refine ⟨p, k, fun φ => ?_⟩
  obtain ⟨α, Θ, hα, h⟩ := h φ
  refine ⟨Θ, α, hα, ?_⟩
  intro V _ G η T hT hΘ hf
  obtain ⟨X, hX, π, hk, Z, topo, haus, cap, hs, hexcl, S, D, hv, m, hm, hver,
    he, hgap, T', d, hmetric, ⟨M, hroot, μ, hμ, hconf⟩, f, hf, hin, hsep⟩ :=
    h G η T hT hΘ hf
  refine ⟨{
    apices := X
    portrayal := π
    width := p
    Space := Z
    topology := topo
    hausdorff := haus
    cap := cap
    surfaceModel := hs
    excludesDrawing := hexcl
    segregation := S
    drawing := D
    vertices := hv
    order := m
    ordinaryVertices := hver
    ordinaryEdges := he
    ordinaryGaps := hgap
    orientation := T'
    dist := d
    metric := hmetric
    minor := M
    retains := hroot
    representatives := μ
    representatives_injective := hμ
    conformal := hconf
    vortexFace := f
    vortexFace_injective := hf
    vortexInterior := hin }, le_rfl, hk, hX, hm, hsep⟩

/-- Every skeleton edge has two distinct ends, even when it is parallel
to an edge of another society. -/
theorem CappedArrangement.edgeEnds {V : Type} [Finite V] {G : SimpleGraph V}
    {η T} (A : CappedArrangement G η T) :
    letI := A.topology
    ∀ e : A.drawing.E, ∃ x y : A.drawing.V, x ≠ y ∧ closure e.val ∩ A.drawing.V = {x.val, y.val} := by
  let : TopologicalSpace A.Space := A.topology
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  intro e
  obtain ⟨_, _, u, v, hgap, _, hend, _⟩ := A.ordinaryEdges e.val e.property
  rw [A.segregation.point_eq u hgap.left_mem_N, A.segregation.point_eq v hgap.right_mem_N] at hend
  exact ⟨⟨A.cap.emb u, A.vertices.symm ▸ mem_image_of_mem _ hgap.left_mem_N⟩,
    ⟨A.cap.emb v, A.vertices.symm ▸ mem_image_of_mem _ hgap.right_mem_N⟩,
    fun h => hgap.2.1.ne' (A.cap.isEmbedding.injective (congrArg Subtype.val h)), hend⟩

/-- The skeleton model in the induced graph after deletion of the original
apices. Each branch set has a retained portrayal vertex, so the isolated
vertices of the ambient hypergraph skeleton cannot supply any of its bags. -/
def CappedArrangement.minorAfterDeletingApices {V : Type} [Finite V] {G : SimpleGraph V}
    {η T} (A : CappedArrangement G η T) :
    letI := A.topology
    MinorModel A.drawing.toGraph.toSimpleGraph (delete G A.apices) := by
  letI := A.topology
  let B := (asHypergraph G).deleteVertices A.apices
  have hostAdj {x y} (h : B.skeleton.Adj x y) : G.Adj x y := by
    obtain ⟨hne, e, hx, hy⟩ := h
    have hx' : (Graph.ofSimpleGraph G).Inc e x := hx.1
    have hy' : (Graph.ofSimpleGraph G).Inc e y := hy.1
    obtain ⟨z, hz⟩ := hx'
    exact (Graph.ofSimpleGraph_adj_iff x y).mp
      ⟨e, (hy'.eq_or_eq_of_isLink hz).resolve_left hne.symm ▸ hz⟩
  have retained (i : A.drawing.V) : ∃ x ∈ A.minor.bag i, x ∉ A.apices := by
    obtain ⟨c, x, hx, he⟩ := mem_iUnion.mp (A.ordinaryVertices.subset i.property)
    obtain ⟨v, hv, rfl⟩ := (A.portrayal.mem_gammaImage_iff.mp hx)
    have hvN := ExtDT2014.portrayalPartNodes_subset A.portrayal (.inl c) hv.1
    have hlabel : (⟨A.cap.emb v, A.vertices.symm ▸ mem_image_of_mem _ hvN⟩ :
        A.drawing.V) = i :=
      Subtype.ext ((A.segregation.point_eq v hvN).symm.trans he)
    have hxG := (A.segregation.graph_le (some (.inl c))).1
      (A.segregation.boundary_subset (some (.inl c)) hx)
    exact ⟨_, hlabel ▸ A.retains v hvN, hxG.2⟩
  have outside (i : A.drawing.V) {x : V} (hx : x ∈ A.minor.bag i) : x ∉ A.apices := by
    intro hA
    obtain ⟨a, ha, haA⟩ := retained i
    obtain ⟨P⟩ := (A.minor.connected i).preconnected ⟨x, hx⟩ ⟨a, ha⟩
    have hne : (⟨x, hx⟩ : A.minor.bag i) ≠ ⟨a, ha⟩ := by
      intro h
      have he : x = a := congrArg Subtype.val h
      exact haA (he ▸ hA)
    have hadj := Walk.adj_snd (p := P) (Walk.not_nil_of_ne hne)
    change B.skeleton.Adj x P.snd.val at hadj
    obtain ⟨_, e, he, _⟩ := hadj
    exact (B.vertex_mem_of_inc he).2 hA
  let bag (i : A.drawing.V) : Set ↥(A.apicesᶜ) := Subtype.val ⁻¹' A.minor.bag i
  refine ⟨bag, ?_, fun i j hij => (A.minor.disjoint hij).preimage _, ?_⟩
  · intro i
    let f : B.skeleton.induce (A.minor.bag i) →g (delete G A.apices).induce (bag i) :=
      ⟨fun x => ⟨⟨x.val, outside i x.property⟩, x.property⟩, fun h => hostAdj h⟩
    obtain ⟨x, hx, hxa⟩ := retained i
    let : Nonempty (bag i) := ⟨⟨⟨x, hxa⟩, hx⟩⟩
    refine ⟨fun y z => ?_⟩
    obtain ⟨P⟩ := (A.minor.connected i).preconnected ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩
    exact ⟨P.map f⟩
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := A.minor.contact hij
    exact ⟨⟨x, outside i hx⟩, hx, ⟨y, outside j hy⟩, hy, hostAdj hxy⟩

/-- The high-tangle projection reads the bounds from the arrangement
while retaining the full data for the surface reduction and surgery. -/
def cappedArrangementProjection : ArrangementProjection where
  Arrangement G T := CappedArrangement G T.order T.orientation
  originalApices A := A.apices
  respectfulOrder A := A.order
  isSphere A := @IsSphere A.Space A.topology
  typeBound A p k := A.width ≤ p ∧ (ExtDT2014.exceptionalPortrayalParts A.portrayal).ncard ≤ k
  vorticesSeparated A r := ∀ i j, i ≠ j → r ≤ A.dist (A.vortexFace i).val (A.vortexFace j).val
  vorticesSeparated_mono := by
    intro _ _ _ _ _ _ h hs i j hij
    exact h.trans (hs i j hij)

theorem dt2014_28_projection : DT2014_28_projection cappedArrangementProjection := by
  obtain ⟨p, k, h⟩ := exists_cappedArrangement
  refine ⟨k, max 1 p, le_max_left _ _, fun φ _ _ => ?_⟩
  obtain ⟨Θ, α, hα, h⟩ := h φ
  refine ⟨Θ, α, hα, ?_⟩
  intro n G T hΘ hf
  obtain ⟨A, hp, hk, hA, hφ, hsep⟩ := h G T.order T.orientation T.isTangle hΘ hf
  exact ⟨A, ⟨hp.trans (le_max_right _ _), hk⟩, hA, hφ, fun i j hij => hφ.trans (hsep i j hij)⟩

end Paper2.Integration
