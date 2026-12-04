module

public import Paper2.ExtDT2014.DrawingMinor
public import GraphMinor.GM16.Section4Proof
import Paper2.Elementary
import GraphMinor.GM14.PieceDrawing

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.Surface

/-- The subdivision supplied by a spherical span is a minor with an
empty exceptional set. Its vertex placement retains the span map. -/
theorem minor_of_spanEmbedding {V S : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {D : Drawing S} (η : GM14.SpanEmbedding D (Graph.ofSimpleGraph G)) :
    IsMinor D.toGraph.toSimpleGraph (delete G ∅) := by
  obtain ⟨e, _, _⟩ := η.exists_iso
  let iso := simpleIsoOfGraphIso e
  let f : η.imageGraph.toSimpleGraph →g delete G ∅ :=
    ⟨fun x => ⟨x.val, by simp⟩, by
      intro x y hxy
      obtain ⟨_, f, hf⟩ := hxy
      exact (Graph.ofSimpleGraph_adj_iff x.val y.val).mp ⟨f, hf.mono η.imageGraph_le⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : ↥((∅ : Set V)ᶜ) => z.val) h)
  exact ⟨MinorModel.ofHom (f.comp iso.toHom) (hf.comp iso.injective)⟩

private theorem loopless_of_spanEmbedding {V S : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {D : Drawing S} (η : GM14.SpanEmbedding D (Graph.ofSimpleGraph G)) :
    ∀ e x, ¬ D.toGraph.IsLink e x x := by
  obtain ⟨ι, _, _⟩ := η.exists_iso
  intro e x he
  let v : D.toGraph.vertexSet := ⟨x, he.left_mem⟩
  let f : D.toGraph.edgeSet := ⟨e, he.edge_mem⟩
  have hl := ((ι.isLink_iff f v v).mp he).mono η.imageGraph_le
  exact ((Graph.ofSimpleGraph_adj_iff _ _).mp ⟨_, hl⟩).ne rfl

/-- Graph Minors XVI (4.2) gives the spherical drawing and respectful
tangle required by the surface-elimination projection, with no apices.
The original tangle and its control of the drawing are retained in the span. -/
theorem exists_sphericalSpan_minor (r : ℕ) (hr : 1 ≤ r) :
    ∃ Θ : ℕ, 1 ≤ Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V) (η : ℕ)
      (T : Set (Hypergraph V (Sym2 V) × Hypergraph V (Sym2 V))),
      GM10.IsTangle (asHypergraph G) η T → Θ ≤ η →
      ∀ (S : Type) [TopologicalSpace S] [T2Space S],
        IsClosedSurface S → ConnectedSpace S → IsSphere S →
        ∃ (D : Drawing S) (e : GM14.SpanEmbedding D (Graph.ofSimpleGraph G)) (θ : ℕ)
          (U : Set (Hypergraph S (Set S) × Hypergraph S (Set S))),
          r ≤ θ ∧ GM15.IsSigmaSpan (Graph.ofSimpleGraph G) D e η θ T U ∧
          IsMinor D.toGraph.toSimpleGraph (delete G ∅) := by
  obtain ⟨Θ, hΘ, h⟩ := GM16.theorem_4_2_proof.{0, 0, 0} r hr
  refine ⟨Θ, hΘ, ?_⟩
  intro V _ G η T hT hη S _ _ hS hconn hSphere
  obtain ⟨D, e, θ, U, hord, hspan⟩ :=
    h (Graph.ofSimpleGraph G) η T ⟨Set.finite_univ, Set.toFinite _, hT⟩ hη S hS hconn hSphere
  exact ⟨D, e, θ, U, hord, hspan, minor_of_spanEmbedding e⟩

/-- The surface-elimination interface only asks for a cellular minor drawing
and a high-order respectful tangle. Graph Minors XVI (4.2) supplies these on
the sphere, with the exceptional set chosen to be empty. -/
theorem exists_surfaceEliminationSkeleton (φ : ℕ → ℕ) (hφ : 1 ≤ φ 0)
    (S : Type) [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S)
    (hconn : ConnectedSpace S) (hsphere : IsSphere S) :
    ∃ Θ : ℕ, 0 < Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V) (η : ℕ)
      (T : Set (Hypergraph V (Sym2 V) × Hypergraph V (Sym2 V))),
      GM10.IsTangle (asHypergraph G) η T → Θ ≤ η →
      ∃ (D : Drawing S) (θ : ℕ)
        (U : Set (Hypergraph S (Set S) × Hypergraph S (Set S))),
        φ 0 ≤ θ ∧ (∀ e x, ¬ D.toGraph.IsLink e x x) ∧
        GM14.IsRespectfulDrawingTangle D θ U ∧ IsMinor D.toGraph.toSimpleGraph (delete G ∅) := by
  obtain ⟨Θ, hΘ, span⟩ := exists_sphericalSpan_minor (φ 0) hφ
  refine ⟨Θ, hΘ, ?_⟩
  intro V _ G η T hT hη
  obtain ⟨D, e, θ, U, hord, hspan, hminor⟩ := span G η T hT hη S hS hconn hsphere
  exact ⟨D, θ, U, hord, loopless_of_spanEmbedding e, hspan.isRespectful, hminor⟩

end Paper2.ExtDT2014
