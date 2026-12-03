module

public import Paper2.Surfaces.Drawings

/-! The incidence and boundary argument for the designated faces in
Proposition 3.4. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set Topology

private theorem closure_subset_of_inside_vertex {X : Type} [TopologicalSpace X]
    {edge Δ : Set X} {x : X} (hΔ : IsClosed Δ) (hconn : IsPreconnected edge)
    (hd : Disjoint edge (frontier Δ)) (hx : x ∈ closure edge)
    (hin : x ∈ interior Δ) : closure edge ⊆ Δ := by
  have hcover : edge ⊆ interior Δ ∪ interior Δᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun _ hy hy' => Set.disjoint_left.mp hd hy hy'
  have hi : Disjoint (interior Δ) (interior Δᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases IsPreconnected.subset_or_subset isOpen_interior isOpen_interior hi hcover hconn with
    hinside | houtside
  · exact closure_minimal (hinside.trans interior_subset) hΔ
  · have hd' : Disjoint (interior Δ) edge := hi.mono_right houtside
    exact (Set.disjoint_left.mp (hd'.closure_right isOpen_interior) hin hx).elim

/-- The remaining drawing carries literal host edges on a subset of the
host vertices. -/
structure LiteralDrawing {V : Type} (G : SimpleGraph V) (s : SurfaceKind) where
  vertices : Set V
  graph : SimpleGraph vertices
  literal : ∀ ⦃x y⦄, graph.Adj x y → G.Adj x.val y.val
  drawing : SimpleDrawing s graph

namespace LiteralDrawing

variable {V : Type} {G : SimpleGraph V} {s : SurfaceKind} (Q : LiteralDrawing G s)

/-- Edges of the host absent from the literal drawing can be incident with
a drawn vertex only on the closure of one of the designated faces, after
the major apices have been removed. -/
def IncidenceOutsideFaces (major : Set V) (designated : Set (Set s.Space)) : Prop :=
  ∀ (x : Q.vertices) (y : V), x.val ∉ major → y ∉ major → G.Adj x.val y →
    (∀ f ∈ designated, (Q.drawing.vertex x).val ∉ closure f) →
    ∃ z : Q.vertices, z.val = y ∧ Q.graph.Adj x z

/-- If the boundary of the disc traces a union of closed edge arcs,
each open edge is either used in full or disjoint from the boundary. -/
theorem boundary_uses_whole_edges {Δ : Set s.Space} {boundary : Set Q.graph.edgeSet}
    (hBoundary : frontier Δ = ⋃ e ∈ boundary, closure (Q.drawing.edge e).val) :
    ∀ e : Q.graph.edgeSet, (Q.drawing.edge e).val ⊆ frontier Δ ∨
      Disjoint (Q.drawing.edge e).val (frontier Δ) := by
  classical
  intro e
  by_cases he : e ∈ boundary
  · left
    intro x hx
    rw [hBoundary]
    exact mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨he, subset_closure hx⟩⟩
  · right
    refine Set.disjoint_left.2 ?_
    intro x hx hFront
    rw [hBoundary] at hFront
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hFront
    have hnV : x ∉ Q.drawing.drawing.V := ((Q.drawing.edge e).property.2.1 hx).2
    have hxOld : x ∈ (Q.drawing.edge f).val := by
      rw [← Q.drawing.drawing.closure_diff_V (Q.drawing.edge f).property]
      exact ⟨hxf, hnV⟩
    have heq := Q.drawing.drawing.edge_eq_of_mem
      (Q.drawing.edge e).property (Q.drawing.edge f).property hx hxOld
    exact he ((Q.drawing.edge.injective (Subtype.ext heq)).symm ▸ hf)

/-- Every edge incident with a strictly interior vertex of a disc avoiding
the designated faces is a literal edge drawn entirely in the disc.
The boundary hypothesis says that each open edge is either used by the
boundary cycle or disjoint from it. -/
theorem designated_face_preservation {major : Set V} {designated : Set (Set s.Space)}
    (hInc : Q.IncidenceOutsideFaces major designated)
    {Δ : Set s.Space} (hClosed : IsClosed Δ)
    (hBoundary : ∀ e : Q.graph.edgeSet,
      (Q.drawing.edge e).val ⊆ frontier Δ ∨ Disjoint (Q.drawing.edge e).val (frontier Δ))
    (hAvoid : ∀ f ∈ designated, Disjoint Δ f)
    (x : Q.vertices) {y : V} (hx : (Q.drawing.vertex x).val ∈ interior Δ)
    (hxMajor : x.val ∉ major) (hyMajor : y ∉ major) (hxy : G.Adj x.val y) :
    ∃ (z : Q.vertices) (h : Q.graph.Adj x z), z.val = y ∧
      closure (Q.drawing.edge ⟨s(x, z), h⟩).val ⊆ Δ := by
  have hAway : ∀ f ∈ designated, (Q.drawing.vertex x).val ∉ closure f := by
    intro f hf
    have hd : Disjoint (interior Δ) f := (hAvoid f hf).mono_left interior_subset
    exact Set.disjoint_left.mp (hd.closure_right isOpen_interior) hx
  obtain ⟨z, rfl, hz⟩ := hInc x y hxMajor hyMajor hxy hAway
  refine ⟨z, hz, rfl, ?_⟩
  let e : Q.graph.edgeSet := ⟨s(x, z), hz⟩
  have hVertex : (Q.drawing.vertex x).val ∈ closure (Q.drawing.edge e).val :=
    (Q.drawing.incident x e).2 (Sym2.mem_mk_left x z)
  obtain hOn | hOff := hBoundary e
  · exact closure_minimal (hOn.trans (frontier_subset_closure.trans (show closure Δ ⊆ Δ by rw [hClosed.closure_eq]))) hClosed
  · have hPath : IsPathConnected (Q.drawing.edge e).val :=
      (Q.drawing.edge e).property.2.2.1
    exact closure_subset_of_inside_vertex hClosed
      (IsConnected.isPreconnected (IsPathConnected.isConnected hPath)) hOff hVertex hx

end LiteralDrawing

end Paper2.Surfaces
