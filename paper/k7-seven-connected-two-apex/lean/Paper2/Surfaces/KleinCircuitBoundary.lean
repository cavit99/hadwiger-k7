module

public import Paper2.Surfaces.KleinBridgeRealisation
import GraphMinor.GM11.EvenCircuit
import GraphMinor.GM11.Separate

/-! Read a labelled combinatorial circuit as a geometric circle. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Topology GM11
open scoped Classical

variable {s : SurfaceKind} {V : Type} {G : SimpleGraph V}
  (D : SimpleDrawing s G)

private theorem SimpleDrawing.drawn_link {x y : V} (h : G.Adj x y) :
    D.drawing.toGraph.IsLink (D.edge ⟨s(x,y),h⟩).val (D.vertex x).val (D.vertex y).val := by
  let e : G.edgeSet := ⟨s(x,y),h⟩
  refine ⟨(D.edge e).property,(D.vertex x).property,(D.vertex y).property,?_⟩
  ext w
  constructor
  · rintro ⟨hw,hv⟩
    obtain ⟨z,hz⟩ := D.vertex.surjective ⟨w,hv⟩
    have he : (D.vertex z).val = w := congrArg Subtype.val hz
    have hInc := (D.incident z e).mp (he.symm ▸ hw)
    rcases Sym2.mem_iff.mp hInc with rfl | rfl
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  · rintro (rfl | rfl)
    · exact ⟨(D.incident x e).mpr (Sym2.mem_mk_left ..),(D.vertex x).property⟩
    · exact ⟨(D.incident y e).mpr (Sym2.mem_mk_right ..),(D.vertex y).property⟩

private def SimpleDrawing.drawn_walk (P : SimpleDrawing s G) : ∀ {x y : V}, G.Walk x y →
    GraphWalk P.drawing.toGraph (P.vertex x).val (P.vertex y).val
  | _, _, .nil => .nil (P.vertex _).property
  | _, _, .cons h p => .cons (P.drawn_link h) (drawn_walk P p)

private theorem SimpleDrawing.drawn_walk_support {x y : V} (p : G.Walk x y) :
    (D.drawn_walk p).support = p.support.map (fun z => (D.vertex z).val) := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [drawn_walk, GraphWalk.support, Walk.support_cons, List.map_cons, ih]

private noncomputable def SimpleDrawing.edge_trace (e : Sym2 V) : Set s.Space :=
  if he : e ∈ G.edgeSet then (D.edge ⟨e,he⟩).val else ∅

private theorem SimpleDrawing.drawn_walk_edges {x y : V} (p : G.Walk x y) :
    (D.drawn_walk p).edges = p.edges.map D.edge_trace := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [drawn_walk, GraphWalk.edges, Walk.edges_cons, List.map_cons, ih, edge_trace,
      dite_eq_left (show s(_,_) ∈ G.edgeSet from h)]

private theorem SimpleDrawing.edge_trace_injOn :
    InjOn D.edge_trace G.edgeSet := by
  intro e he e' he' h
  simp only [edge_trace,dite_eq_left he,dite_eq_left he'] at h
  exact congrArg Subtype.val (D.edge.injective (Subtype.ext h))

/-- The union of the closed arcs of a combinatorial circuit is a
topological circle in a simple drawing. -/
theorem SimpleDrawing.isOArc_circuit_boundary [T2Space s.Space] {C : G.Subgraph}
    (hC : HegdeThomas.IsCircuit C) :
    IsOArc (⋃ e : G.edgeSet, ⋃ (_ : e.val ∈ C.edgeSet), closure (D.edge e).val) := by
  obtain ⟨x,p,hCycle,rfl⟩ := hC
  let W := D.drawn_walk p
  have hVertInj : Function.Injective fun z => (D.vertex z).val :=
    Subtype.val_injective.comp D.vertex.injective
  have hW : W.IsSimpleClosed := by
    unfold GraphWalk.IsSimpleClosed W
    rw [D.drawn_walk_support, D.drawn_walk_edges, ← List.map_tail]
    exact ⟨hCycle.support_nodup.map hVertInj, hCycle.1.1.edges_nodup.map_on fun e he e' he' h =>
      D.edge_trace_injOn (p.edges_subset_edgeSet he) (p.edges_subset_edgeSet he') h⟩
  have hp : 0 < W.length := by
    change 0 < (D.drawn_walk p).edges.length
    rw [D.drawn_walk_edges, List.length_map, Walk.length_edges]
    exact Nat.pos_of_ne_zero (fun he => hCycle.not_nil (Walk.length_eq_zero_iff.mp he))
  have hU : (walkDrawing D.drawing W).U =
      ⋃ e : G.edgeSet, ⋃ (_ : e.val ∈ p.toSubgraph.edgeSet), closure (D.edge e).val := by
    ext z
    rw [mem_walkDrawing_U, D.drawn_walk_support, D.drawn_walk_edges]
    simp only [mem_iUnion, List.mem_map]
    constructor
    · rintro (⟨v,hv,rfl⟩ | ⟨e,⟨a,ha,rfl⟩,hz⟩)
      · obtain ⟨e,he,hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hCycle.not_nil).mp hv
        exact ⟨⟨e,p.edges_subset_edgeSet he⟩,p.mem_edges_toSubgraph.mpr he,
          (D.incident v _).mpr hve⟩
      · have hEdge := p.edges_subset_edgeSet ha
        rw [edge_trace,dite_eq_left hEdge] at hz
        exact ⟨⟨a,hEdge⟩,p.mem_edges_toSubgraph.mpr ha,hz⟩
    · rintro ⟨e,he,hz⟩
      exact Or.inr ⟨(D.edge e).val,⟨e.val,p.mem_edges_toSubgraph.mp he,by
        simp [edge_trace,e.property]⟩,hz⟩
  rw [← hU]
  exact GM11.IsCircuit.isOArc_U (isCircuit_walkDrawing D.drawing hW hp)

end Paper2.Surfaces
