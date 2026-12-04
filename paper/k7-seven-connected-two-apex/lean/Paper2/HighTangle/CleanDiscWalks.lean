module

public import Paper2.HighTangle.RootedPlanting
public import GraphMinor.GM11.EvenCircuit

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor SimpleGraph Surface Set

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}

/-- The geometrical point with the prescribed vertex label. -/
def SurfaceGraphDrawing.vertexPoint (D : SurfaceGraphDrawing S G) (x : V) : S := (D.vertex x).val

theorem SurfaceGraphDrawing.vertexPoint_injective (D : SurfaceGraphDrawing S G) :
    Function.Injective D.vertexPoint := fun _ _ he => D.vertex.injective (Subtype.ext he)

/-- A drawn edge has exactly the points of its two labelled ends in its
closure. -/
theorem SurfaceGraphDrawing.isLink (D : SurfaceGraphDrawing S G) {x y : V} (h : G.Adj x y) :
    D.drawing.toGraph.IsLink (D.edge ⟨s(x, y), h⟩).val (D.vertexPoint x) (D.vertexPoint y) := by
  let e : G.edgeSet := ⟨s(x, y), h⟩
  refine ⟨(D.edge e).property, (D.vertex x).property, (D.vertex y).property, ?_⟩
  ext z
  constructor
  · rintro ⟨hcl, hz⟩
    let v := D.vertex.symm ⟨z, hz⟩
    have hv : (D.vertex v).val = z := congrArg Subtype.val (D.vertex.apply_symm_apply ⟨z, hz⟩)
    have hm : v ∈ s(x, y) := (D.incident v e).1 (hv.symm ▸ hcl)
    rcases Sym2.mem_iff.1 hm with rfl | rfl
    · exact Or.inl hv.symm
    · exact Or.inr hv.symm
  · rintro (rfl | rfl)
    · exact ⟨(D.incident x e).2 (Sym2.mem_mk_left _ _), (D.vertex x).property⟩
    · exact ⟨(D.incident y e).2 (Sym2.mem_mk_right _ _), (D.vertex y).property⟩

/-- The geometric walk traversing the edges with the given labels. -/
def SurfaceGraphDrawing.walk (D : SurfaceGraphDrawing S G) {x y : V} :
    G.Walk x y → GraphWalk D.drawing.toGraph (D.vertexPoint x) (D.vertexPoint y)
  | .nil => .nil (D.vertex x).property
  | .cons h tail => .cons (D.isLink h) (D.walk tail)

theorem SurfaceGraphDrawing.walk_support (D : SurfaceGraphDrawing S G) {x y : V} (P : G.Walk x y) :
    (D.walk P).support = P.support.map D.vertexPoint := by
  induction P with
  | nil => rfl
  | cons _ _ ih => simp only [walk, GraphWalk.support_cons, Walk.support_cons, List.map_cons, ih]

/-- The path drawing keeps all the vertex labels of the underlying walk. -/
theorem SurfaceGraphDrawing.path_subdrawing [T1Space S] (D : SurfaceGraphDrawing S G)
    {x y : V} {P : G.Walk x y} (hP : P.IsPath) :
    ∃ A : Drawing S, A.IsSubdrawing D.drawing ∧ A.IsPathBetween (D.vertexPoint x) (D.vertexPoint y) ∧
      A.V = D.vertexPoint '' {v | v ∈ P.support} := by
  have hsimple : (D.walk P).IsSimple := by
    rw [GraphWalk.IsSimple, D.walk_support]
    exact List.Nodup.map D.vertexPoint_injective hP.support_nodup
  refine ⟨GM11.walkDrawing D.drawing (D.walk P), GM11.walkDrawing_isSubdrawing _ _,
    GM11.walkDrawing_isPathBetween _ hsimple, ?_⟩
  rw [GM11.walkDrawing_V, D.walk_support]
  ext v
  exact List.mem_map

/-- The point set of an edge label, extended off the edge set for list maps. -/
noncomputable def SurfaceGraphDrawing.edgePoint (D : SurfaceGraphDrawing S G) (e : Sym2 V) : Set S :=
  open Classical in if h : e ∈ G.edgeSet then (D.edge ⟨e, h⟩).val else ∅

theorem SurfaceGraphDrawing.walk_edges (D : SurfaceGraphDrawing S G) {x y : V} (P : G.Walk x y) :
    (D.walk P).edges = P.edges.map D.edgePoint := by
  classical
  induction P with
  | nil => rfl
  | cons h _ ih =>
    simp only [walk, GraphWalk.edges_cons, Walk.edges_cons, List.map_cons, ih, edgePoint,
      dite_eq_left (G.mem_edgeSet.2 h)]

/-- A labelled graph cycle draws a circuit with the same vertex and edge
sets. The edge labels can therefore be used in genuine-disc conditions. -/
theorem SurfaceGraphDrawing.circuit_subdrawing [T1Space S] (D : SurfaceGraphDrawing S G)
    {x : V} {P : G.Walk x x} (hP : P.IsCycle) :
    ∃ C : Drawing S, C.IsSubdrawing D.drawing ∧ C.IsCircuit ∧
      C.V = D.vertexPoint '' {v | v ∈ P.support} ∧ C.E = D.edgePoint '' {e | e ∈ P.edges} := by
  classical
  have hsimple : (D.walk P).IsSimpleClosed := by
    rw [GraphWalk.IsSimpleClosed, D.walk_support, D.walk_edges, ← List.map_tail]
    refine ⟨List.Nodup.map D.vertexPoint_injective hP.support_nodup, ?_⟩
    refine hP.isTrail.edges_nodup.map_on fun e he f hf hef => ?_
    have heG := P.edges_subset_edgeSet he
    have hfG := P.edges_subset_edgeSet hf
    simp only [edgePoint, dite_eq_left heG, dite_eq_left hfG] at hef
    exact congrArg Subtype.val (D.edge.injective (Subtype.ext hef))
  have hpos : 0 < (D.walk P).length := by
    rw [GraphWalk.length, D.walk_edges, List.length_map, Walk.length_edges]
    have := hP.three_le_length
    omega
  refine ⟨GM11.walkDrawing D.drawing (D.walk P), GM11.walkDrawing_isSubdrawing _ _,
    GM11.isCircuit_walkDrawing _ hsimple hpos, ?_, ?_⟩
  · rw [GM11.walkDrawing_V, D.walk_support]
    ext v
    exact List.mem_map
  · rw [GM11.walkDrawing_E, D.walk_edges]
    ext e
    exact List.mem_map

end Paper2.HighTangle
