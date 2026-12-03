module

public import Paper2.HighTangle.ReceiverPlanting
public import Paper2.HighTangle.WheelDiscChart
public import Paper2.HandoffLifting
import Paper2.HighTangle.AnchoredFan
import Paper2.HighTangle.CleanDiscSubdivisionIncidence
import GraphMinor.GM11.CircuitRegions
import GraphMinor.GM11.NiceStatements

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

/-- A walk disjoint from a guard ring stays inside its closed disc when
its starting point is in the interior. -/
theorem trace_inside_guard (D : SurfaceGraphDrawing SphereSpace G)
    {a b c d : V} (P : G.Walk a b) (C : G.Walk c d) {Δ : Set SphereSpace}
    (closed : IsClosed Δ) (front : frontier Δ = D.walkTrace C)
    (avoid : Disjoint (walkVertices P) (walkVertices C))
    (hin : D.vertexPoint a ∈ interior Δ) : D.walkTrace P ⊆ interior Δ := by
  let : ConnectedSpace SphereSpace := (GM11.IsSphere.isClosedSurface sphereSpace_isSphere).2
  have edges : Disjoint {e | e ∈ P.edges} {e | e ∈ C.edges} := by
    refine Set.disjoint_left.2 ?_
    intro e hp hc
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact Set.disjoint_left.1 avoid
        (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, hp, Sym2.mem_mk_left _ _⟩))
        (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, hc, Sym2.mem_mk_left _ _⟩))
  have apart : Disjoint (D.walkTrace P) (frontier Δ) := by
    rw [front, Set.disjoint_iff_inter_eq_empty]
    change (GM11.walkDrawing D.drawing (D.walk P)).U ∩
      (GM11.walkDrawing D.drawing (D.walk C)).U = ∅
    rw [D.walk_trace_inter P C edges, Set.disjoint_iff_inter_eq_empty.1 avoid, image_empty]
  have connected : IsPreconnected (D.walkTrace P) := by
    have eq : D.walkTrace P = {x | x ∈ (D.walk P).support ∨
        ∃ e ∈ (D.walk P).edges, x ∈ closure e} := Set.ext fun _ => GM11.mem_walkDrawing_U _ _
    rw [eq]
    exact (GM11.isPathConnected_walk_U _).isConnected.isPreconnected
  rcases GM11.subset_or_disjoint_of_frontier closed connected apart with sub | disj
  · intro x hx
    by_contra h
    exact Set.disjoint_left.1 apart hx ⟨subset_closure (sub hx), h⟩
  · exact (Set.disjoint_left.1 disj (D.vertex_mem_walkTrace P P.start_mem_support)
      (interior_subset hin)).elim

/-- An inward gateway certifies the side of the guard occupied by an entire
connected part of the planted receiver, including the traces of all walks
within its bags. This applies to arbitrary embeddings of the planted model. -/
theorem receiver_bags_inside_guard (D : SurfaceGraphDrawing SphereSpace G)
    {R : Type} {K : SimpleGraph R} (M : MinorModel K G) (U : Set R)
    (connected : (K.induce U).Connected) {c d : V} (C : G.Walk c d)
    {Δ : Set SphereSpace} (closed : IsClosed Δ) (front : frontier Δ = D.walkTrace C)
    (apart : ∀ r ∈ U, Disjoint (walkVertices C) (M.bag r))
    {gateway : V} (inside : D.vertexPoint gateway ∈ interior Δ)
    {slot : R} (hslot : slot ∈ U)
    (contact : ∃ x ∈ M.bag slot, G.Adj gateway x) :
    (∀ x ∈ M.liftSet U, D.vertexPoint x ∈ interior Δ) ∧
    ∀ {x y : V} (P : G.Walk x y), walkVertices P ⊆ M.liftSet U →
      D.walkTrace P ⊆ interior Δ := by
  have unionApart : Disjoint (M.liftSet U) (walkVertices C) := by
    refine Set.disjoint_left.2 ?_
    rintro z ⟨r, hr, hz⟩ hC
    exact Set.disjoint_left.1 (apart r hr) hC hz
  obtain ⟨x, hx, ex⟩ := contact
  have hxU : x ∈ M.liftSet U := ⟨slot, hslot, hx⟩
  have hxC : x ∉ walkVertices C := fun h => Set.disjoint_left.1 unionApart hxU h
  have hgC : gateway ∉ walkVertices C := by
    intro h
    have hFront : D.vertexPoint gateway ∈ frontier Δ :=
      front.symm ▸ D.vertex_mem_walkTrace C h
    exact hFront.2 inside
  have edgeApart : Disjoint (walkVertices ex.toWalk) (walkVertices C) := by
    refine Set.disjoint_left.2 ?_
    intro z hz hC
    change z ∈ [gateway, x] at hz
    rcases List.mem_cons.1 hz with rfl | h
    · exact hgC hC
    · exact hxC (List.mem_singleton.1 h ▸ hC)
  have xInside : D.vertexPoint x ∈ interior Δ :=
    trace_inside_guard D ex.toWalk C closed front edgeApart inside
      (D.vertex_mem_walkTrace ex.toWalk ex.toWalk.end_mem_support)
  have conn := connected_liftSet M connected
  have allInside (y : V) (hy : y ∈ M.liftSet U) : D.vertexPoint y ∈ interior Δ := by
    obtain ⟨W⟩ := conn.preconnected ⟨x, hxU⟩ ⟨y, hy⟩
    let f := (SimpleGraph.Embedding.induce (G := G) (M.liftSet U)).toHom
    let P : G.Walk x y := W.map f
    have hP : walkVertices P ⊆ M.liftSet U := by
      intro z hz
      change z ∈ (W.map f).support at hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨v, _, rfl⟩ := hz
      exact v.2
    exact trace_inside_guard D P C closed front (unionApart.mono_left hP) xInside
      (D.vertex_mem_walkTrace P P.end_mem_support)
  exact ⟨allInside, fun P hP => trace_inside_guard D P C closed front
    (unionApart.mono_left hP) (allInside _ (hP P.start_mem_support))⟩

end Paper2.HighTangle
