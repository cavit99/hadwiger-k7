module

public import Paper2.HighTangle.WheelRails
public import Paper2.HighTangle.TwoDispersedAnnulus

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface

attribute [local instance] wheelCopyOrder

variable {p : ℕ} {U V : Type} {Q : SimpleGraph U}
  {S : TemplateSubdivision (wheelCopies p) Q} {D : SurfaceGraphDrawing SphereSpace Q}
  {i : Fin p} (E : ∀ j : Fin 6, WheelEnclosure S D i j)

theorem WheelEnclosure.disc_subset_outer (j : Fin 6) : (E j).disc ⊆ (E 5).disc := by
  by_cases h : j = 5
  · subst j
    exact Subset.rfl
  · exact ((E j).nested (E 5) (by have hj := j.isLt; omega)).trans interior_subset

theorem WheelEnclosure.ring_trace_subset_outer (j : Fin 6) :
    D.walkTrace (S.liftWalk (wheelCopyRing i j)) ⊆ (E 5).disc := by
  change (S.drawnWalk D (wheelCopyRing i j)).U ⊆ (E 5).disc
  rw [← (E j).frontier_eq]
  exact (E j).isClosedDisc.isClosed.frontier_subset.trans (WheelEnclosure.disc_subset_outer E j)

/-- The named plane rings keep the same endpoints and sector order as the
planted rings in the sphere. -/
noncomputable def WheelEnclosure.planeRing (f : U ↪ V) (L : LiteralPlaneDisc D f (E 5).disc) (j : Fin 6) :
    L.graph.Walk (f (S.vertex (i, wheelRingVertex (wheelMiddle j) 0)))
      (f (S.vertex (i, wheelRingVertex (wheelMiddle j) 0))) :=
  L.liftWalk (S.liftWalk (wheelCopyRing i j)) (WheelEnclosure.ring_trace_subset_outer E j)

theorem WheelEnclosure.planeRing_isCycle {f : U ↪ V} (L : LiteralPlaneDisc D f (E 5).disc) (j : Fin 6) :
    (WheelEnclosure.planeRing E f L j).IsCycle :=
  L.liftWalk_isCycle _ _ (S.liftWalk_isCycle (wheelCopyRing_isCycle i j))

theorem WheelEnclosure.planeRing_vertices {f : U ↪ V} (L : LiteralPlaneDisc D f (E 5).disc) (j : Fin 6) :
    walkVertices (WheelEnclosure.planeRing E f L j) ⊆ L.vertices :=
  L.liftWalk_vertices _ _

theorem WheelEnclosure.planeRing_disjoint {f : U ↪ V} (L : LiteralPlaneDisc D f (E 5).disc) :
    Pairwise fun j k => Disjoint (walkVertices (WheelEnclosure.planeRing E f L j))
      (walkVertices (WheelEnclosure.planeRing E f L k)) := by
  intro j k hn
  have hV : Disjoint (walkVertices (wheelCopyRing i j)) (walkVertices (wheelCopyRing i k)) := by
    rw [wheelCopyRing_vertices, wheelCopyRing_vertices]
    exact Set.disjoint_left.2 fun _ hj hk => hn (Fin.ext (Nat.succ.inj (hj.2.symm.trans hk.2)))
  have hE := walk_edges_disjoint_of_one_vertex (wheelCopyRing i j) (wheelCopyRing i k)
    (x := (i, wheelSpine)) (fun _ h => (Set.disjoint_left.1 hV h.1 h.2).elim)
  have hQ := S.inter_liftWalks (wheelCopyRing i j) (wheelCopyRing i k) hE
  rw [Set.disjoint_iff_inter_eq_empty.1 hV, image_empty] at hQ
  refine Set.disjoint_left.2 ?_
  intro x hx hy
  change x ∈ (L.liftWalk _ (WheelEnclosure.ring_trace_subset_outer E j)).support at hx
  change x ∈ (L.liftWalk _ (WheelEnclosure.ring_trace_subset_outer E k)).support at hy
  rw [L.liftWalk_support, List.mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, he⟩ := hy
  have h : u ∈ walkVertices (S.liftWalk (wheelCopyRing i j)) ∩ walkVertices (S.liftWalk (wheelCopyRing i k)) :=
    ⟨hu, f.injective he ▸ hv⟩
  rw [hQ] at h
  exact h

theorem WheelEnclosure.planeRing_domains {f : U ↪ V} (L : LiteralPlaneDisc D f (E 5).disc) (j : Fin 6) :
    let F := L.drawing.cycleImage (WheelEnclosure.planeRing E f L j).support.dropLast
    discBd (L.chart ⁻¹' (E j).disc) = F ∧ closedInner F = L.chart ⁻¹' (E j).disc ∧
      inner F = L.chart ⁻¹' interior (E j).disc :=
  L.liftWalk_cycle_domains _ _ (S.liftWalk_isCycle (wheelCopyRing_isCycle i j))
    (E j).isClosedDisc (WheelEnclosure.disc_subset_outer E j) (E j).frontier_eq

theorem WheelEnclosure.mem_strict_planeRing {f : U ↪ V} (L : LiteralPlaneDisc D f (E 5).disc)
    (j : Fin 6) (u : U) :
    f u ∈ strictCycleVertices L.drawing (WheelEnclosure.planeRing E f L j).support.dropLast ↔
      D.vertexPoint u ∈ interior (E j).disc := by
  change f u ∈ L.vertices ∧ L.drawing.pt (f u) ∈ _ ↔ _
  rw [(WheelEnclosure.planeRing_domains E L j).2.2, mem_preimage, L.vertex_position]
  refine ⟨And.right, fun hu => ⟨?_, hu⟩⟩
  rw [L.vertices_eq]
  exact ⟨u, WheelEnclosure.disc_subset_outer E j (interior_subset hu), rfl⟩

theorem WheelEnclosure.planeRing_contains {f : U ↪ V} (L : LiteralPlaneDisc D f (E 5).disc)
    (j : Fin 6) {v : Fin p × Fin 93} (hv : v ∈ walkVertices (wheelCopyRing i j)) :
    f (S.vertex v) ∈ (WheelEnclosure.planeRing E f L j).support.dropLast := by
  let P := WheelEnclosure.planeRing E f L j
  have hP := WheelEnclosure.planeRing_isCycle E L j
  have hS : f (S.vertex v) ∈ P.support := by
    change f (S.vertex v) ∈ (L.liftWalk _ (WheelEnclosure.ring_trace_subset_outer E j)).support
    rw [L.liftWalk_support]
    exact List.mem_map.2 ⟨S.vertex v, (S.branch_mem_liftWalk _).2 hv, rfl⟩
  rw [← P.dropLast_support_concat, List.mem_append, List.mem_singleton] at hS
  rcases hS with hS | hS
  · exact hS
  · rw [hS, ← P.support_dropLast hP.not_nil]
    exact P.dropLast.start_mem_support

/-- The boundary supplied to spherical surgery uses precisely the original
labels of the circuit's edges. -/
theorem SurfaceGraphDrawing.walkTrace_boundary_of_cycle (D : SurfaceGraphDrawing SphereSpace Q)
    {u : U} (P : Q.Walk u u) (hP : P.IsCycle) :
    ∃ B : Set Q.edgeSet, D.walkTrace P = ⋃ e ∈ B, closure (D.edge e).val := by
  obtain ⟨J, hJsub, hJ, hJV, hJE⟩ := D.circuit_subdrawing hP
  have hEq : J = GM11.walkDrawing D.drawing (D.walk P) := by
    apply Drawing.ext_of_V_E
    · rw [hJV, GM11.walkDrawing_V, D.walk_support]
      ext x
      exact List.mem_map.symm
    · rw [hJE, GM11.walkDrawing_E, D.walk_edges]
      ext e
      exact List.mem_map.symm
  let B : Set Q.edgeSet := {e | (D.edge e).val ∈ J.E}
  refine ⟨B, ?_⟩
  change (GM11.walkDrawing D.drawing (D.walk P)).U = _
  rw [← hEq, circuit_eq_union_edgeClosures hJ]
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    obtain ⟨f, hf⟩ := D.edge.surjective ⟨e, hJsub.2 he⟩
    have hval : (D.edge f).val = e := congrArg Subtype.val hf
    have hfB : f ∈ B := by
      change (D.edge f).val ∈ J.E
      rwa [hval]
    exact mem_iUnion₂.2 ⟨f, hfB, by rwa [hval]⟩
  · intro hx
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨(D.edge e).val, he, hxe⟩

end Paper2.HighTangle
