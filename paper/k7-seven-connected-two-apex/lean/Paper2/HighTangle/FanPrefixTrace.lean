module

public import Paper2.HighTangle.WheelRails
public import Paper2.HighTangle.PackedWallPlane
import GraphMinor.GM11.CircuitRegions
import GraphMinor.GM11.NiceStatements
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.Surface GraphMinor.HP25 Topology

variable {V : Type} {G : SimpleGraph V}

/-- Appending two labelled walks takes the union of their drawn traces. -/
theorem SurfaceGraphDrawing.walkTrace_append (D : SurfaceGraphDrawing SphereSpace G)
    {a b c : V} (P : G.Walk a b) (Q : G.Walk b c) :
    D.walkTrace (P.append Q) = D.walkTrace P ∪ D.walkTrace Q := by
  change (GM11.walkDrawing D.drawing (D.walk (P.append Q))).U = _
  rw [D.walk_append]
  ext x
  simp only [SurfaceGraphDrawing.walkTrace, GM11.mem_walkDrawing_U, mem_union, GraphWalk.mem_support_append,
    GraphWalk.edges_append, List.mem_append]
  constructor
  · rintro ((hp | hq) | ⟨e, hp | hq, hx⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr (Or.inl hq)
    · exact Or.inl (Or.inr ⟨e, hp, hx⟩)
    · exact Or.inr (Or.inr ⟨e, hq, hx⟩)
  · rintro ((hp | ⟨e, hp, hx⟩) | (hq | ⟨e, hq, hx⟩))
    · exact Or.inl (Or.inl hp)
    · exact Or.inr ⟨e, Or.inl hp, hx⟩
    · exact Or.inl (Or.inr hq)
    · exact Or.inr ⟨e, Or.inr hq, hx⟩

/-- The edge preceding a first-rim prefix stays in its closed disc when
both of its labelled vertices are interior. Thus the full arm stays in
the same disc as its prefix tail. -/
theorem SurfaceGraphDrawing.cons_trace_subset_disc (D : SurfaceGraphDrawing SphereSpace G)
    {x a b c : V} (P : G.Walk a b) (e : G.Adj x a) (C : G.Walk c c)
    {Δ : Set SphereSpace} (hΔ : IsClosed Δ) (hBoundary : frontier Δ = D.walkTrace C)
    (hx : D.vertexPoint x ∈ interior Δ) (ha : D.vertexPoint a ∈ interior Δ)
    (hP : D.walkTrace P ⊆ Δ) : D.walkTrace (P.cons e) ⊆ Δ := by
  let : ConnectedSpace SphereSpace := (GM11.IsSphere.isClosedSurface sphereSpace_isSphere).2
  let E := e.toWalk
  have hVertices : Disjoint (walkVertices E) (walkVertices C) := by
    refine Set.disjoint_left.2 ?_
    intro v hv hC
    change v ∈ e.toWalk.support at hv
    rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hv
    have hf : D.vertexPoint v ∈ frontier Δ := by
      rw [hBoundary]
      exact D.vertex_mem_walkTrace C hC
    exact hf.2 (hv.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ ha))
  have hEdges := walk_edges_disjoint_of_one_vertex E C (x := x) fun _ hv =>
    (Set.disjoint_left.1 hVertices hv.1 hv.2).elim
  have hTrace : Disjoint (D.walkTrace E) (frontier Δ) := by
    rw [hBoundary, Set.disjoint_iff_inter_eq_empty]
    change (GM11.walkDrawing D.drawing (D.walk E)).U ∩ (GM11.walkDrawing D.drawing (D.walk C)).U = ∅
    rw [D.walk_trace_inter E C hEdges, Set.disjoint_iff_inter_eq_empty.1 hVertices, image_empty]
  have hConn : IsPreconnected (D.walkTrace E) := by
    have hh : D.walkTrace E = {p | p ∈ (D.walk E).support ∨ ∃ e ∈ (D.walk E).edges, p ∈ closure e} :=
      Set.ext fun _ => GM11.mem_walkDrawing_U _ _
    rw [hh]
    exact (GM11.isPathConnected_walk_U _).isConnected.isPreconnected
  have hE : D.walkTrace E ⊆ Δ := by
    rcases GM11.subset_or_disjoint_of_frontier hΔ hConn hTrace with h | h
    · exact h
    · exact (Set.disjoint_left.1 h (D.vertex_mem_walkTrace E E.start_mem_support) (interior_subset hx)).elim
  change D.walkTrace (E.append P) ⊆ Δ
  rw [D.walkTrace_append]
  exact union_subset hE hP

/-- A full prefix on the centre side of a spherical working rim lies on
the exterior side of the same rim in a chart containing its opposite disc. -/
theorem SurfaceGraphDrawing.cons_pathImage_exterior (D : SurfaceGraphDrawing SphereSpace G)
    (d : PlaneEmbedding G univ) (chart : ℂ → SphereSpace) (hChart : IsOpenEmbedding chart)
    (point : ∀ u, D.vertexPoint u = chart (d.pt u))
    (line : ∀ u v, ∀ e : G.Adj u v, closure (D.edge ⟨s(u, v), e⟩).val = chart '' d.line u v)
    {x a b c : V} (P : G.Walk a b) (e : G.Adj x a) (C : G.Walk c c) (hC : C.IsCycle)
    {Δ : Set SphereSpace} (hΔ : IsClosedDisc Δ) (hBoundary : frontier Δ = D.walkTrace C)
    (hRange : (interior Δ)ᶜ ⊆ range chart)
    (hx : D.vertexPoint x ∈ interior Δ) (ha : D.vertexPoint a ∈ interior Δ)
    (hP : D.walkTrace P ⊆ Δ) (hPath : (P.cons e).IsPath) :
    d.pathImage (P.cons e).support ⊆ (GraphMinor.Surface.inner (d.cycleImage C.support.dropLast))ᶜ := by
  let Ω := (interior Δ)ᶜ
  obtain ⟨hΩ, hb⟩ := sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere hΔ
  have front : frontier Ω = frontier Δ :=
    (GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hΩ).trans
      (hb.trans (GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hΔ).symm)
  have hFront : frontier Ω = chart '' d.cycleImage C.support.dropLast :=
    front.trans (hBoundary.trans (cycle_trace_in_chart D d chart line C hC))
  have hDom := (working_disc_in_chart hΩ d chart hChart hRange C hC hFront).2
  have apart : Disjoint Δ (interior Ω) := by
    refine Set.disjoint_left.2 ?_
    intro z hz hzo
    have hn : z ∉ interior Δ := interior_subset hzo
    have hf : z ∈ frontier Δ := ⟨subset_closure hz, hn⟩
    exact (front.symm ▸ hf : z ∈ frontier Ω).2 hzo
  have hWhole := D.cons_trace_subset_disc P e C hΔ.isClosed hBoundary hx ha hP
  have len : 2 ≤ (P.cons e).support.length := by
    rw [Walk.support_cons, List.length_cons]
    exact Nat.succ_le_succ (List.length_pos_of_mem P.start_mem_support)
  have hTrace := path_trace_in_chart D d chart point line (P.cons e) hPath len
  intro z hz hi
  have hzΔ : chart z ∈ Δ := by
    apply hWhole
    change chart z ∈ (GM11.walkDrawing D.drawing (D.walk (P.cons e))).U
    rw [hTrace]
    exact mem_image_of_mem chart hz
  have hzΩ : chart z ∈ interior Ω := by
    change z ∈ chart ⁻¹' interior Ω
    rwa [← hDom]
  exact Set.disjoint_left.1 apart hzΔ hzΩ

end Paper2.HighTangle
