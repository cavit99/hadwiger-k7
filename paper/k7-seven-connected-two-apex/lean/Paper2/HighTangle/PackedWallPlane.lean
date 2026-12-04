module

public import Paper2.HighTangle.PackedWallRerouting
public import Paper2.HighTangle.FanExteriorOrder
public import Paper2.HighTangle.PlaneFaceCycles

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface GraphMinor.GM11 Topology

variable {V : Type} {G : SimpleGraph V} {S : Type} [TopologicalSpace S] [T2Space S]

private theorem path_edges_of_walk {a b : V} (P : G.Walk a b) :
    (P.support.zip P.support.tail).map (fun p => s(p.1, p.2)) = P.edges := by
  rw [List.map_zip_eq_zipWith, Walk.edges_eq_zipWith_support]
  rfl

omit [T2Space S] in
private theorem plotted_edge_union (d : SurfaceGraphDrawing S G) (φ : PlaneEmbedding G univ)
    (f : ℂ → S) (line : ∀ u v, ∀ e : G.Adj u v, closure (d.edge ⟨s(u, v), e⟩).val = f '' φ.line u v)
    {a b : V} (P : G.Walk a b) (L : List (V × V))
    (hL : L.map (fun p => s(p.1, p.2)) = P.edges) :
    (⋃ e ∈ {e | e ∈ (d.walk P).edges}, closure e) = f '' ⋃ p ∈ L, φ.line p.1 p.2 := by
  rw [d.walk_edges, ← hL, List.map_map]
  ext z
  constructor
  · intro hz
    obtain ⟨_, he, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := List.mem_map.1 he
    have e : G.Adj u v := G.mem_edgeSet.1 (P.edges_subset_edgeSet (hL ▸ List.mem_map_of_mem hp))
    have hz' : z ∈ f '' φ.line u v := by
      rw [Function.comp_apply, SurfaceGraphDrawing.edgePoint, dite_eq_left (G.mem_edgeSet.2 e)] at hz
      change z ∈ closure (d.edge ⟨s(u, v), e⟩).val at hz
      exact (line u v e) ▸ hz
    exact image_mono (subset_iUnion₂ (i := (u, v)) hp) hz'
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨u, v⟩, hp, hxy⟩ := mem_iUnion₂.1 hx
    have e : G.Adj u v := G.mem_edgeSet.1 (P.edges_subset_edgeSet (hL ▸ List.mem_map_of_mem hp))
    refine mem_iUnion₂.2 ⟨d.edgePoint s(u, v), List.mem_map.2 ⟨(u, v), hp, rfl⟩, ?_⟩
    rw [SurfaceGraphDrawing.edgePoint, dite_eq_left (G.mem_edgeSet.2 e)]
    exact (line u v e).symm ▸ mem_image_of_mem f hxy

/-- The trace of a nontrivial literal path in the sphere is the image of
its trace in the plane chart. -/
theorem path_trace_in_chart (d : SurfaceGraphDrawing S G) (φ : PlaneEmbedding G univ) (f : ℂ → S)
    (point : ∀ u, d.vertexPoint u = f (φ.pt u))
    (line : ∀ u v, ∀ e : G.Adj u v, closure (d.edge ⟨s(u, v), e⟩).val = f '' φ.line u v)
    {a b : V} (P : G.Walk a b) (hP : P.IsPath) (hlen : 2 ≤ P.support.length) :
    (GM11.walkDrawing d.drawing (d.walk P)).U = f '' φ.pathImage P.support := by
  have hedge := plotted_edge_union d φ f line P (P.support.zip P.support.tail) (path_edges_of_walk P)
  ext z
  rw [GM11.mem_walkDrawing_U, d.walk_support, List.mem_map]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨e, he, hze⟩)
    · rw [point]
      exact mem_image_of_mem _ (φ.pt_mem_pathImage (PlaneEmbedding.isPathList_support hP (fun _ _ => mem_univ _)) hlen hv)
    · exact hedge ▸ (mem_iUnion₂.2 ⟨e, he, hze⟩ : z ∈ ⋃ e ∈ {e | e ∈ (d.walk P).edges}, closure e)
  · intro hz
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 (hedge.symm ▸ hz)
    exact Or.inr ⟨e, he, hze⟩

/-- The exact cyclic boundary trace also survives passage through the chart. -/
theorem cycle_trace_in_chart (d : SurfaceGraphDrawing S G) (φ : PlaneEmbedding G univ) (f : ℂ → S)
    (line : ∀ u v, ∀ e : G.Adj u v, closure (d.edge ⟨s(u, v), e⟩).val = f '' φ.line u v)
    {a : V} (P : G.Walk a a) (hP : P.IsCycle) :
    (GM11.walkDrawing d.drawing (d.walk P)).U = f '' φ.cycleImage P.support.dropLast := by
  obtain ⟨K, _, hK, hV, hE⟩ := d.circuit_subdrawing hP
  have hTrace : K = GM11.walkDrawing d.drawing (d.walk P) := by
    apply Drawing.ext_of_V_E
    · rw [hV, GM11.walkDrawing_V, d.walk_support]
      ext z
      exact List.mem_map.symm
    · rw [hE, GM11.walkDrawing_E, d.walk_edges]
      ext e
      exact List.mem_map.symm
  rw [circuit_eq_union_edgeClosures (hTrace ▸ hK), GM11.walkDrawing_E]
  exact plotted_edge_union d φ f line P (_ : List (V × V)) (cycle_edges_of_walk P hP)

omit [T2Space S] in
/-- The bounded side of a working rim remains the same closed disc in the
plane chart. Its open complement is the side used by the fans. -/
theorem working_disc_in_chart {A : Set S} (hA : IsClosedDisc A)
    (φ : PlaneEmbedding G univ) (f : ℂ → S) (hf : IsOpenEmbedding f) (hfA : A ⊆ range f)
    {x : V} (C : G.Walk x x) (hC : C.IsCycle)
    (hFront : frontier A = f '' φ.cycleImage C.support.dropLast) :
    closedInner (φ.cycleImage C.support.dropLast) = f ⁻¹' A ∧
      inner (φ.cycleImage C.support.dropLast) = f ⁻¹' interior A := by
  let B := f ⁻¹' A
  have hB : IsClosedDisc B := by
    obtain ⟨g⟩ := hA
    let e := (hf.isEmbedding.homeomorphImage B).trans (Homeomorph.setCongr (Set.image_preimage_eq_of_subset hfA))
    exact ⟨g.trans e.symm⟩
  have hBd : frontier B = φ.cycleImage C.support.dropLast := by
    change frontier (f ⁻¹' A) = _
    rw [← hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous, hFront,
      hf.injective.preimage_image]
  have hArc := φ.isOArc_cycleImage (cycle_list_of_walk C hC) (fun _ _ => mem_univ _)
  have hdiscBd : discBd B = φ.cycleImage C.support.dropLast :=
    (subBd_eq_discBd_complex hB).symm.trans ((Surface.subBd_eq_frontier B).trans hBd)
  have eq : B = closedInner (φ.cycleImage C.support.dropLast) :=
    eq_closedInner_of_discBd hArc hB hdiscBd
  refine ⟨eq.symm, ?_⟩
  rw [hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous, interior_eq_discInt_complex hB]
  change inner (φ.cycleImage C.support.dropLast) = B \ discBd B
  rw [hdiscBd, eq]
  ext z
  exact ⟨fun hz => ⟨Or.inl hz, (isJordanParts hArc.some).inner_subset_compl hz⟩,
    fun h => h.1.resolve_right h.2⟩

end Paper2.HighTangle
