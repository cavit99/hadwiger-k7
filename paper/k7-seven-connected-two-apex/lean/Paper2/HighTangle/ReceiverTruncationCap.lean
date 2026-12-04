module

public import Paper2.HighTangle.ReceiverCap
public import Paper2.HighTangle.ReceiverCosmopolitan
import GraphMinor.GM11.EdgeSides
import GraphMinor.Planar.Defs
import GraphMinor.Surface.EdgeLens

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

/-- Assign shared rim edges to the retained society before drawing the
remaining collar. Its original vertices and both cyclic orders are kept. -/
theorem IsPlanarTruncation.edge_disjointify {V E : Type} {S U : Society V E}
    {N : Neighborhood V E} (h : IsPlanarTruncation S U N) :
    ∃ M : Neighborhood V E, IsPlanarTruncation S U M ∧
      M.G.vertexSet = N.G.vertexSet ∧ M.G.edgeSet = N.G.edgeSet \ U.G.edgeSet ∧
      M.Ω = N.Ω ∧ M.Ω₀ = N.Ω₀ ∧ Disjoint M.G.edgeSet U.G.edgeSet := by
  obtain ⟨us, ns, cover, outer, inner, shared, rural⟩ := h
  let M : Neighborhood V E := ⟨N.G.deleteEdges U.G.edgeSet, N.Ω, N.Ω₀, N.finite_V,
    N.finite_E.subset sdiff_subset, N.bar_subset, N.bar₀_subset⟩
  have mn : M.G ≤ N.G := Graph.deleteEdges_le
  have ms := mn.trans ns
  have verts : M.G.vertexSet = N.G.vertexSet := rfl
  have edges : M.G.edgeSet = N.G.edgeSet \ U.G.edgeSet := rfl
  have same : subgraphUnion S.G U.G M.G = subgraphUnion S.G U.G N.G := by
    refine (Compatible.of_le_le (subgraphUnion_le us ms) (subgraphUnion_le us ns)).ext ?_ ?_
    · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, verts]
    · rw [edgeSet_subgraphUnion us ms, edgeSet_subgraphUnion us ns, edges]
      ext e
      simp only [mem_union, mem_sdiff]
      tauto
  have hR : M.IsRural := rural.ofSubgraph mn
    (inter_eq_left.2 N.bar_subset).symm (fun _ _ _ he => he)
    (inter_eq_left.2 N.bar₀_subset).symm (fun _ _ _ he => he)
  exact ⟨M, ⟨us, ms, same.trans cover, outer, inner, verts.symm ▸ shared, hR⟩,
    verts, edges, rfl, rfl, edges.symm ▸ disjoint_sdiff_left⟩

variable {V S : Type} [TopologicalSpace S] [T2Space S] [Nonempty S] {G : SimpleGraph V}

/-- The underlying simple graph retains the host labels of all vertices
and all edges of a drawn host subgraph. -/
theorem receiver_toSimpleGraph_label_iso {K : Graph V (Sym2 V)} (leHost : K ≤ Graph.ofSimpleGraph G) :
    ∃ e : GraphMinor.Iso (Graph.ofSimpleGraph K.toSimpleGraph) K,
      ∀ v : K.vertexSet, e.vertexEquiv ⟨v, mem_univ v⟩ = v := by
  classical
  let J := Graph.ofSimpleGraph K.toSimpleGraph
  let vert : J.vertexSet ≃ K.vertexSet :=
    ⟨Subtype.val, fun v => ⟨v, mem_univ v⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩
  have label {w : Sym2 V} {x y : V} (h : K.IsLink w x y) : w = s(x, y) ∧ G.Adj x y := by
    obtain ⟨eq, edge⟩ := leHost.isLink_mono h
    exact ⟨eq, G.mem_edgeSet.1 (eq ▸ edge)⟩
  have maps (e : J.edgeSet) : Sym2.map Subtype.val e.val ∈ K.edgeSet := by
    obtain ⟨x, y, h⟩ := J.exists_isLink_of_mem_edgeSet e.2
    have hxy : e.val = s(x, y) := h.1
    have adj : K.toSimpleGraph.Adj x y := K.toSimpleGraph.mem_edgeSet.1 (hxy ▸ e.2)
    obtain ⟨_, t, ht⟩ := adj
    rw [hxy, Sym2.map_mk, ← (label ht).1]
    exact ht.edge_mem
  let edge : J.edgeSet → K.edgeSet := fun e => ⟨Sym2.map Subtype.val e.val, maps e⟩
  have bij : Function.Bijective edge := by
    refine ⟨fun x y eq => Subtype.ext (Sym2.map.injective Subtype.val_injective
      (congrArg Subtype.val eq)), ?_⟩
    intro e
    obtain ⟨x, y, h⟩ := K.exists_isLink_of_mem_edgeSet e.2
    let x' : K.vertexSet := ⟨x, h.left_mem⟩
    let y' : K.vertexSet := ⟨y, h.right_mem⟩
    have adj : K.toSimpleGraph.Adj x' y' :=
      ⟨fun eq => (label h).2.ne (congrArg Subtype.val eq), e.val, h⟩
    exact ⟨⟨s(x', y'), K.toSimpleGraph.mem_edgeSet.2 adj⟩, Subtype.ext (label h).1.symm⟩
  refine ⟨⟨vert, Equiv.ofBijective edge bij, ?_⟩, fun _ => rfl⟩
  intro e x y
  change J.IsLink e.val x.val y.val ↔ K.IsLink (Sym2.map Subtype.val e.val) x.val.val y.val.val
  constructor
  · rintro ⟨eq, he⟩
    have adj : K.toSimpleGraph.Adj x.val y.val := K.toSimpleGraph.mem_edgeSet.1 (eq ▸ he)
    obtain ⟨_, t, ht⟩ := adj
    rw [eq, Sym2.map_mk, ← (label ht).1]
    exact ht
  · intro h
    exact ⟨Sym2.map.injective Subtype.val_injective (label h).1, e.2⟩

/-- The retained rural neighbourhood of any planar truncation can be
glued to a receiver disc and capped on the new boundary. All labels in
the new boundary are the actual vertices of the truncated society. -/
theorem receiver_cap_of_planar_truncation [Finite V]
    (hS : IsClosedSurface S) (sphere : IsSphere S)
    {K : Graph V (Sym2 V)} {E U : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (inside : GraphDrawing K S) (hK : K ≤ Graph.ofSimpleGraph G) (hE : E.G ≤ Graph.ofSimpleGraph G)
    (allV : K.vertexSet ∪ E.G.vertexSet = univ)
    (allE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (apart : Disjoint K.edgeSet E.G.edgeSet) (rim : K.vertexSet ∩ E.G.vertexSet = E.Ω.bar)
    (A : Set S) {D : Set S} (disc : IsClosedDisc D)
    (insideA : inside.drawing.U ⊆ A) (meet : A ∩ D ⊆ discBd D)
    {ν : V → S} {φ : Circle ≃ₜ discBd D}
    (registered : ∀ v : K.vertexSet, (inside.iso.vertexEquiv v).val = ν v.val)
    (order : AgreesWithOArcHomeo ν E.Ω (discBd D) φ)
    (degree : MinDegree G 6) (truncation : IsPlanarTruncation E U N) :
    let L := subgraphUnion (Graph.ofSimpleGraph G) K N.G
    Paper2.IsPlanar (addExteriorVertex L.toSimpleGraph {x | x.val ∈ U.Ω.bar}) := by
  intro L
  obtain ⟨left, right, host, noCommonEdge, shared, _, _, _, _, _⟩ :=
    receiver_truncation_union_degrees degree K E U N hK hE allV allE apart rim truncation
  obtain ⟨_, nE, _, orderN, orderU, _, rural⟩ := truncation
  have hV : K.vertexSet ∪ N.G.vertexSet = L.vertexSet := (vertexSet_subgraphUnion ..).symm
  have hEdges : K.edgeSet ∪ N.G.edgeSet = L.edgeSet := (edgeSet_subgraphUnion hK (nE.trans hE)).symm
  obtain ⟨P, outer, joint, f, _, support, _, fc, fi, frange, outerTrace, vertices⟩ :=
    receiver_glue_rural_neighborhood_with_image inside rural left right hV hEdges noCommonEdge shared
      A disc insideA meet registered (orderN.symm ▸ order)
  obtain ⟨e, epos⟩ := receiver_toSimpleGraph_label_iso host
  let D' := GraphDrawing.ofIso e joint
  let R : Set L.vertexSet := {x | x.val ∈ U.Ω.bar}
  rcases P.agrees_Δ₀ with ⟨_, noBoundary⟩ | ⟨innerDisc, _, _, _⟩
  · have emptyR : R = ∅ := by simp [R, ← orderU, noBoundary]
    obtain ⟨x, _, hx⟩ := GM11.exists_notMem_U (Γ := joint.drawing) hS isOpen_univ univ_nonempty
    obtain ⟨B, _, hB, _, _, _, Bsub, _⟩ :=
      GM11.exists_closedDisc_nbhd hS joint.drawing.isClosed_U.isOpen_compl hx
    exact receiver_planar_cap hS sphere D' hB
      (Set.disjoint_left.2 fun _ h h' => Bsub (interior_subset h') h) R
      (by intro v hv; exact (emptyR ▸ hv : v ∈ (∅ : Set L.vertexSet)).elim)
  · let B := f '' P.Δ₀
    obtain ⟨hB, Bbd⟩ := innerDisc.image_injOn (fc.mono P.Δ₀_subset_Δ) (fi.mono P.Δ₀_subset_Δ)
    have Bsub : B ⊆ D := image_subset_iff.2 (frange.mono_left P.Δ₀_subset_Δ)
    have interiorImage : interior B = f '' interior P.Δ₀ := by
      have source : interior P.Δ₀ = P.Δ₀ \ discBd P.Δ₀ := by
        rw [interior_eq_discInt_plane innerDisc]
        rfl
      have target : interior B = B \ discBd B := by
        rw [← GM14.IsClosedDisc.frontier_eq_discBd hS hB, frontier, hB.isClosed.closure_eq,
          sdiff_sdiff_cancel_left interior_subset]
      rw [source, target, Bbd]
      exact (InjOn.image_sdiff_subset (fi.mono P.Δ₀_subset_Δ) (discBd_subset _)).symm
    have clear : Disjoint D'.drawing.U (interior B) := by
      change Disjoint joint.drawing.U _
      rw [support]
      refine Set.disjoint_left.2 ?_
      intro z h hz
      rcases h with h | h
      · have hbd := meet ⟨insideA h, Bsub (interior_subset hz)⟩
        have hf := GM14.IsClosedDisc.frontier_eq_discBd hS disc
        exact ((hf.symm ▸ hbd : z ∈ frontier D).2) (interior_mono Bsub hz)
      · rw [outerTrace] at h
        rw [interiorImage] at hz
        obtain ⟨x, hx, rfl⟩ := h
        obtain ⟨y, hy, eq⟩ := hz
        have same := fi (P.Δ₀_subset_Δ (interior_subset hy)) (P.U_subset hx).1 eq
        exact (P.U_subset hx).2 (same ▸ hy)
    apply receiver_planar_cap hS sphere D' hB clear R
    intro x hx
    have hx0 : x.val ∈ N.Ω₀.bar := orderU.symm ▸ hx
    have hxN := N.bar₀_subset hx0
    have origin := (P.mem_bd_Δ₀_iff x.val hxN).2 hx0
    rw [vertexSet_eq_vertexPt P.Γ hxN, singleton_subset_iff,
      subBd_eq_discBd_plane innerDisc] at origin
    have position : (SurfaceGraphDrawing.ofGraphDrawing D').vertexPoint x =
        (joint.iso.vertexEquiv x).val := by
      change (joint.iso.vertexEquiv (e.vertexEquiv ⟨x, mem_univ x⟩)).val = _
      rw [epos]
    rw [position, vertices ⟨x.val, hxN⟩, Bbd]
    exact mem_image_of_mem f origin

/-- Every planar truncation of the exact receiver cut is covered by the
disc count. The protected size bound therefore makes the exterior
society cosmopolitan before the society theorem is applied. -/
theorem receiver_cosmopolitan_of_glued_disc [Finite V] {A₀ : ArrangementProjection}
    (ext : HighTangleExternalInputs A₀) (hS : IsClosedSurface S) (sphere : IsSphere S)
    {K : Graph V (Sym2 V)} {E : Society V (Sym2 V)}
    (inside : GraphDrawing K S) (hK : K ≤ Graph.ofSimpleGraph G) (hE : E.G ≤ Graph.ofSimpleGraph G)
    (allV : K.vertexSet ∪ E.G.vertexSet = univ)
    (allE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (apart : Disjoint K.edgeSet E.G.edgeSet) (rim : K.vertexSet ∩ E.G.vertexSet = E.Ω.bar)
    (A : Set S) {D : Set S} (disc : IsClosedDisc D)
    (insideA : inside.drawing.U ⊆ A) (meet : A ∩ D ⊆ discBd D)
    {ν : V → S} {φ : Circle ≃ₜ discBd D}
    (registered : ∀ v : K.vertexSet, (inside.iso.vertexEquiv v).val = ν v.val)
    (order : AgreesWithOArcHomeo ν E.Ω (discBd D) φ)
    (degree : MinDegree G 6) (k P : ℕ) (large : P ≤ K.vertexSet.ncard) (three : 3 ≤ P)
    (margin : (6 * k) ^ 2 + 6 * (6 * k) + 12 < 12 * P) : IsCosmopolitan E k := by
  apply receiver_cosmopolitan_of_capped_truncations ext K E hK hE allV allE apart rim degree
    k P large three margin
  intro U N truncation
  exact receiver_cap_of_planar_truncation hS sphere inside hK hE allV allE apart rim A disc
    insideA meet registered order degree truncation

end Paper2.HighTangle
