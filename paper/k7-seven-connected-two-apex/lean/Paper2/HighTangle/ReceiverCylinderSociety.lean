module

public import Paper2.HighTangle.ReceiverReconstructedNest
public import Paper2.HighTangle.ReceiverCylinderRings
public import Paper2.HighTangle.AnnulusComplement
import Paper2.HighTangle.ReceiverDiscDrawing
import Paper2.HighTangle.PlaneFaceCycles
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section11b
import GraphMinor.GM11.Section4c
import GraphMinor.HP25.SplitTools
import GraphMinor.Surface.SphereDisc

@[expose] public section

namespace Paper2.HighTangle

open Set Topology Graph GraphMinor GraphMinor.GM09 GraphMinor.GM16 GraphMinor.HP25
  GraphMinor.Surface SimpleGraph

/-- View a drawn cylinder from its capped end. The attachment circle
becomes the inner boundary of its rural neighbourhood, and the circles of
the original drawing give a nest in reverse order. -/
theorem receiver_cylinder_presentation_from_sphere {X V E : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [Nonempty X] (surface : IsClosedSurface X) (sphere : IsSphere X)
    {K : Graph V E} (Γ : GraphDrawing K X) {A B : Set X}
    (outer : IsClosedDisc A) (inner : IsClosedDisc B) (contained : B ⊆ A)
    (drawing : Γ.drawing.U ⊆ A \ interior B)
    {r : ℕ} (C : Fin r → Graph V E) (D : Fin r → Set X)
    (circuits : ∀ i, IsGraphCircuit K (C i)) (apart : Pairwise fun i j => Disjoint (C i).vertexSet (C j).vertexSet)
    (closed : ∀ i, IsClosedDisc (D i)) (boundaries : ∀ i, discBd (D i) = graphDrawingSubgraphU Γ (C i))
    (between : ∀ i, B ⊆ D i ∧ D i ⊆ A) (nested : Antitone D) :
    ∃ (N : Neighborhood V E) (P : Presentation N),
      N.G = K ∧ IsClosedDisc P.Δ₀ ∧ N.IsNest P C ∧
      N.Ω.bar = {v | ∃ hv : v ∈ K.vertexSet, (Γ.iso.vertexEquiv ⟨v, hv⟩).val ∈ discBd B} ∧
      N.Ω₀.bar = {v | ∃ hv : v ∈ K.vertexSet, (Γ.iso.vertexEquiv ⟨v, hv⟩).val ∈ discBd A} := by
  let A' := (interior B)ᶜ
  let B' := (interior A)ᶜ
  let D' (i : Fin r) := (interior (D i))ᶜ
  obtain ⟨closedA, boundaryA⟩ := sphere_exterior_disc surface sphere inner
  obtain ⟨closedB, boundaryB⟩ := sphere_exterior_disc surface sphere outer
  have reversed : B' ⊆ A' := compl_subset_compl.2 (interior_mono contained)
  have drawing' : Γ.drawing.U ⊆ A' \ discInt B' := by
    intro x hx
    refine ⟨(drawing hx).2, ?_⟩
    rintro ⟨outside, noBoundary⟩
    have front : x ∈ frontier A := ⟨subset_closure (drawing hx).1, outside⟩
    rw [GM14.IsClosedDisc.frontier_eq_discBd surface outer] at front
    exact noBoundary (boundaryB.symm ▸ front)
  obtain ⟨Ω, Ψ, hΩ, hΨ, P, f, _, orderA, orderB, _, _, _, _, imageA, imageB, _, coords, trace⟩ :=
    receiver_annular_presentation Γ closedA closedB reversed drawing'
  have discs (i : Fin r) := sphere_exterior_disc surface sphere (closed i)
  have between' (i : Fin r) : B' ⊆ D' i ∧ D' i ⊆ A' :=
    ⟨compl_subset_compl.2 (interior_mono (between i).2), compl_subset_compl.2 (interior_mono (between i).1)⟩
  have nest := receiver_nest_of_disc_coordinates P Γ f imageA imageB coords trace C D' circuits apart
    (fun i => (discs i).1) (fun i => (discs i).2.trans (boundaries i)) between'
    (fun _ _ h => compl_subset_compl.2 (interior_mono (nested h)))
  let N : Neighborhood V E := ⟨K, Ω, Ψ, Γ.finite_V, Γ.finite_E, hΩ, hΨ⟩
  refine ⟨N, P, rfl, imageB.symm ▸ (coords B' reversed closedB).1, nest, ?_, ?_⟩
  · exact orderA.trans (by rw [boundaryA])
  · exact orderB.trans (by rw [boundaryB])

private theorem receiver_cylinder_walk_circuit {V X : Type} [TopologicalSpace X]
    {H : SimpleGraph V} {S : Set V} {j : ℂ → X}
    (d : PlaneEmbedding H S) (Γ : GraphDrawing ((Graph.ofSimpleGraph H).induce S) X)
    (points : ∀ v, (Γ.iso.vertexEquiv v).val = j (d.pt v.val))
    (lines : ∀ u v, ∀ e : ((Graph.ofSimpleGraph H).induce S).IsLink s(u, v) u v,
      closure (Γ.iso.edgeEquiv ⟨s(u, v), e.edge_mem⟩).val = j '' d.line u v)
    {x : V} (W : H.Walk x x) (cycle : W.IsCycle) (keep : walkVertices W ⊆ S) :
    ∃ C : Graph V (Sym2 V), IsGraphCircuit ((Graph.ofSimpleGraph H).induce S) C ∧
      C.vertexSet = walkVertices W ∧ graphDrawingSubgraphU Γ C = j '' d.cycleImage W.support.dropLast := by
  let K := (Graph.ofSimpleGraph H).induce S
  have links {a b : V} (h : s(a, b) ∈ W.edges) (e : H.Adj a b) : K.IsLink s(a, b) a b :=
    ⟨⟨rfl, H.mem_edgeSet.2 e⟩, keep (Walk.mem_support_of_mem_edges h (Sym2.mem_mk_left _ _)),
      keep (Walk.mem_support_of_mem_edges h (Sym2.mem_mk_right _ _))⟩
  obtain ⟨C, circ, ver, edg⟩ := receiver_circuit_of_cycle W cycle (fun _ h => keep h) (@links)
  have simple := cycle_list_of_walk W cycle
  have vertices : walkVertices W ⊆ {v | v ∈ W.support.dropLast} := by
    intro v hv
    change v ∈ W.support at hv
    rw [← W.dropLast_support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hv
    · rw [← W.support_dropLast cycle.not_nil]
      exact W.dropLast.start_mem_support
  have zip := cycle_edges_of_walk W cycle
  have domain : ∀ v ∈ W.support.dropLast, v ∈ S := fun _ h => keep (List.mem_of_mem_dropLast h)
  refine ⟨C, circ, ver, ?_⟩
  ext z
  change z ∈ (⋃ v ∈ C.vertexSet, graphDrawingVertexSet Γ v) ∪
      (⋃ e ∈ C.edgeSet, closure (graphDrawingEdgeSet Γ e)) ↔ _
  constructor
  · rintro (hz | hz)
    · obtain ⟨v, hv, hz⟩ := mem_iUnion₂.1 hz
      have hvK := circ.1.vertexSet_mono hv
      rw [graphDrawingVertexSet_eq_singleton Γ hvK, points, mem_singleton_iff] at hz
      have walk : v ∈ walkVertices W := by
        rw [ver] at hv
        exact hv
      exact ⟨d.pt v, d.pt_mem_cycleImage simple domain (vertices walk), hz.symm⟩
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 hz
      have heW : e ∈ W.edges := by
        rw [edg] at he
        exact he
      rw [← zip, List.mem_map] at heW
      obtain ⟨⟨u, v⟩, index, rfl⟩ := heW
      have h := links (zip ▸ List.mem_map.2 ⟨(u, v), index, rfl⟩) (simple.2.2 (u, v) index)
      rw [graphDrawingEdgeSet_eq Γ h.edge_mem, lines u v h] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact mem_image_of_mem j (mem_iUnion₂.2 ⟨(u, v), index, hp⟩)
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨⟨u, v⟩, index, hp⟩ := mem_iUnion₂.1 hp
    have hw : s(u, v) ∈ W.edges := zip ▸ List.mem_map.2 ⟨(u, v), index, rfl⟩
    have h := links hw (simple.2.2 (u, v) index)
    refine Or.inr (mem_iUnion₂.2 ⟨s(u, v), by rw [edg]; exact hw, ?_⟩)
    rw [graphDrawingEdgeSet_eq Γ h.edge_mem, lines u v h]
    exact mem_image_of_mem j hp

private theorem receiver_interior_sph_image (D : Set ℂ) :
    interior (sph '' D) = sph '' interior D := by
  refine subset_antisymm ?_ (isOpenEmbedding_sph.isOpenMap.image_interior_subset D)
  intro y hy
  obtain ⟨x, _, rfl⟩ := interior_subset hy
  have hx : x ∈ sph ⁻¹' interior (sph '' D) := hy
  rw [isOpenEmbedding_sph.isOpenMap.preimage_interior_eq_interior_preimage
    isOpenEmbedding_sph.continuous, preimage_image_eq _ isOpenEmbedding_sph.injective] at hx
  exact mem_image_of_mem _ hx

/-- The finite rectangular cylinder has a rural presentation from the
capped end. Its original attachment vertices are exactly the inner rim;
the first ring is the outer rim, and the other rings form the required
nest. Each rail has just its own toe and finish at the two rims. -/
theorem receiver_reference_cylinder_neighborhood (r q : ℕ) :
    let V := ReceiverCylinderVertex (r + 1) q
    ∃ (S : (receiverCylinderGrid (r + 1) q).Subgraph)
      (d : PlaneEmbedding S.spanningCoe S.verts)
      (P : ∀ i : Fin q, S.spanningCoe.Walk (receiverCylinderToe (r + 1) i)
        (receiverCylinderFinish (r + 1) i))
      (N : Neighborhood V (Sym2 V)) (R : Presentation N),
      N.G = (Graph.ofSimpleGraph S.spanningCoe).induce S.verts ∧
      IsClosedDisc R.Δ₀ ∧ N.HasBreadthGe r ∧
      N.Ω₀.bar = range (receiverCylinderToe (r + 1) (q := q)) ∧
      N.Ω.bar = receiverCylinderRingVertices q (0 : Fin (r + 1)) ∧
      (∀ v, d.pt v = receiverComplexCoordinates (rectangularGridPoint v)) ∧
      d.U ⊆ interior (receiverCylinderOuter (r + 1) q) ∪ range (fun i => d.pt (receiverCylinderToe (r + 1) i)) ∧
      Pairwise (fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
      ∀ i, (P i).IsPath ∧ walkVertices (P i) ∩ N.Ω₀.bar = {receiverCylinderToe (r + 1) i} ∧
        walkVertices (P i) ∩ N.Ω.bar = {receiverCylinderFinish (r + 1) i} := by
  classical
  intro V
  let m := r + 1
  obtain ⟨S, d, C, P, hd, points, support, toes, rings, rails, apartC, apartP, contacts,
    straight, railVertices, allV, allE⟩ := receiver_cylinder_plane_drawing_data m q
  let A := receiverCylinderOuter m q
  let D (i : Fin m) := receiverCylinderRingDisc q i
  let K := (Graph.ofSimpleGraph S.spanningCoe).induce S.verts
  let X := OnePoint EuclideanPlane
  have sphere : IsSphere X := ⟨Homeomorph.refl _⟩
  have surface : IsClosedSurface X := (GM11.IsSphere.isClosedSurface sphere).1
  have finiteV : Finite V := inferInstanceAs (Finite (ReceiverCylinderVertex m q))
  obtain ⟨_, Γ, hΓ, register, lines⟩ := draw_receiver_disc_portion d le_rfl sph isOpenEmbedding_sph.isEmbedding
  have keepC (i : Fin m) : walkVertices (C i) ⊆ S.verts := fun _ h =>
    allV.symm ▸ Or.inl (mem_iUnion.2 ⟨i, h⟩)
  have listDomain (i : Fin m) : ∀ v ∈ (C i).support.dropLast, v ∈ S.verts :=
    fun _ h => keepC i (List.mem_of_mem_dropLast h)
  have boundaryC (i : Fin m) : d.cycleImage (C i).support.dropLast = discBd (D i) :=
    receiver_grid_ring_disc_boundary d S.spanningCoe_le
      (fun {u v} e => by simpa only [points] using straight u v e)
      (cycle_list_of_walk (C i) (rings i).1) (listDomain i)
      (fun _ hv => (rings i).2 ▸ (show _ ∈ walkVertices (C i) from List.mem_of_mem_dropLast hv))
  have onBoundary (i : Fin m) {v : V} (hv : v ∈ walkVertices (C i)) : d.pt v ∈ discBd (D i) := by
    have h : v ∈ (C i).support.dropLast := by
      change v ∈ (C i).support at hv
      rw [← (C i).dropLast_support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hv
      · rw [← (C i).support_dropLast (rings i).1.not_nil]
        exact (C i).dropLast.start_mem_support
    rw [← boundaryC]
    exact d.pt_mem_cycleImage (cycle_list_of_walk (C i) (rings i).1) (listDomain i) h
  have noInner (i : Fin m) {z : ℂ} (hz : z ∈ discBd (D i)) : z ∉ interior (D 0) := by
    rw [(receiver_cylinder_ring_is_disc q i).2] at hz
    by_cases h : i = 0
    · subst i
      exact hz.2
    · exact fun h' => hz.2 ((receiver_cylinder_ring_disc_nested q 0).2 i (Fin.pos_iff_ne_zero.2 h)
        (interior_subset h'))
  have railAbove (i : Fin q) {v : V} (hv : v ∈ walkVertices (P i)) : (m + 2 : ℕ) ≤ (d.pt v).im := by
    have h := (show v ∈ {v | v.1 = receiverCylinderColumn m i ∧
      m + 2 ≤ v.2.val ∧ v.2.val ≤ 2 * m + 3} from railVertices i ▸ hv).2.1
    rw [points]
    change ((m + 2 : ℕ) : ℝ) ≤ (v.2.val : ℝ)
    exact_mod_cast h
  have height {z : ℂ} (hz : z ∈ interior (D 0)) : z.im < (m + 2 : ℕ) := by
    change z ∈ interior (receiverCylinderRingDisc q (0 : Fin m)) at hz
    rw [receiverCylinderRingDisc, Complex.interior_reProdIm, interior_Icc, interior_Icc] at hz
    exact (Complex.mem_reProdIm.1 hz).2.2
  have noCap : d.U ⊆ A \ interior (D 0) := by
    intro z hz
    have inA : z ∈ A := (support hz).elim (fun h => interior_subset h) (by
      rintro ⟨i, rfl⟩
      exact discBd_subset A (toes i).2)
    refine ⟨inA, ?_⟩
    intro int
    rcases hz with ⟨v, hv, rfl⟩ | hz
    · rw [allV] at hv
      rcases hv with hv | hv
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
        exact noInner i (onBoundary i hi) int
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
        exact (height int).not_ge (railAbove i hi)
    · obtain ⟨u, _, h⟩ := mem_iUnion₂.1 hz
      obtain ⟨v, _, h⟩ := mem_iUnion₂.1 h
      obtain ⟨e, h⟩ := mem_iUnion.1 h
      have edge := S.spanningCoe.mem_edgeSet.2 e
      rw [SimpleGraph.Subgraph.edgeSet_spanningCoe, allE] at edge
      rcases edge with hC | hP
      · obtain ⟨i, ei⟩ := mem_iUnion.1 hC
        have eq := cycle_edges_of_walk (C i) (rings i).1
        change s(u, v) ∈ (C i).edges at ei
        rw [← eq, List.mem_map] at ei
        obtain ⟨⟨x, y⟩, index, same⟩ := ei
        have line : z ∈ d.line x y := by
          rcases Sym2.eq_iff.1 same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact d.line_comm _ _ ▸ h
        exact noInner i (boundaryC i ▸ mem_iUnion₂.2 ⟨(x, y), index, line⟩) int
      · obtain ⟨i, ei⟩ := mem_iUnion.1 hP
        have left := railAbove i (Walk.mem_support_of_mem_edges ei (Sym2.mem_mk_left _ _))
        have right := railAbove i (Walk.mem_support_of_mem_edges ei (Sym2.mem_mk_right _ _))
        obtain ⟨s, t, hs, ht, sum, eq⟩ := straight u v e h
        have im := congrArg Complex.im eq
        simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at im
        have hz := add_le_add (mul_le_mul_of_nonneg_left left hs) (mul_le_mul_of_nonneg_left right ht)
        rw [← add_mul, sum, one_mul, im] at hz
        exact (height int).not_ge hz
  let A' := sph '' A
  let D' (i : Fin m) := sph '' D i
  have imgA := hd.image_injOn isOpenEmbedding_sph.continuous.continuousOn isOpenEmbedding_sph.injective.injOn
  have imgD (i : Fin m) := (receiver_cylinder_ring_is_disc q i).1.image_injOn
    isOpenEmbedding_sph.continuous.continuousOn isOpenEmbedding_sph.injective.injOn
  have annulus : Γ.drawing.U ⊆ A' \ interior (D' 0) := by
    rw [hΓ, receiver_interior_sph_image]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem _ (noCap hz).1, ?_⟩
    rintro ⟨w, hw, eq⟩
    exact (noCap hz).2 (isOpenEmbedding_sph.injective eq ▸ hw)
  choose J hJ jV jTrace using fun i => receiver_cylinder_walk_circuit d Γ register lines (C i) (rings i).1 (keepC i)
  let index (i : Fin r) : Fin m := i.rev.succ
  have antitone : Antitone index := fun _ _ h => Fin.succ_le_succ_iff.2 (Fin.rev_le_rev.2 h)
  have mono : Monotone D' := by
    intro i j h
    rcases lt_or_eq_of_le h with h' | rfl
    · exact image_mono ((receiver_cylinder_ring_disc_nested q i).2 j h' |>.trans interior_subset)
    · exact Subset.rfl
  have reversedBound (i : Fin r) : D' 0 ⊆ D' (index i) ∧ D' (index i) ⊆ A' :=
    ⟨mono (Fin.zero_le _), image_mono ((receiver_cylinder_ring_disc_nested q (index i)).1.trans interior_subset)⟩
  have exactBoundary (i : Fin r) : discBd (D' (index i)) = graphDrawingSubgraphU Γ (J (index i)) := by
    rw [(imgD (index i)).2, jTrace, boundaryC]
  have apartJ : Pairwise (fun i j : Fin r => Disjoint (J (index i)).vertexSet (J (index j)).vertexSet) := by
    intro i j ne
    rw [jV, jV]
    exact apartC (fun h => ne (Fin.rev_injective (Fin.succ_injective _ h)))
  obtain ⟨N, R, graph, closed, nest, far, near⟩ := receiver_cylinder_presentation_from_sphere
    surface sphere Γ imgA.1 (imgD 0).1
    (image_mono ((receiver_cylinder_ring_disc_nested q 0).1.trans interior_subset)) annulus
    (J ∘ index) (D' ∘ index) (fun i => hJ (index i)) apartJ (fun i => (imgD (index i)).1)
    exactBoundary reversedBound (mono.comp_antitone antitone)
  have nearBar : N.Ω₀.bar = range (receiverCylinderToe m (q := q)) := by
    rw [near]
    ext v
    constructor
    · rintro ⟨hv, h⟩
      rw [register, imgA.2] at h
      obtain ⟨z, hz, eq⟩ := h
      have vb : d.pt v ∈ discBd A := isOpenEmbedding_sph.injective eq ▸ hz
      rcases support (d.pt_mem_U hv) with hin | htoe
      · exact False.elim ((interior_eq_discInt_complex hd ▸ hin).2 vb)
      · obtain ⟨i, ht⟩ := htoe
        exact ⟨i, d.injOn (toes i).1 hv ht⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(toes i).1, ?_⟩
      rw [register, imgA.2]
      exact mem_image_of_mem _ (toes i).2
  have farBar : N.Ω.bar = receiverCylinderRingVertices q (0 : Fin m) := by
    rw [far, ← (rings 0).2]
    ext v
    constructor
    · rintro ⟨hv, h⟩
      rw [register, (imgD 0).2, ← boundaryC 0] at h
      obtain ⟨z, hz, eq⟩ := h
      have on : d.pt v ∈ d.cycleImage (C 0).support.dropLast := isOpenEmbedding_sph.injective eq ▸ hz
      obtain ⟨⟨u, w⟩, hw, hline⟩ := mem_iUnion₂.1 on
      have hu := List.of_mem_zip hw |>.1
      have hw' := List.mem_rotate.1 (List.of_mem_zip hw).2
      rcases d.avoid u (listDomain 0 _ hu) w (listDomain 0 _ hw')
          ((cycle_list_of_walk (C 0) (rings 0).1).2.2 (u, w) hw) v hv hline with eq | eq
      · exact eq.symm ▸ List.mem_of_mem_dropLast hu
      · exact eq.symm ▸ List.mem_of_mem_dropLast hw'
    · intro hv
      refine ⟨keepC 0 hv, ?_⟩
      rw [register, (imgD 0).2]
      exact mem_image_of_mem _ (onBoundary 0 hv)
  refine ⟨S, d, P, N, R, graph, closed, ⟨R, J ∘ index, nest⟩, nearBar, farBar,
    points, support, apartP, ?_⟩
  intro i
  refine ⟨rails i, ?_, ?_⟩
  · rw [nearBar]
    ext v
    constructor
    · rintro ⟨hv, j, rfl⟩
      have col := (show receiverCylinderToe m j ∈ {v | v.1 = receiverCylinderColumn m i ∧
        m + 2 ≤ v.2.val ∧ v.2.val ≤ 2 * m + 3} from railVertices i ▸ hv).1
      have he := congrArg Fin.val col
      change m + 2 * j.val + 1 = m + 2 * i.val + 1 at he
      have same : j = i := Fin.ext (by omega)
      exact same ▸ mem_singleton _
    · intro hv
      rw [mem_singleton_iff] at hv
      exact hv.symm ▸ ⟨(P i).start_mem_support, mem_range_self i⟩
  · rw [farBar, ← (rings 0).2, contacts]
    rfl

end Paper2.HighTangle
