module

public import Paper2.HighTangle.ReceiverReconstructedNest
public import Paper2.HighTangle.ReceiverCylinderRings
public import Paper2.HighTangle.AnnulusComplement
public import Paper2.HighTangle.ReceiverProlongation
import Paper2.HighTangle.ReceiverDiscDrawing
import Paper2.HighTangle.PlaneFaceCycles
public import GraphMinor.Compute.Algorithm99TransportRural
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section11b
import GraphMinor.GM09.Section3a
import GraphMinor.GM11.Section4c
import GraphMinor.HP25.SplitTools
import GraphMinor.Surface.SphereDisc

@[expose] public section

namespace Paper2.HighTangle

open Set Topology Graph GraphMinor GraphMinor.GM09 GraphMinor.GM16 GraphMinor.HP25 GraphMinor.Transport
  GraphMinor.Surface SimpleGraph

/-- View a drawn cylinder from its capped end. The attachment circle
becomes the inner boundary of its rural neighbourhood, and the circles of
the original drawing give a nest in reverse order. -/
theorem receiver_cylinder_registered_presentation_from_sphere {X V E : Type} [TopologicalSpace X]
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
      N.Ω₀.bar = {v | ∃ hv : v ∈ K.vertexSet, (Γ.iso.vertexEquiv ⟨v, hv⟩).val ∈ discBd A} ∧
      ∃ (ν : V → X) (φ : Circle ≃ₜ discBd B),
        (∀ v : K.vertexSet, ν v.val = (Γ.iso.vertexEquiv v).val) ∧
        AgreesWithOArcHomeo ν N.Ω (discBd B) φ := by
  classical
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
  obtain ⟨Ω, Ψ, hΩ, hΨ, P, f, _, orderA, orderB, cont, injective, _, _, imageA, imageB, pos, coords, trace⟩ :=
    receiver_annular_presentation Γ closedA closedB reversed drawing'
  have discs (i : Fin r) := sphere_exterior_disc surface sphere (closed i)
  have between' (i : Fin r) : B' ⊆ D' i ∧ D' i ⊆ A' :=
    ⟨compl_subset_compl.2 (interior_mono (between i).2), compl_subset_compl.2 (interior_mono (between i).1)⟩
  have nest := receiver_nest_of_disc_coordinates P Γ f imageA imageB coords trace C D' circuits apart
    (fun i => (discs i).1) (fun i => (discs i).2.trans (boundaries i)) between'
    (fun _ _ h => compl_subset_compl.2 (interior_mono (nested h)))
  let N : Neighborhood V E := ⟨K, Ω, Ψ, Γ.finite_V, Γ.finite_E, hΩ, hΨ⟩
  refine ⟨N, P, rfl, imageB.symm ▸ (coords B' reversed closedB).1, nest, ?_, ?_, ?_⟩
  · exact orderA.trans (by rw [boundaryA])
  · exact orderB.trans (by rw [boundaryB])
  · have boundary : subBd P.Δ = f '' discBd B := by
      rw [imageA, (coords A' Subset.rfl closedA).2, boundaryA]
    have boundaryIn : discBd B ⊆ A' := fun z hz => discBd_subset A' (boundaryA.symm ▸ hz)
    let F (z : discBd B) : subBd P.Δ := ⟨f z.val, boundary.symm ▸ mem_image_of_mem f z.2⟩
    have Fcont : Continuous F := (cont.comp continuous_subtype_val).subtype_mk _
    have Finj : Function.Injective F := fun x y eq => Subtype.ext
      (injective (boundaryIn x.2) (boundaryIn y.2) (congrArg Subtype.val eq))
    have Fsurj : Function.Surjective F := by
      intro y
      have atBoundary : y.val ∈ f '' discBd B := boundary ▸ y.2
      obtain ⟨x, hx, eq⟩ := atBoundary
      exact ⟨⟨x, hx⟩, Subtype.ext eq⟩
    have compact : IsCompact (discBd B) := by
      rw [← GM14.IsClosedDisc.frontier_eq_discBd surface inner]
      exact isClosed_frontier.isCompact
    let : CompactSpace ↥(discBd B) := isCompact_iff_compactSpace.1 compact
    let E := (Equiv.ofBijective F ⟨Finj, Fsurj⟩).toHomeomorphOfContinuousClosed Fcont Fcont.isClosedMap
    obtain ⟨φ, _, agree⟩ := P.agrees_Δ
    let ψ := φ.trans E.symm
    let ν (v : V) : X := if hv : v ∈ K.vertexSet then (Γ.iso.vertexEquiv ⟨v, hv⟩).val else Classical.choice ‹Nonempty X›
    have registered (v : K.vertexSet) : ν v.val = (Γ.iso.vertexEquiv v).val := dite_eq_left v.2
    have oldOn (v : V) (hv : v ∈ Ω.bar) : ν v ∈ discBd B := by
      obtain ⟨hvK, atBd⟩ := orderA ▸ hv
      exact (registered ⟨v, hvK⟩).symm ▸ (boundaryA ▸ atBd)
    have point (v : V) (hv : v ∈ Ω.bar) {z : Circle}
        (hz : (φ z).val ∈ graphDrawingVertexSet P.Γ v) : (ψ z).val = ν v := by
      have hvK := hΩ hv
      have he : f (ψ z).val = (φ z).val := congrArg Subtype.val (E.apply_symm_apply (φ z))
      rw [graphDrawingVertexSet_eq_singleton P.Γ hvK, mem_singleton_iff, pos,
        ← registered ⟨v, hvK⟩] at hz
      exact injective (boundaryIn (ψ z).2) (boundaryIn (oldOn v hv)) (he.trans hz)
    refine ⟨ν, ψ, registered, oldOn, ?_⟩
    intro v₁ v₂ v₃ clockwise
    obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, at₁, at₂, at₃⟩ := agree.2 _ _ _ clockwise
    exact ⟨t₁, t₂, t₃, h₁, h₂, h₃, point v₁ (clockwise.2.1 _ (by simp)) at₁,
      point v₂ (clockwise.2.1 _ (by simp)) at₂, point v₃ (clockwise.2.1 _ (by simp)) at₃⟩

/-- The capped drawing displays the same nest, with its two rims interchanged. -/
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
  obtain ⟨N, P, graph, disc, nest, far, near, _⟩ := receiver_cylinder_registered_presentation_from_sphere
    surface sphere Γ outer inner contained drawing C D circuits apart closed boundaries between nested
  exact ⟨N, P, graph, disc, nest, far, near⟩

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
theorem receiver_registered_reference_cylinder_neighborhood (r q : ℕ) :
    let V := ReceiverCylinderVertex (r + 1) q
    ∃ (S : (receiverCylinderGrid (r + 1) q).Subgraph)
      (d : PlaneEmbedding S.spanningCoe S.verts)
      (P : ∀ i : Fin q, S.spanningCoe.Walk (receiverCylinderToe (r + 1) i)
        (receiverCylinderFinish (r + 1) i))
      (N : Neighborhood V (Sym2 V)) (R : Presentation N),
      N.G = (Graph.ofSimpleGraph S.spanningCoe).induce S.verts ∧
      IsClosedDisc R.Δ₀ ∧ (∃ C : Fin r → Graph V (Sym2 V), N.IsNest R C) ∧
      N.Ω₀.bar = range (receiverCylinderToe (r + 1) (q := q)) ∧
      N.Ω.bar = receiverCylinderRingVertices q (0 : Fin (r + 1)) ∧
      (∀ v, d.pt v = receiverComplexCoordinates (rectangularGridPoint v)) ∧
      d.U ⊆ interior (receiverCylinderOuter (r + 1) q) ∪ range (fun i => d.pt (receiverCylinderToe (r + 1) i)) ∧
      Pairwise (fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
      (∀ i, (P i).IsPath ∧ walkVertices (P i) ∩ N.Ω₀.bar = {receiverCylinderToe (r + 1) i} ∧
        walkVertices (P i) ∩ N.Ω.bar = {receiverCylinderFinish (r + 1) i}) ∧
      ∃ φ : Circle ≃ₜ discBd (receiverCylinderRingDisc q (0 : Fin (r + 1))),
        AgreesWithOArcHomeo d.pt N.Ω (discBd (receiverCylinderRingDisc q (0 : Fin (r + 1)))) φ := by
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
  obtain ⟨N, R, graph, closed, nest, far, near, ν, chart, chartPoint, agree⟩ :=
    receiver_cylinder_registered_presentation_from_sphere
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
  have oldPoint (v : V) (hv : v ∈ N.Ω.bar) : ν v = sph (d.pt v) := by
    obtain ⟨hvK, _⟩ := far ▸ hv
    exact (chartPoint ⟨v, hvK⟩).trans (register ⟨v, hvK⟩)
  let transport : discBd (D 0) ≃ₜ discBd (D' 0) :=
    (isOpenEmbedding_sph.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr (imgD 0).2.symm)
  let φ := chart.trans transport.symm
  have transported (z : Circle) : sph (φ z).val = (chart z).val :=
    congrArg Subtype.val (transport.apply_symm_apply (chart z))
  have agree' : AgreesWithOArcHomeo d.pt N.Ω (discBd (D 0)) φ := by
    refine ⟨fun v hv => ?_, ?_⟩
    · have place := agree.1 v hv
      rw [oldPoint v hv, (imgD 0).2] at place
      exact isOpenEmbedding_sph.injective.mem_set_image.1 place
    · intro v₁ v₂ v₃ clockwise
      obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, at₁, at₂, at₃⟩ := agree.2 v₁ v₂ v₃ clockwise
      have aligned (v : V) (hv : v ∈ N.Ω.bar) (t : ℝ) (eq : (chart (Circle.exp t)).val = ν v) :
          (φ (Circle.exp t)).val = d.pt v :=
        isOpenEmbedding_sph.injective ((transported _).trans (eq.trans (oldPoint v hv)))
      refine ⟨t₁, t₂, t₃, h₁, h₂, h₃, aligned v₁ (clockwise.2.1 _ (by simp)) _ at₁,
        aligned v₂ (clockwise.2.1 _ (by simp)) _ at₂, aligned v₃ (clockwise.2.1 _ (by simp)) _ at₃⟩
  refine ⟨S, d, P, N, R, graph, closed, ⟨J ∘ index, nest⟩, nearBar, farBar,
    points, support, apartP, ?_, φ, agree'⟩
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

/-- The reference cylinder has the prescribed exact rims, rails and nest. -/
theorem receiver_reference_cylinder_neighborhood (r q : ℕ) :
    let V := ReceiverCylinderVertex (r + 1) q
    ∃ (S : (receiverCylinderGrid (r + 1) q).Subgraph)
      (d : PlaneEmbedding S.spanningCoe S.verts)
      (P : ∀ i : Fin q, S.spanningCoe.Walk (receiverCylinderToe (r + 1) i)
        (receiverCylinderFinish (r + 1) i))
      (N : Neighborhood V (Sym2 V)) (R : Presentation N),
      N.G = (Graph.ofSimpleGraph S.spanningCoe).induce S.verts ∧
      IsClosedDisc R.Δ₀ ∧ (∃ C : Fin r → Graph V (Sym2 V), N.IsNest R C) ∧
      N.Ω₀.bar = range (receiverCylinderToe (r + 1) (q := q)) ∧
      N.Ω.bar = receiverCylinderRingVertices q (0 : Fin (r + 1)) ∧
      (∀ v, d.pt v = receiverComplexCoordinates (rectangularGridPoint v)) ∧
      d.U ⊆ interior (receiverCylinderOuter (r + 1) q) ∪ range (fun i => d.pt (receiverCylinderToe (r + 1) i)) ∧
      Pairwise (fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
      ∀ i, (P i).IsPath ∧ walkVertices (P i) ∩ N.Ω₀.bar = {receiverCylinderToe (r + 1) i} ∧
        walkVertices (P i) ∩ N.Ω.bar = {receiverCylinderFinish (r + 1) i} := by
  obtain ⟨S, d, Rail, N, P, graph, inner, nest, near, far, atPoint, drawn, apart, rail, _⟩ :=
    receiver_registered_reference_cylinder_neighborhood r q
  exact ⟨S, d, Rail, N, P, graph, inner, nest, near, far, atPoint, drawn, apart, rail⟩

private theorem receiver_relabel_circuit {V E W F : Type} (f : V ↪ W) (g : E ↪ F)
    {K C : Graph V E} (cycle : IsGraphCircuit K C) :
    IsGraphCircuit (relabelGraph f g K) (relabelGraph f g C) := by
  obtain ⟨hle, u, P, simple, pos, verts, edges⟩ := cycle
  refine ⟨relabelGraph_mono f g hle, f u, relabelWalk f g P, ?_, ?_, ?_, ?_⟩
  · rw [GraphWalk.IsSimpleClosed, support_relabelWalk, edges_relabelWalk, ← List.map_tail]
    exact ⟨simple.1.map f.injective, simple.2.map g.injective⟩
  · simpa only [GraphWalk.length, edges_relabelWalk, List.length_map] using pos
  · change f '' C.vertexSet = _
    rw [verts, support_relabelWalk]
    ext x
    exact List.mem_map.symm
  · change g '' C.edgeSet = _
    rw [edges, edges_relabelWalk]
    ext e
    exact List.mem_map.symm

private theorem receiver_relabel_subgraph_trace {V E W F X : Type} [TopologicalSpace X]
    (f : V ↪ W) (g : E ↪ F) {K C : Graph V E} (Γ : GraphDrawing K X) (hC : C ≤ K) :
    graphDrawingSubgraphU (relabelGraphDrawing f g Γ) (relabelGraph f g C) =
      graphDrawingSubgraphU Γ C := by
  have edge (e : E) (he : e ∈ C.edgeSet) :
      graphDrawingEdgeSet (relabelGraphDrawing f g Γ) (g e) = graphDrawingEdgeSet Γ e := by
    have hk := hC.edgeSet_mono he
    rw [graphDrawingEdgeSet_eq _ (mem_image_of_mem g hk), graphDrawingEdgeSet_eq _ hk]
    have eq : (Equiv.Set.image g K.edgeSet g.injective).symm ⟨g e, mem_image_of_mem g hk⟩ = ⟨e, hk⟩ :=
      (Equiv.symm_apply_eq _).2 rfl
    change (Γ.iso.edgeEquiv ((Equiv.Set.image g K.edgeSet g.injective).symm
      ⟨g e, mem_image_of_mem g hk⟩)).val = _
    rw [eq]
  ext x
  change x ∈ (⋃ v ∈ f '' C.vertexSet, graphDrawingVertexSet (relabelGraphDrawing f g Γ) v) ∪
    (⋃ e ∈ g '' C.edgeSet, closure (graphDrawingEdgeSet (relabelGraphDrawing f g Γ) e)) ↔ _
  constructor
  · rintro (h | h)
    · obtain ⟨_, ⟨v, hv, rfl⟩, ht⟩ := mem_iUnion₂.1 h
      exact Or.inl (mem_iUnion₂.2 ⟨v, hv, graphDrawingVertexSet_relabelGraphDrawing f g Γ v ▸ ht⟩)
    · obtain ⟨_, ⟨e, he, rfl⟩, ht⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨e, he, edge e he ▸ ht⟩)
  · rintro (h | h)
    · obtain ⟨v, hv, ht⟩ := mem_iUnion₂.1 h
      exact Or.inl (mem_iUnion₂.2 ⟨f v, mem_image_of_mem f hv,
        (graphDrawingVertexSet_relabelGraphDrawing f g Γ v).symm ▸ ht⟩)
    · obtain ⟨e, he, ht⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨g e, mem_image_of_mem g he, (edge e he).symm ▸ ht⟩)

/-- Transport a cylinder presentation and its exact nest into the labels
of the matched graph, keeping the drawing and all of its ring traces. -/
theorem receiver_relabel_cylinder_presentation {V E W F : Type} (f : V ↪ W) (g : E ↪ F)
    {N : Neighborhood V E} (P : Presentation N) (inner : IsClosedDisc P.Δ₀)
    {r : ℕ} (C : Fin r → Graph V E) (nest : N.IsNest P C) :
    ∃ (M : Neighborhood W F) (Q : Presentation M),
      M.G = relabelGraph f g N.G ∧ M.Ω = relabelCyclicPerm f N.Ω ∧ M.Ω₀ = relabelCyclicPerm f N.Ω₀ ∧
      IsClosedDisc Q.Δ₀ ∧ M.IsNest Q (relabelGraph f g ∘ C) := by
  let M : Neighborhood W F :=
    ⟨relabelGraph f g N.G, relabelCyclicPerm f N.Ω, relabelCyclicPerm f N.Ω₀,
      N.finite_V.image f, N.finite_E.image g, image_mono N.bar_subset, image_mono N.bar₀_subset⟩
  let Q : Presentation M := by
    refine ⟨relabelGraphDrawing f g P.Γ, P.Δ, P.Δ₀, P.isClosedDisc_Δ, P.Δ₀_subset_Δ, P.U_subset, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [graphDrawingVertexSet_relabelGraphDrawing]
      change _ ↔ f v ∈ f '' N.Ω.bar
      rw [f.injective.mem_set_image]
      exact P.mem_bd_Δ_iff v hv
    · rintro _ ⟨v, hv, rfl⟩
      rw [graphDrawingVertexSet_relabelGraphDrawing]
      change _ ↔ f v ∈ f '' N.Ω₀.bar
      rw [f.injective.mem_set_image]
      exact P.mem_bd_Δ₀_iff v hv
    · obtain ⟨φ, orient, agree⟩ := P.agrees_Δ
      exact ⟨φ, orient, drawingAgreesWithOArcHomeo_relabel f g _ _ _ _ agree⟩
    · rcases P.agrees_Δ₀ with ⟨h, emp⟩ | ⟨h, φ, orient, agree⟩
      · refine Or.inl ⟨h, ?_⟩
        change f '' N.Ω₀.bar = ∅
        rw [emp, image_empty]
      · exact Or.inr ⟨h, φ, orient, drawingAgreesWithOArcHomeo_relabel f g _ _ _ _ agree⟩
  obtain ⟨circuits, apart, D, disc, containment, order⟩ := nest
  refine ⟨M, Q, rfl, rfl, rfl, inner, (fun i => receiver_relabel_circuit f g (circuits i)), ?_,
    D, ?_, containment, order⟩
  · intro i j ne
    exact (Set.disjoint_image_iff f.injective).2 (apart ne)
  · intro i
    exact ⟨(disc i).1, (disc i).2.trans (receiver_relabel_subgraph_trace f g P.Γ (circuits i).1).symm⟩

/-- Relabel the given reference cylinder and its rails while retaining their
exact contacts with both rims. -/
theorem receiver_label_cylinder_neighborhood {r q : ℕ} {W : Type}
    (f : ReceiverCylinderVertex (r + 1) q ↪ W)
    (S : (receiverCylinderGrid (r + 1) q).Subgraph)
    (W₀ : ∀ i : Fin q, S.spanningCoe.Walk (receiverCylinderToe (r + 1) i)
      (receiverCylinderFinish (r + 1) i))
    {N : Neighborhood (ReceiverCylinderVertex (r + 1) q) (Sym2 (ReceiverCylinderVertex (r + 1) q))}
    (P : Presentation N) (C : Fin r → Graph (ReceiverCylinderVertex (r + 1) q) (Sym2 (ReceiverCylinderVertex (r + 1) q)))
    (graph : N.G = (Graph.ofSimpleGraph S.spanningCoe).induce S.verts)
    (inner : IsClosedDisc P.Δ₀) (nest : N.IsNest P C)
    (near : N.Ω₀.bar = range (receiverCylinderToe (r + 1) (q := q)))
    (far : N.Ω.bar = receiverCylinderRingVertices q (0 : Fin (r + 1)))
    (apart : Pairwise (fun i j => Disjoint (walkVertices (W₀ i)) (walkVertices (W₀ j))))
    (rails : ∀ i, (W₀ i).IsPath ∧ walkVertices (W₀ i) ∩ N.Ω₀.bar = {receiverCylinderToe (r + 1) i} ∧
      walkVertices (W₀ i) ∩ N.Ω.bar = {receiverCylinderFinish (r + 1) i}) :
    let m := r + 1
    let g : Sym2 (ReceiverCylinderVertex m q) ↪ Sym2 W := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
    ∃ (M : Neighborhood W (Sym2 W)) (P : Presentation M) (C : Fin r → Graph W (Sym2 W))
      (R : Fin q → Graph W (Sym2 W)),
      M.G = relabelGraph f g ((Graph.ofSimpleGraph S.spanningCoe).induce S.verts) ∧
      M.Ω₀ = relabelCyclicPerm f N.Ω₀ ∧ M.Ω = relabelCyclicPerm f N.Ω ∧
      IsClosedDisc P.Δ₀ ∧ M.IsNest P C ∧
      M.Ω₀.bar = range (f ∘ receiverCylinderToe m (q := q)) ∧
      M.Ω.bar = f '' receiverCylinderRingVertices q (0 : Fin m) ∧
      Disjoint M.Ω₀.bar M.Ω.bar ∧
      Pairwise (fun i j => Disjoint (R i).vertexSet (R j).vertexSet) ∧
      ∀ i, IsGraphPathWithEnds M.G (R i) (f (receiverCylinderToe m i)) (f (receiverCylinderFinish m i)) ∧
        (R i).vertexSet ∩ M.Ω₀.bar = {f (receiverCylinderToe m i)} ∧
        (R i).vertexSet ∩ M.Ω.bar = {f (receiverCylinderFinish m i)} := by
  intro m g
  have subset (i : Fin q) : walkVertices (W₀ i) ⊆ S.verts := by
    intro v hv
    by_cases eq : v = receiverCylinderFinish m i
    · subst v
      have h : receiverCylinderFinish m i ∈ walkVertices (W₀ i) ∩ N.Ω.bar :=
        (rails i).2.2.symm ▸ mem_singleton _
      change receiverCylinderFinish m i ∈ ((Graph.ofSimpleGraph S.spanningCoe).induce S.verts).vertexSet
      exact graph ▸ N.bar_subset h.2
    · obtain ⟨e, he, hv'⟩ := (Walk.mem_support_iff_exists_mem_edges.1 hv).resolve_left eq
      have he' := (W₀ i).edges_subset_edgeSet he
      rw [SimpleGraph.Subgraph.edgeSet_spanningCoe] at he'
      exact S.mem_verts_of_mem_edge he' hv'
  have path (i : Fin q) :
      ∃ R : Graph (ReceiverCylinderVertex m q) (Sym2 (ReceiverCylinderVertex m q)),
        IsGraphPathWithEnds N.G R (receiverCylinderToe m i) (receiverCylinderFinish m i) ∧
        R.vertexSet = walkVertices (W₀ i) := by
    obtain ⟨R, hR, verts, _⟩ := receiver_path_of_walk (W₀ i) (rails i).1
      (fun v hv => show v ∈ ((Graph.ofSimpleGraph S.spanningCoe).induce S.verts).vertexSet from subset i hv)
      (K := (Graph.ofSimpleGraph S.spanningCoe).induce S.verts)
      (fun u v He adj => ⟨⟨rfl, S.spanningCoe.mem_edgeSet.2 adj⟩,
        subset i (Walk.mem_support_of_mem_edges He (Sym2.mem_mk_left u v)),
        subset i (Walk.mem_support_of_mem_edges He (Sym2.mem_mk_right u v))⟩)
    exact ⟨R, graph.symm ▸ hR, verts⟩
  choose R pathR vertices using path
  obtain ⟨M, Q, graph', outer', inner', hQ, hNest⟩ := receiver_relabel_cylinder_presentation f g P inner C nest
  have hNear : M.Ω₀.bar = f '' N.Ω₀.bar := congrArg CyclicPerm.bar inner'
  have hFar : M.Ω.bar = f '' N.Ω.bar := congrArg CyclicPerm.bar outer'
  refine ⟨M, Q, relabelGraph f g ∘ C, relabelGraph f g ∘ R,
    graph'.trans (congrArg (relabelGraph f g) graph), inner', outer', hQ, hNest, ?_,
    hFar.trans (congrArg (image f) far), ?_, ?_, ?_⟩
  · rw [hNear, near, range_comp]
  · rw [hNear, hFar]
    refine (Set.disjoint_image_iff f.injective).2 (disjoint_left.2 ?_)
    rw [near, far]
    rintro _ ⟨i, rfl⟩ h
    change (((⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) = receiverCylinderBottom (0 : Fin m) ∨
      (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) = receiverCylinderTop (0 : Fin m)) ∧ _) ∨
      (_ ∧ receiverCylinderBottom (0 : Fin m) ≤ (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ∧
        (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≤ receiverCylinderTop (0 : Fin m)) at h
    rcases h with ⟨h | h, _⟩ | ⟨_, _, h⟩
    · have h := congrArg Fin.val h
      change 2 * m + 3 = m - 0 at h
      omega
    · have h := congrArg Fin.val h
      change 2 * m + 3 = m + 0 + 2 at h
      omega
    · change 2 * m + 3 ≤ m + 0 + 2 at h
      omega
  · intro i j ne
    change Disjoint (f '' (R i).vertexSet) (f '' (R j).vertexSet)
    rw [vertices, vertices]
    exact (Set.disjoint_image_iff f.injective).2 (apart ne)
  · intro i
    refine ⟨graph'.symm ▸ isGraphPathWithEnds_relabelGraph f g (pathR i), ?_, ?_⟩
    · change (f '' (R i).vertexSet) ∩ M.Ω₀.bar = _
      rw [hNear, ← Set.image_inter f.injective, vertices, (rails i).2.1, image_singleton]
    · change (f '' (R i).vertexSet) ∩ M.Ω.bar = _
      rw [hFar, ← Set.image_inter f.injective, vertices, (rails i).2.2, image_singleton]

/-- Realise the concrete reference cylinder on its chosen graph labels. -/
theorem receiver_labelled_reference_cylinder (r q : ℕ) {W : Type}
    (f : ReceiverCylinderVertex (r + 1) q ↪ W) :
    let m := r + 1
    let g : Sym2 (ReceiverCylinderVertex m q) ↪ Sym2 W := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
    ∃ (S : (receiverCylinderGrid m q).Subgraph)
      (N : Neighborhood W (Sym2 W)) (P : Presentation N) (C : Fin r → Graph W (Sym2 W))
      (R : Fin q → Graph W (Sym2 W)),
      N.G = relabelGraph f g ((Graph.ofSimpleGraph S.spanningCoe).induce S.verts) ∧
      IsClosedDisc P.Δ₀ ∧ N.IsNest P C ∧
      N.Ω₀.bar = range (f ∘ receiverCylinderToe m (q := q)) ∧
      N.Ω.bar = f '' receiverCylinderRingVertices q (0 : Fin m) ∧
      Disjoint N.Ω₀.bar N.Ω.bar ∧
      Pairwise (fun i j => Disjoint (R i).vertexSet (R j).vertexSet) ∧
      ∀ i, IsGraphPathWithEnds N.G (R i) (f (receiverCylinderToe m i)) (f (receiverCylinderFinish m i)) ∧
        (R i).vertexSet ∩ N.Ω₀.bar = {f (receiverCylinderToe m i)} ∧
        (R i).vertexSet ∩ N.Ω.bar = {f (receiverCylinderFinish m i)} := by
  intro m g
  obtain ⟨S, _, W₀, N, P, graph, inner, ⟨C, nest⟩, near, far, _, _, apart, rails⟩ :=
    receiver_reference_cylinder_neighborhood r q
  obtain ⟨M, Q, D, R, graph', _, _, rest⟩ :=
    receiver_label_cylinder_neighborhood f S W₀ P C graph inner nest near far apart rails
  exact ⟨S, M, Q, D, R, graph', rest⟩

private theorem receiver_clockwise_seq_of_triples {V : Type} {Ω Ψ : CyclicPerm V} {f : V → V}
    (bar : MapsTo f Ω.bar Ψ.bar) (inj : InjOn f Ω.bar)
    (triples : ∀ x y z, Ω.IsClockwise3 x y z → Ψ.IsClockwise3 (f x) (f y) (f z))
    {L : List V} (cw : Ω.IsClockwiseSeq L) : Ψ.IsClockwiseSeq (L.map f) := by
  have target : {v | v ∈ L.map f} ⊆ Ψ.bar := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact bar (cw.2.1 y hy)
  refine ⟨cw.1.map_on (fun x hx y hy he => inj (cw.2.1 x hx) (cw.2.1 y hy) he), fun _ h => target h, ?_⟩
  intro i hi
  simp only [List.length_map, List.getElem_map] at hi ⊢
  let x := L[i]
  let y := L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
  have hx : x ∈ L := List.getElem_mem _
  have hy : y ∈ L := List.getElem_mem _
  have hxb := cw.2.1 x hx
  have hyb := cw.2.1 y hy
  have hfx : f x ∈ L.map f := List.mem_map.2 ⟨x, hx, rfl⟩
  have hfy : f y ∈ L.map f := List.mem_map.2 ⟨y, hy, rfl⟩
  by_cases same : x = y
  · have all (z : V) (hz : z ∈ L) : z = x := by
      by_contra ne
      have first : Ω.FirstHitIn {v | v ∈ L} x y := cw.2.2 i hi
      rw [← same] at first
      exact (Ω.not_firstHitIn_self hxb (cw.2.1 z hz) hz ne) first
    obtain ⟨u, first⟩ := Ψ.exists_firstHitIn (X := {v | v ∈ L.map f}) (bar hxb) ⟨f x, bar hxb, hfx⟩
    obtain ⟨z, hz, hz'⟩ := List.mem_map.1 first.mem_set
    have eq : u = f y := hz'.symm.trans (congrArg f ((all z hz).trans same))
    exact eq ▸ first
  · apply (Ψ.firstHitIn_iff_disjoint_interval target hfx hfy (inj.ne hxb hyb same)).2
    refine disjoint_left.2 fun u hu huL => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 huL
    have zxb : z ≠ x := fun e => hu.1.2 (Or.inl (congrArg f e))
    have zyb : z ≠ y := fun e => hu.1.2 (Or.inr (congrArg f e))
    have hzb := cw.2.1 z hz
    have before : z ∈ Ω.interval x y := by
      refine ⟨⟨hzb, fun he => he.elim zxb zyb⟩, ?_⟩
      rcases Ω.isClockwise3_trichotomy hxb hzb hyb zxb.symm same zyb with h | h
      · exact h.1
      · exact (h.2 (by
          rcases Ψ.isClockwise3_trichotomy (bar hxb) (bar hzb) (bar hyb)
            (inj.ne hxb hzb zxb.symm) (inj.ne hxb hyb same) (inj.ne hzb hyb zyb) with hu' | hu'
          · exact (hu'.2 (triples _ _ _ h.1)).elim
          · exact (hu'.2 hu.2).elim)).elim
    exact disjoint_left.1 ((Ω.firstHitIn_iff_disjoint_interval (fun _ h => cw.2.1 _ h)
      hx hy same).1 (cw.2.2 i hi)) before hz

/-- Glue a registered cylinder to the retained obstruction on the same
labels. The truncation can use the cylinder's inner order. The obstruction
uses the order at the other ends of the prolongations. -/
theorem receiver_join_cylinder_of_near_bar {V E I : Type} [Finite V] [Finite E]
    {S : Society V E} {N : Neighborhood V E} (P : Presentation N) (inner : IsClosedDisc P.Δ₀)
    (G : Graph V E) (left : S.G ≤ G) (right : N.G ≤ G)
    (union : subgraphUnion G S.G N.G = G) (innerBar : N.Ω₀.bar = S.Ω.bar)
    (shared : S.G.vertexSet ∩ N.G.vertexSet = S.Ω.bar) (rims : Disjoint N.Ω₀.bar N.Ω.bar)
    {r : ℕ} (C : Fin r → Graph V E) (nest : N.IsNest P C)
    (a b : I ↪ V) (aRange : range a = S.Ω.bar)
    (rail : I → Graph V E) (path : ∀ i, IsGraphPathWithEnds N.G (rail i) (a i) (b i))
    (near : ∀ i, (rail i).vertexSet ∩ N.Ω₀.bar = {a i})
    (far : ∀ i, (rail i).vertexSet ∩ N.Ω.bar = {b i})
    (apart : Pairwise fun i j => Disjoint (rail i).vertexSet (rail j).vertexSet)
    (order : ∀ i j k, S.Ω.IsClockwise3 (a i) (a j) (a k) → N.Ω.IsClockwise3 (b i) (b j) (b k))
    (obstruction : HasSocietyObstruction S) :
    ∃ U : Society V E, U.G = G ∧ U.Ω = N.Ω ∧ IsNestedSociety U r ∧ HasSocietyObstruction U := by
  classical
  let U : Society V E := ⟨G, N.Ω, Set.toFinite _, Set.toFinite _, N.bar_subset.trans right.vertexSet_mono⟩
  have indexExists (x : S.Ω.bar) : ∃ i, a i = x.val := by
    have hx : x.val ∈ range a := aRange.symm ▸ x.property
    exact hx
  let index (x : S.Ω.bar) : I := (indexExists x).choose
  have base (x : S.Ω.bar) : a (index x) = x.val := (indexExists x).choose_spec
  let tip (x : V) : V := if h : x ∈ S.Ω.bar then b (index ⟨x, h⟩) else x
  let Q (x : V) : Graph V E := if h : x ∈ S.Ω.bar then rail (index ⟨x, h⟩) else noEdge ∅ E
  have htip (x : S.Ω.bar) : tip x.val = b (index x) := dite_eq_left x.property
  have hQ (x : S.Ω.bar) : Q x.val = rail (index x) := dite_eq_left x.property
  have hT (x : S.Ω.bar) : tip x.val ∈ U.Ω.bar := by
    rw [htip]
    exact (show b (index x) ∈ (rail (index x)).vertexSet ∩ N.Ω.bar from far (index x) ▸ mem_singleton _).2
  have hInj : InjOn tip S.Ω.bar := by
    intro x hx y hy he
    have h := he
    rw [htip ⟨x, hx⟩, htip ⟨y, hy⟩] at h
    exact (base ⟨x, hx⟩).symm.trans ((congrArg a (b.injective h)).trans (base ⟨y, hy⟩))
  let prolong : ReceiverBoundaryProlongation S U :=
    { core := left
      tip := tip
      rail := Q
      railPath := fun x hx => by
        rw [htip ⟨x, hx⟩, hQ ⟨x, hx⟩]
        simpa only [base] using (path (index ⟨x, hx⟩)).mono right
      meetsCore := fun x hx => by
        rw [hQ ⟨x, hx⟩]
        refine subset_antisymm ?_ ?_
        · rintro z ⟨hz, core⟩
          have claim : z ∈ S.Ω.bar :=
            shared ▸ ⟨core, (path (index ⟨x, hx⟩)).1.vertexSet_mono hz⟩
          have contact : z ∈ (rail (index ⟨x, hx⟩)).vertexSet ∩ N.Ω₀.bar :=
            ⟨hz, innerBar.symm ▸ claim⟩
          have eq : z = a (index ⟨x, hx⟩) := mem_singleton_iff.1 (near (index ⟨x, hx⟩) ▸ contact)
          exact mem_singleton_iff.2 (eq.trans (base ⟨x, hx⟩))
        · rintro z hz
          rw [mem_singleton_iff.1 hz]
          exact ⟨by simpa only [base] using (path (index ⟨x, hx⟩)).left_mem, S.bar_subset hx⟩
      meetsRim := fun x hx => by
        rw [hQ ⟨x, hx⟩, htip ⟨x, hx⟩]
        exact far (index ⟨x, hx⟩)
      apart := fun x y hx hy ne => by
        rw [hQ ⟨x, hx⟩, hQ ⟨y, hy⟩]
        exact apart (fun eq => ne ((base ⟨x, hx⟩).symm.trans ((congrArg a eq).trans (base ⟨y, hy⟩))))
      rimDisjoint := disjoint_left.2 fun z hz rim =>
        disjoint_left.1 rims (innerBar.symm ▸ (shared ▸ ⟨hz, N.bar_subset rim⟩)) rim
      order := fun _ seq =>
        receiver_clockwise_seq_of_triples (fun _ hx => hT ⟨_, hx⟩) hInj (by
          intro x y z cw
          let hx : S.Ω.bar := ⟨x, cw.2.1 _ (by simp)⟩
          let hy : S.Ω.bar := ⟨y, cw.2.1 _ (by simp)⟩
          let hz : S.Ω.bar := ⟨z, cw.2.1 _ (by simp)⟩
          rw [htip hx, htip hy, htip hz]
          apply order
          simpa only [base] using cw) seq }
  refine ⟨U, rfl, rfl, ?_, prolong.extend_obstruction obstruction⟩
  let T : Society V E := ⟨S.G, N.Ω₀, S.finite_V, S.finite_E, innerBar.symm ▸ S.bar_subset⟩
  exact receiver_nested_of_exact_presentation (T := T) P inner left right union rfl rfl
    (shared.trans innerBar.symm) C nest

/-- Glue a registered cylinder whose inner order is the given society order. -/
theorem receiver_join_registered_cylinder {V E I : Type} [Finite V] [Finite E]
    {S : Society V E} {N : Neighborhood V E} (P : Presentation N) (inner : IsClosedDisc P.Δ₀)
    (G : Graph V E) (left : S.G ≤ G) (right : N.G ≤ G)
    (union : subgraphUnion G S.G N.G = G) (innerOrder : N.Ω₀ = S.Ω)
    (shared : S.G.vertexSet ∩ N.G.vertexSet = S.Ω.bar) (rims : Disjoint N.Ω₀.bar N.Ω.bar)
    {r : ℕ} (C : Fin r → Graph V E) (nest : N.IsNest P C)
    (a b : I ↪ V) (aRange : range a = S.Ω.bar)
    (rail : I → Graph V E) (path : ∀ i, IsGraphPathWithEnds N.G (rail i) (a i) (b i))
    (near : ∀ i, (rail i).vertexSet ∩ N.Ω₀.bar = {a i})
    (far : ∀ i, (rail i).vertexSet ∩ N.Ω.bar = {b i})
    (apart : Pairwise fun i j => Disjoint (rail i).vertexSet (rail j).vertexSet)
    (order : ∀ i j k, S.Ω.IsClockwise3 (a i) (a j) (a k) → N.Ω.IsClockwise3 (b i) (b j) (b k))
    (obstruction : HasSocietyObstruction S) :
    ∃ U : Society V E, U.G = G ∧ U.Ω = N.Ω ∧ IsNestedSociety U r ∧ HasSocietyObstruction U :=
  receiver_join_cylinder_of_near_bar P inner G left right union (congrArg CyclicPerm.bar innerOrder)
    shared rims C nest a b aRange rail path near far apart order obstruction

section ObstructionRelabel

variable {V E W F : Type} (f : V ↪ W) (g : E ↪ F)

private theorem receiver_relabel_interval (Ω : CyclicPerm V) (a b : V) :
    (relabelCyclicPerm f Ω).interval (f a) (f b) = f '' Ω.interval a b := by
  have ord (c : V) :
      (relabelCyclicPerm f Ω).IsClockwise3 (f a) (f c) (f b) ↔ Ω.IsClockwise3 a c b :=
    isClockwiseSeq_relabelCyclicPerm_iff f Ω [a, c, b]
  apply subset_antisymm
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := hz.1.1
    exact ⟨x, ⟨⟨hx, fun h => hz.1.2 (h.imp (congrArg f) (congrArg f))⟩, (ord x).1 hz.2⟩, rfl⟩
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨⟨⟨x, hx.1.1, rfl⟩, fun h => hx.1.2 (h.imp (fun e => f.injective e)
      (fun e => f.injective e))⟩, (ord x).2 hx.2⟩

private theorem receiver_relabel_closed_interval (Ω : CyclicPerm V) (a b : V) :
    closedSocietyInterval (relabelCyclicPerm f Ω) (f a) (f b) = f '' closedSocietyInterval Ω a b := by
  simp [closedSocietyInterval, receiver_relabel_interval f, image_union, image_insert_eq]

private theorem receiver_relabel_reverse (Ω : CyclicPerm V) :
    relabelCyclicPerm f Ω.reverse = (relabelCyclicPerm f Ω).reverse := by
  apply cyclicPerm_ext (Ω := relabelCyclicPerm f Ω.reverse) (Ω' := (relabelCyclicPerm f Ω).reverse) rfl
  funext z
  by_cases h : z ∈ (relabelCyclicPerm f Ω).bar
  · obtain ⟨x, hx, rfl⟩ := h
    change relabelCyclicPerm f Ω.reverse (f x) = (relabelCyclicPerm f Ω).invFunBar (f x)
    rw [relabelCyclicPerm_apply]
    have he : relabelCyclicPerm f Ω (f (Ω.invFunBar x)) = f x := by
      rw [relabelCyclicPerm_apply, Ω.toFun_invFunBar hx]
    rw [← he, (relabelCyclicPerm f Ω).invFunBar_toFun (show
      f (Ω.invFunBar x) ∈ (relabelCyclicPerm f Ω).bar from ⟨_, Ω.invFunBar_mem hx, rfl⟩)]
    rfl
  · have outside {V' : Type} (Ψ : CyclicPerm V') (x : V') (hx : x ∉ Ψ.bar) : Ψ.invFunBar x = x := by
      classical
      unfold CyclicPerm.invFunBar
      rw [dite_eq_right]
      rintro ⟨y, hy, rfl⟩
      exact hx (Ψ.bijOn.mapsTo hy)
    change relabelPermFun f Ω.reverse z = (relabelCyclicPerm f Ω).invFunBar z
    rw [outside _ _ h]
    by_cases hR : z ∈ range f
    · obtain ⟨x, rfl⟩ := hR
      rw [relabelPermFun_apply]
      exact congrArg f (outside Ω x (fun hx => h ⟨x, hx, rfl⟩))
    · unfold relabelPermFun
      exact dite_eq_right hR

private theorem receiver_relabel_bump {S : Society V E} {P : Graph V E} {a b : V}
    (h : IsBump S P a b) : IsBump (relabelSociety f g S) (relabelGraph f g P) (f a) (f b) := by
  refine ⟨⟨isGraphPathWithEnds_relabelGraph f g h.1.1, f.injective.ne h.1.2.1,
    mem_image_of_mem f h.1.2.2.1, mem_image_of_mem f h.1.2.2.2⟩, ?_⟩
  change (f '' P.vertexSet) ∩ (f '' S.Ω.bar) ⊆ {f a, f b}
  simpa only [Set.image_inter f.injective, image_insert_eq, image_singleton] using
    (image_mono (f := f) h.2)

private theorem receiver_relabel_neck {S : Society V E} {L : Graph V E} {Z : Set V} {u v : V}
    (h : IsTurtleNeck S u v L Z) :
    IsTurtleNeck (relabelSociety f g S) (f u) (f v) (relabelGraph f g L) (f '' Z) := by
  classical
  rcases h with ⟨b, rfl⟩ | ⟨x, y, P, Q, hx, hy, p, q, meet, hL, hZ⟩
  · exact Or.inl ⟨receiver_relabel_bump f g b, image_empty _⟩
  · let Ω := relabelCyclicPerm f S.Ω
    have ord : Ω.IsClockwise3 (f u) (f x) (f y) ↔ S.Ω.IsClockwise3 u x y :=
      isClockwiseSeq_relabelCyclicPerm_iff f S.Ω [u, x, y]
    have concl (z : V) (hz : z ∈ closedSocietyInterval S.Ω u v) :
        f z ∈ closedSocietyInterval Ω (f u) (f v) :=
      (receiver_relabel_closed_interval f S.Ω u v).symm ▸ mem_image_of_mem f hz
    refine Or.inr ⟨f x, f y, relabelGraph f g P, relabelGraph f g Q, concl x hx, concl y hy,
      receiver_relabel_bump f g p, receiver_relabel_bump f g q, ?_, ?_, ?_⟩
    · change (f '' P.vertexSet) ∩ (f '' Q.vertexSet) ⊆ {f u, f x} ∩ {f v, f y}
      have hm := image_mono (f := f) meet
      simpa only [Set.image_inter f.injective, image_insert_eq, image_singleton] using hm
    · exact (congrArg (relabelGraph f g) hL).trans (relabelGraph_subgraphUnion f g _ _)
    · change f '' Z = (if f x = f y then {f x}
          else if Ω.IsClockwise3 (f u) (f x) (f y) ∨ f x = f u ∨ f y = f v then
            closedSocietyInterval Ω (f x) (f y) else closedSocietyInterval Ω (f y) (f x))
      rw [hZ]
      simp only [ord, f.injective.eq_iff]
      by_cases he : x = y
      · simp [he]
      · by_cases ho : S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v <;>
          simp [he, ho, Ω, receiver_relabel_closed_interval f]

/-- Transport an obstruction from the abstract cut witness to its
registered graph labels. The connector intervals, leg attachments and
all path-support constraints refer to the relabelled cyclic order. -/
theorem receiver_relabel_obstruction (S : Society V E) (h : HasSocietyObstruction S) :
    HasSocietyObstruction (relabelSociety f g S) := by
  let S' := relabelSociety f g S
  have clockwise {L : List V} (hL : S.Ω.IsClockwiseSeq L) :
      S'.Ω.IsClockwiseSeq (L.map f) :=
    (isClockwiseSeq_relabelCyclicPerm_iff f S.Ω L).2 hL
  have apart {A B : Set V} (hAB : Disjoint A B) : Disjoint (f '' A) (f '' B) :=
    (Set.disjoint_image_iff f.injective).2 hAB
  have noContain {A B : Set V} (hAB : ¬ A ⊆ B) : ¬ f '' A ⊆ f '' B :=
    fun h => hAB fun _ hx => f.injective.mem_set_image.1 (h (mem_image_of_mem f hx))
  rcases h with h | h | h | h
  · obtain ⟨u, v, P, N, Z, a, b, Q, cw, leg₀, leg₁, neck, legsApart, apart₀, apart₁, bne, ends,
      only₀, only₁, body⟩ := h
    refine Or.inl ⟨f ∘ u, f ∘ v, relabelGraph f g ∘ P, relabelGraph f g N, f '' Z, f ∘ a, f ∘ b,
      relabelGraph f g ∘ Q, clockwise cw, receiver_relabel_bump f g leg₀,
      receiver_relabel_bump f g leg₁, receiver_relabel_neck f g neck, apart legsApart, apart apart₀,
      apart apart₁, f.injective.ne bne, ?_, ?_, ?_, ?_⟩
    · intro i
      simpa only [Function.comp_apply, vertexSet_relabelGraph, relabelSociety_Ω, receiver_relabel_closed_interval f,
        image_union, image_insert_eq, image_singleton, Set.image_sdiff f.injective] using
        (mem_image_of_mem f (ends i))
    · simpa only [Function.comp_apply, vertexSet_relabelGraph, relabelSociety_Ω, receiver_relabel_closed_interval f,
        image_union, image_insert_eq, image_singleton] using noContain only₀
    · simpa only [Function.comp_apply, vertexSet_relabelGraph, relabelSociety_Ω, receiver_relabel_closed_interval f,
        image_union, image_insert_eq, image_singleton] using noContain only₁
    · intro i
      refine ⟨?_, isGraphPathWithEnds_relabelGraph f g (body i).2.1, ?_⟩
      · simpa only [Function.comp_apply, relabelSociety_Ω, receiver_relabel_interval f, Set.image_sdiff f.injective] using
          mem_image_of_mem f (body i).1
      · simpa only [Function.comp_apply, vertexSet_relabelGraph, relabelCyclicPerm_bar,
          relabelSociety_Ω, ← image_union, ← image_singleton, ← image_insert_eq,
          ← Set.image_sdiff f.injective] using apart (body i).2.2
  · obtain ⟨u, v, P, cw, paths, sep⟩ := h
    exact Or.inr (Or.inl ⟨f ∘ u, f ∘ v, relabelGraph f g ∘ P, clockwise cw,
      fun i => receiver_relabel_bump f g (paths i), fun _ _ ne => apart (sep ne)⟩)
  · obtain ⟨u, v, P, cw, paths, meet⟩ := h
    refine Or.inr (Or.inr (Or.inl ⟨f ∘ u, f ∘ v, relabelGraph f g ∘ P, ?_,
      fun i => receiver_relabel_bump f g (paths i), ?_⟩))
    · rcases cw with h | h | ⟨eq, h⟩
      · exact Or.inl (clockwise h)
      · exact Or.inr (Or.inl (clockwise h))
      · exact Or.inr (Or.inr ⟨congrArg f eq, clockwise h⟩)
    · intro i j ne w hw
      change w ∈ (f '' (P i).vertexSet) ∩ (f '' (P j).vertexSet) at hw
      rw [← Set.image_inter f.injective] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have h' := meet i j ne z hz
      exact ⟨congrArg f h'.1, congrArg f h'.2.1, h'.2.2⟩
  · obtain ⟨u, v, P, Q, a, b, Ω, orient, cw, paths, sep, conn, aPos, bPos, away⟩ := h
    let Ψ := relabelCyclicPerm f Ω
    have hOrient : Ψ = S'.Ω ∨ Ψ = S'.Ω.reverse := by
      rcases orient with h | h
      · exact Or.inl (congrArg (relabelCyclicPerm f) h)
      · exact Or.inr ((congrArg (relabelCyclicPerm f) h).trans (receiver_relabel_reverse f S.Ω))
    refine Or.inr (Or.inr (Or.inr ⟨f ∘ u, f ∘ v, relabelGraph f g ∘ P, relabelGraph f g Q,
      f a, f b, Ψ, hOrient, (isClockwiseSeq_relabelCyclicPerm_iff f Ω _).2 cw,
      fun i => receiver_relabel_bump f g (paths i), fun _ _ ne => apart (sep ne),
      isGraphPathWithEnds_relabelGraph f g conn, ?_, ?_, ?_⟩))
    · simpa only [Function.comp_apply, vertexSet_relabelGraph, Ψ, receiver_relabel_closed_interval f,
        ← image_union, ← image_singleton, ← image_insert_eq, ← Set.image_sdiff f.injective] using
        mem_image_of_mem f aPos
    · simpa only [Function.comp_apply, vertexSet_relabelGraph, Ψ, receiver_relabel_closed_interval f,
        ← image_union, ← image_singleton, ← image_insert_eq, ← Set.image_sdiff f.injective] using
        mem_image_of_mem f bPos
    · simpa only [Function.comp_apply, vertexSet_relabelGraph, ← image_iUnion, ← image_singleton,
        ← image_insert_eq, ← Set.image_sdiff f.injective] using apart away

end ObstructionRelabel

end Paper2.HighTangle
