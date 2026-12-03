module

public import Paper2.HighTangle.PlaneFaceSystem
import GraphMinor.HP25.SplitTools
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.HP25 GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14.Whitney
  Set SimpleGraph Topology

variable {V : Type} {G : SimpleGraph V}

private theorem cycle_zip_of_walk {a : V} (P : G.Walk a a) (hP : P.IsCycle) :
    P.support.dropLast.zip (P.support.dropLast.rotate 1) = P.support.zip P.support.tail := by
  cases P with
  | nil => exact (hP.not_nil Walk.Nil.nil).elim
  | @cons _ _ _ e Q =>
    have hs : (Walk.cons e Q).support = a :: Q.support.dropLast ++ [a] := by
      rw [Walk.support_cons, List.cons_append, Q.dropLast_support_concat]
    rw [hs]
    simp only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil]
    exact zip_rotate_one_cons _ _

/-- Removing the repeated final vertex gives the cyclic vertex list. -/
theorem cycle_list_of_walk {a : V} (P : G.Walk a a) (hP : P.IsCycle) :
    IsCycleList G P.support.dropLast := by
  refine ⟨?_, hP.nodup_dropLast_support, ?_⟩
  · have h := hP.three_le_length
    simpa using h
  · rw [cycle_zip_of_walk P hP]
    exact isChain_iff_zip.mp P.isChain_adj_support

private theorem cycle_edges_of_walk {a : V} (P : G.Walk a a) (hP : P.IsCycle) :
    (P.support.dropLast.zip (P.support.dropLast.rotate 1)).map (fun p => s(p.1, p.2)) = P.edges := by
  rw [cycle_zip_of_walk P hP, List.map_zip_eq_zipWith, Walk.edges_eq_zipWith_support]
  rfl

private theorem drawing_compactification (d : PlaneEmbedding G univ)
    (D : SurfaceGraphDrawing (OnePoint EuclideanPlane) G)
    (hpt : ∀ v, D.vertexPoint v = sph (d.pt v))
    (hline : ∀ u v (e : G.Adj u v),
      closure (D.edge (⟨s(u, v), e⟩ : G.edgeSet)).val = sph '' d.line u v) :
    D.drawing.U = sph '' d.U := by
  ext z
  rw [D.drawing.U_eq]
  constructor
  · rintro (hz | hz)
    · let v := D.vertex.symm ⟨z, hz⟩
      have hv : D.vertexPoint v = z := congrArg Subtype.val (D.vertex.apply_symm_apply ⟨z, hz⟩)
      exact ⟨d.pt v, d.pt_mem_U (mem_univ _), (hpt v).symm.trans hv⟩
    · obtain ⟨e, he, hE⟩ := mem_iUnion₂.1 hz
      let e' := D.edge.symm ⟨e, he⟩
      have hEE : (D.edge e').val = e := congrArg Subtype.val (D.edge.apply_symm_apply ⟨e, he⟩)
      have he' : ∃ u v, s(u, v) = e'.val := by
        induction e'.val using Sym2.inductionOn with
        | hf u v => exact ⟨u, v, rfl⟩
      obtain ⟨u, v, hsym⟩ := he'
      have ee : G.Adj u v := G.mem_edgeSet.1 (hsym.symm ▸ e'.2)
      have hsub : (⟨s(u, v), ee⟩ : G.edgeSet) = e' := Subtype.ext hsym
      rw [← hEE, ← hsub, hline] at hE
      exact image_mono (d.line_subset_U (mem_univ _) (mem_univ _) ee) hE
  · rintro ⟨z, (⟨u, _, rfl⟩ | hz), rfl⟩
    · exact Or.inl ((hpt u) ▸ (D.vertex u).2)
    · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 hz
      obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
      obtain ⟨e, he⟩ := mem_iUnion.1 hv
      exact Or.inr (mem_iUnion₂.2 ⟨_, (D.edge ⟨s(u, v), e⟩).2, (hline u v e).symm ▸ mem_image_of_mem _ he⟩)

/-- A spherical face system in the compactification of a plane drawing
gives the literal facial cycles of that drawing. -/
theorem plane_face_cycles_of_spherical_face_system (d : PlaneEmbedding G univ)
    (D : SurfaceGraphDrawing (OnePoint EuclideanPlane) G)
    (hpt : ∀ v, D.vertexPoint v = sph (d.pt v))
    (hline : ∀ u v (e : G.Adj u v), closure (D.edge ⟨s(u, v), e⟩).val = sph '' d.line u v)
    {cells : Set (Set (OnePoint EuclideanPlane))} (hcells : IsFaceSys D.drawing D.drawing cells) :
    ∃ (F : Finset (Set ℂ)), (F : Set (Set ℂ)) = d.faces ∧
      ∀ q ∈ F, ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧ frontier q = d.cycleImage C.support.dropLast := by
  classical
  have hlineD : ∀ u v (e : G.Adj u v), closure (D.edge ⟨s(u, v), e⟩).val = sph '' d.line u v := hline
  let S := OnePoint EuclideanPlane
  have hSphere : IsSphere S := ⟨Homeomorph.refl _⟩
  have hSurf : IsClosedSurface S := (GM11.IsSphere.isClosedSurface hSphere).1
  have hsph := isOpenEmbedding_sph
  have hU : D.drawing.U = sph '' d.U := drawing_compactification d D hpt hline
  have oneFace (q : Set ℂ) (hq : q ∈ d.faces) :
      ∃ Δ ∈ cells, q = sph ⁻¹' (discInt Δ) ∧
        ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧ frontier q = d.cycleImage C.support.dropLast := by
    obtain ⟨_, hqconn, hqU⟩ := d.isOpen_of_mem_faces hq
    obtain ⟨z, hz⟩ := hqconn.nonempty
    have hzU : sph z ∉ D.drawing.U := by
      rw [hU]
      rintro ⟨w, hw, he⟩
      exact hqU hz (hsph.injective he ▸ hw)
    have hzΔ : sph z ∈ ⋃₀ cells := hcells.cover.symm ▸ mem_univ _
    obtain ⟨Δ, hΔ, hzΔ⟩ := mem_sUnion.1 hzΔ
    obtain ⟨L, hL, hLD, hFr⟩ := hcells.circuit Δ hΔ
    obtain ⟨a, C, hC, hvC, heC⟩ := D.cycle_of_subdrawing hLD hL
    have hCList := cycle_list_of_walk C hC
    have hCtrace : L.U = sph '' d.cycleImage C.support.dropLast := by
      have hzip := cycle_edges_of_walk C hC
      have hVerts : walkVertices C ⊆ {v | v ∈ C.support.dropLast} := by
        intro v hv
        change v ∈ C.support at hv
        rw [← C.dropLast_support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hv
        · rw [← C.support_dropLast hC.not_nil]
          exact C.dropLast.start_mem_support
      rw [L.U_eq, hvC, heC]
      ext w
      constructor
      · rintro (⟨v, hv, rfl⟩ | hw)
        · exact ⟨d.pt v, d.pt_mem_cycleImage hCList (fun _ _ => mem_univ _) (hVerts hv), (hpt v).symm⟩
        · obtain ⟨e, ⟨e', he, rfl⟩, hz⟩ := mem_iUnion₂.1 hw
          change e' ∈ C.edges at he
          rw [← hzip] at he
          obtain ⟨⟨u, v⟩, hp, rfl⟩ := List.mem_map.1 he
          have hAdj := hCList.2.2 (u, v) hp
          rw [SurfaceGraphDrawing.edgePoint, dite_eq_left (G.mem_edgeSet.2 hAdj), hlineD u v hAdj] at hz
          obtain ⟨x, hx, rfl⟩ := hz
          exact ⟨x, mem_iUnion₂.2 ⟨(u, v), hp, hx⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨⟨u, v⟩, hp, he⟩ := mem_iUnion₂.1 hx
        have hAdj := hCList.2.2 (u, v) hp
        refine Or.inr (mem_iUnion₂.2 ⟨D.edgePoint s(u, v), ⟨s(u, v), ?_, rfl⟩, ?_⟩)
        · rw [← hzip]
          exact List.mem_map.2 ⟨(u, v), hp, rfl⟩
        · rw [SurfaceGraphDrawing.edgePoint, dite_eq_left (G.mem_edgeSet.2 hAdj), hlineD u v hAdj]
          exact ⟨x, he, rfl⟩
    let R := sph ⁻¹' discInt Δ
    let J := isJordanParts (d.isOArc_cycleImage hCList (fun _ _ => mem_univ _)).some
    have hΔdisc := hcells.disc Δ hΔ
    have ho := hΔdisc.isOpen_discInt (fun x : S => (hSurf.2.2 x).isManifoldPoint)
    have hFrInt : frontier (discInt Δ) = discBd Δ := by
      have hcl := (closure_minimal (show discInt Δ ⊆ Δ from sdiff_subset) hΔdisc.isClosed).antisymm
        hΔdisc.subset_closure_discInt
      rw [frontier, ho.interior_eq, hcl]
      ext x
      exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1, hn⟩,
        fun h => ⟨Surface.discBd_subset _ h, fun e => e.2 h⟩⟩
    have hzR : z ∈ R := by
      refine ⟨hzΔ, fun h => hzU (hLD.U_subset (hFr.symm ▸ h))⟩
    have hRo : IsOpen R := ho.preimage hsph.continuous
    have hRu : R ⊆ d.Uᶜ := by
      intro v hv hvU
      exact Set.disjoint_left.1 (hcells.free Δ hΔ) hv (hU ▸ mem_image_of_mem _ hvU)
    have hRf : frontier R = d.cycleImage C.support.dropLast := by
      rw [← hsph.isOpenMap.preimage_frontier_eq_frontier_preimage hsph.continuous, hFrInt, ← hFr, hCtrace,
        preimage_image_eq _ hsph.injective]
    have hcurve := d.cycleImage_subset_U hCList (fun _ _ => mem_univ _)
    have qCover : q ⊆ Surface.inner (d.cycleImage C.support.dropLast) ∪ Surface.outer (d.cycleImage C.support.dropLast) := by
      rw [J.union_eq]
      exact fun _ h h' => hqU h (hcurve h')
    have sideSubset (A : Set ℂ) (hA : IsConnected A)
        (hcomp : A ⊆ (d.cycleImage C.support.dropLast)ᶜ) (hzA : z ∈ A) :
        A ⊆ q := by
      have hAR := hA.isPreconnected.subset_of_closure_inter_subset hRo
        ⟨z, hzA, hzR⟩ (fun w hw => by
          have hwc := hw.1
          rw [closure_eq_self_union_frontier, hRf] at hwc
          exact hwc.resolve_right (hcomp hw.2))
      exact d.subset_face hq hA.isPreconnected (hAR.trans hRu) hzA hz
    have eqSide : q = Surface.inner (d.cycleImage C.support.dropLast) ∨
        q = Surface.outer (d.cycleImage C.support.dropLast) := by
      rcases IsPreconnected.subset_or_subset J.isOpen_inner J.isOpen_outer J.disjoint qCover
        hqconn.isPreconnected with hi | ho
      · exact Or.inl (hi.antisymm (sideSubset _ J.isConnected_inner J.inner_subset_compl (hi hz)))
      · exact Or.inr (ho.antisymm (sideSubset _ J.isConnected_outer J.outer_subset_compl (ho hz)))
    have hqF : frontier q = d.cycleImage C.support.dropLast := eqSide.elim
      (fun he => he.symm ▸ J.frontier_inner) (fun he => he.symm ▸ J.frontier_outer)
    refine ⟨Δ, hΔ, ?_, a, C, hC, hqF⟩
    have hqr : q ⊆ R := hqconn.isPreconnected.subset_of_closure_inter_subset hRo ⟨z, hz, hzR⟩
      (fun w hw => by
        have hw' := hw.1
        rw [closure_eq_self_union_frontier, hRf] at hw'
        exact hw'.resolve_right (fun h => hqU hw.2 (hcurve h)))
    let inside := sph '' Surface.inner (d.cycleImage C.support.dropLast)
    have hinsideOpen : IsOpen inside := hsph.isOpenMap _ J.isOpen_inner
    have hinsideClosure : closure inside =
        sph '' (Surface.inner (d.cycleImage C.support.dropLast) ∪ d.cycleImage C.support.dropLast) := by
      refine (closure_minimal (image_mono subset_union_left)
        (J.isCompact_closure_inner.image hsph.continuous).isClosed).antisymm ?_
      rw [← J.closure_inner]
      exact image_closure_subset_closure_image hsph.continuous
    have hinsideFr : frontier inside = sph '' d.cycleImage C.support.dropLast := by
      rw [frontier, hinsideOpen.interior_eq, hinsideClosure]
      change sph '' (Surface.inner (d.cycleImage C.support.dropLast) ∪ d.cycleImage C.support.dropLast) \
        sph '' Surface.inner (d.cycleImage C.support.dropLast) = _
      rw [← image_sdiff hsph.injective]
      congr 1
      ext w
      constructor
      · rintro ⟨hw, hwi⟩
        exact hw.resolve_left hwi
      · intro h
        exact ⟨Or.inr h, fun hi => J.inner_subset_compl hi h⟩
    have stayInside (meet : (discInt Δ ∩ inside).Nonempty) : discInt Δ ⊆ inside := by
      apply hΔdisc.isPreconnected_discInt.subset_of_closure_inter_subset hinsideOpen meet
      rintro x ⟨hx, hxΔ⟩
      rw [closure_eq_self_union_frontier, hinsideFr, ← hCtrace, hFr] at hx
      exact hx.resolve_right (fun h => hxΔ.2 h)
    have hrq : R ⊆ q := by
      rcases eqSide with hi | ho'
      · have hzI : sph z ∈ inside := ⟨z, hi ▸ hz, rfl⟩
        have hR := stayInside ⟨sph z, hzR, hzI⟩
        intro v hv
        obtain ⟨w, hw, he⟩ := hR hv
        exact hi.symm ▸ (hsph.injective he ▸ hw)
      · intro v hv
        have hvo : v ∈ (d.cycleImage C.support.dropLast)ᶜ := fun h => hRu hv (hcurve h)
        rw [← J.union_eq] at hvo
        refine ho'.symm ▸ hvo.resolve_left ?_
        intro hvi
        have hzI := stayInside ⟨sph v, hv, v, hvi, rfl⟩ hzR
        obtain ⟨w, hw, he⟩ := hzI
        exact Set.disjoint_left.1 J.disjoint (hsph.injective he ▸ hw) (ho' ▸ hz)
    exact hqr.antisymm hrq
  have hfinite : d.faces.Finite := (hcells.finite.image (fun Δ => sph ⁻¹' discInt Δ)).subset
    (fun q hq => by obtain ⟨Δ, hΔ, he, _⟩ := oneFace q hq; exact ⟨Δ, hΔ, he.symm⟩)
  refine ⟨hfinite.toFinset, hfinite.coe_toFinset, ?_⟩
  intro q hq
  obtain ⟨_, _, _, h⟩ := oneFace q (hfinite.mem_toFinset.1 hq)
  exact h

/-- Every face of the fixed plane drawing has a literal facial cycle. -/
theorem plane_face_cycles_of_three_connected [Finite V] (d : PlaneEmbedding G univ)
    (hc : IsKConnected 3 G) :
    ∃ (F : Finset (Set ℂ)), (F : Set (Set ℂ)) = d.faces ∧
      ∀ q ∈ F, ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧ frontier q = d.cycleImage C.support.dropLast := by
  obtain ⟨Γ, hpt, hline, _, hcells⟩ := spherical_face_system_of_plane_embedding d hc
  exact plane_face_cycles_of_spherical_face_system d (SurfaceGraphDrawing.ofGraphDrawing Γ) hpt hline hcells

end Paper2.HighTangle
