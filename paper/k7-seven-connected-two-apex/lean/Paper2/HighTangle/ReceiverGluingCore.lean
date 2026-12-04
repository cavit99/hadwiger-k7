module

public import Paper2.HighTangle.Society
public import GraphMinor.GM09.RuralClean
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM12.Section3DiscBoundaryExtension

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.Surface GraphMinor.GM09 Set Function Graph

variable {V E S : Type} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
private theorem receiver_trace_eq_of_arc_eq {G₁ G₂ R : Graph V E}
    (Γ₁ : GraphDrawing G₁ S) (Γ₂ : GraphDrawing G₂ S) (h₁ : R ≤ G₁) (h₂ : R ≤ G₂)
    (vertices : ∀ v : R.vertexSet,
      (Γ₁.iso.vertexEquiv ⟨v.val, h₁.vertexSet_mono v.2⟩).val =
      (Γ₂.iso.vertexEquiv ⟨v.val, h₂.vertexSet_mono v.2⟩).val)
    (edges : ∀ e ∈ R.edgeSet, graphDrawingEdgeSet Γ₁ e = graphDrawingEdgeSet Γ₂ e) :
    graphDrawingSubgraphU Γ₁ R = graphDrawingSubgraphU Γ₂ R := by
  have vertex (v : V) (hv : v ∈ R.vertexSet) :
      graphDrawingVertexSet Γ₁ v = graphDrawingVertexSet Γ₂ v := by
    ext x
    constructor
    · rintro ⟨_, hx⟩
      exact ⟨h₂.vertexSet_mono hv, (vertices ⟨v, hv⟩).symm.trans hx⟩
    · rintro ⟨_, hx⟩
      exact ⟨h₁.vertexSet_mono hv, (vertices ⟨v, hv⟩).trans hx⟩
  exact congrArg₂ (· ∪ ·) (iUnion_congr fun v => iUnion_congr (vertex v))
    (iUnion_congr fun e => iUnion_congr fun he => congrArg closure (edges e he))

/-- Glue a clean rural presentation to the receiver interior along its
registered rim, keeping the map of the entire rural disc and the
labelled traces of both subdrawings. -/
theorem receiver_glue_registered_presentation_with_traces {K J : Graph V E} {N : Neighborhood V E}
    [Nonempty S] (inside : GraphDrawing K S) (P : Presentation N)
    (clean : P.Γ.drawing.U ∩ subBd P.Δ = ⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P.Γ v)
    (hK : K ≤ J) (hN : N.G ≤ J) (hv : V(K) ∪ V(N.G) = V(J))
    (he : E(K) ∪ E(N.G) = E(J)) (hd : Disjoint E(K) E(N.G))
    (hshared : V(K) ∩ V(N.G) = N.Ω.bar)
    (A : Set S) {B : Set S} (hB : IsClosedDisc B)
    (hin : inside.drawing.U ⊆ A) (hab : A ∩ B ⊆ discBd B)
    {ν : V → S} (e : discBd P.Δ ≃ₜ discBd B)
    (hregister : ∀ v : V(K), (inside.iso.vertexEquiv v).val = ν v.val)
    (align : ∀ v ∈ N.Ω.bar, ∀ z : discBd P.Δ, z.val = vertexPt P.Γ v → (e z).val = ν v) :
    ∃ (outside : GraphDrawing N.G S) (joint : GraphDrawing J S) (f : EuclideanPlane → S),
      outside.drawing.U ⊆ B ∧ joint.drawing.U = inside.drawing.U ∪ outside.drawing.U ∧
      (∀ v : V(K), (joint.iso.vertexEquiv ⟨v.val, hK.vertexSet_mono v.2⟩).val =
        (inside.iso.vertexEquiv v).val) ∧
      ContinuousOn f P.Δ ∧ InjOn f P.Δ ∧ MapsTo f P.Δ B ∧ outside.drawing.U = f '' P.Γ.drawing.U ∧
      (∀ v : V(N.G), (joint.iso.vertexEquiv ⟨v.val, hN.vertexSet_mono v.2⟩).val =
        f (vertexPt P.Γ v.val)) ∧
      (∀ R ≤ K, graphDrawingSubgraphU joint R = graphDrawingSubgraphU inside R) ∧
      (∀ R ≤ N.G, graphDrawingSubgraphU joint R = f '' graphDrawingSubgraphU P.Γ R) ∧
      (∀ z ∈ graphDrawingSubgraphU joint N.G ∩ discBd B,
        ∃ v ∈ N.Ω.bar, z ∈ graphDrawingVertexSet joint v) ∧
      ∃ g : S → EuclideanPlane, ContinuousOn g B ∧ LeftInvOn g f P.Δ := by
  classical
  have νinj : InjOn ν V(K) := by
    intro x hx y hy eq
    exact congrArg Subtype.val (inside.iso.vertexEquiv.injective
      (Subtype.ext ((hregister ⟨x, hx⟩).trans (eq.trans (hregister ⟨y, hy⟩).symm))))
  have bar_K : N.Ω.bar ⊆ V(K) := hshared ▸ inter_subset_left
  let η := vertexPt P.Γ
  have hbP : subBd P.Δ = discBd P.Δ := subBd_eq_discBd_plane P.isClosedDisc_Δ
  obtain ⟨F, hF⟩ := GM12.exists_disc_homeomorph_extending_boundary P.isClosedDisc_Δ hB e
  let f (x : EuclideanPlane) : S :=
    if hx : x ∈ P.Δ then (F ⟨x, hx⟩).val else Classical.choice (inferInstance : Nonempty S)
  have hfval (x : P.Δ) : f x.val = (F x).val := dite_eq_left x.2
  have hf : MapsTo f P.Δ B := fun x hx => (hfval ⟨x, hx⟩).symm ▸ (F ⟨x, hx⟩).2
  have hc : ContinuousOn f P.Δ := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show P.Δ.domRestrict f = (fun x : P.Δ => (F x).val) from funext hfval]
    exact continuous_subtype_val.comp F.continuous
  have f_inj : InjOn f P.Δ := by
    intro x hx y hy eq
    exact congrArg Subtype.val (F.injective
      (Subtype.ext ((hfval ⟨x, hx⟩).symm.trans (eq.trans (hfval ⟨y, hy⟩)))))
  have hfb (z : discBd P.Δ) : f z.val = (e z).val :=
    (hfval ⟨z.val, Surface.discBd_subset _ z.2⟩).trans (hF z)
  have hη (v : V) (hv : v ∈ N.Ω.bar) : f (η v) = ν v := by
    have h := (P.mem_bd_Δ_iff v (N.bar_subset hv)).2 hv
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hv)] at h
    have hx : η v ∈ discBd P.Δ := hbP ▸ h (mem_singleton _)
    exact (hfb ⟨η v, hx⟩).trans (align v hv ⟨η v, hx⟩ rfl)
  have bd_pre {x : EuclideanPlane} (hx : x ∈ P.Δ) (hfx : f x ∈ discBd B) : x ∈ subBd P.Δ := by
    let b : discBd P.Δ := e.symm ⟨f x, hfx⟩
    have eq : f b.val = f x := (hfb b).trans (congrArg Subtype.val (e.apply_symm_apply _))
    exact hbP.symm ▸ (f_inj (Surface.discBd_subset _ b.2) hx eq ▸ b.2)
  have vin {x : V} (hx : x ∈ V(N.G)) : η x ∈ P.Γ.drawing.U := vertexPt_mem_U P.Γ hx
  have inΔ : P.Γ.drawing.U ⊆ P.Δ := P.U_subset.trans sdiff_subset
  have hcompact := P.isClosedDisc_Δ.isCompact.of_isClosed_subset P.Γ.drawing.isClosed_U inΔ
  obtain ⟨outside, hout, _, hout_v, _, _, hout_trace⟩ :=
    GM09.GraphDrawing.transportOn P.Γ hcompact (hc.mono inΔ) (f_inj.mono inΔ)
  have hout_B : outside.drawing.U ⊆ B := hout.subset.trans (image_subset_iff.2 (hf.mono_left inΔ))
  have hout_bd {p : S} (hp : p ∈ outside.drawing.U) (hpb : p ∈ discBd B) :
      ∃ x ∈ N.Ω.bar, ν x = p := by
    obtain ⟨z, hz, rfl⟩ := hout.subset hp
    have hz_clean : z ∈ P.Γ.drawing.U ∩ subBd P.Δ := ⟨hz, bd_pre (inΔ hz) hpb⟩
    rw [clean] at hz_clean
    obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.1 hz_clean
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hx), mem_singleton_iff] at hz'
    exact ⟨x, hx, (hη x hx).symm.trans (congrArg f hz'.symm)⟩
  let τ : V → S := fun v => if v ∈ V(K) then ν v else f (η v)
  have τK (v : V) (hv : v ∈ V(K)) : τ v = ν v := ite_eq_left hv
  have τN (v : V) (hv : v ∈ V(N.G)) : τ v = f (η v) := by
    by_cases hk : v ∈ V(K)
    · exact (τK v hk).trans (hη v (hshared ▸ ⟨hk, hv⟩)).symm
    · exact ite_eq_right hk
  have outτ (v : V(N.G)) : (outside.iso.vertexEquiv v).val = τ v.val :=
    (hout_v v).trans ((congrArg f (vertexEquiv_eq_vertexPt P.Γ v)).trans (τN v.val v.2).symm)
  have inτ (v : V(K)) : (inside.iso.vertexEquiv v).val = τ v.val :=
    (hregister v).trans (τK v.val v.2).symm
  have τinj : InjOn τ V(J) := by
    have mixed {x y : V} (hx : x ∈ V(K)) (hy : y ∈ V(N.G)) (eq : τ x = τ y) : x = y := by
      have px : τ x ∈ inside.drawing.U := inτ ⟨x, hx⟩ ▸
        inside.drawing.V_subset_U (inside.iso.vertexEquiv ⟨x, hx⟩).2
      have py : τ y ∈ outside.drawing.U := outτ ⟨y, hy⟩ ▸
        outside.drawing.V_subset_U (outside.iso.vertexEquiv ⟨y, hy⟩).2
      obtain ⟨u, hu, hu_eq⟩ := hout_bd py (hab ⟨hin (eq ▸ px), hout_B py⟩)
      have hux : u = x := νinj (bar_K hu) hx (hu_eq.trans (eq.symm.trans (τK x hx)))
      have hui : f (η u) = f (η y) := (hη u hu).trans (hu_eq.trans (τN y hy))
      exact hux.symm.trans ((vertexPt_injOn P.Γ) (N.bar_subset hu) hy
        (f_inj (inΔ (vin (N.bar_subset hu))) (inΔ (vin hy)) hui))
    intro x hx y hy eq
    rcases (hv.symm ▸ hx : x ∈ V(K) ∪ V(N.G)) with hx | hx <;>
      rcases (hv.symm ▸ hy : y ∈ V(K) ∪ V(N.G)) with hy | hy
    · exact νinj hx hy ((τK x hx).symm.trans (eq.trans (τK y hy)))
    · exact mixed hx hy eq
    · exact (mixed hy hx eq.symm).symm
    · exact (vertexPt_injOn P.Γ) hx hy (f_inj (inΔ (vin hx)) (inΔ (vin hy))
        ((τN x hx).symm.trans (eq.trans (τN y hy))))
  have meet : inside.drawing.U ∩ outside.drawing.U ⊆ τ '' (V(K) ∩ V(N.G)) := by
    rintro p ⟨hp, hp'⟩
    obtain ⟨u, hu, eq⟩ := hout_bd hp' (hab ⟨hin hp, hout_B hp'⟩)
    exact ⟨u, hshared.symm ▸ hu, (τK u (bar_K hu)).trans eq⟩
  obtain ⟨joint, hj, hjregister, hjedges⟩ :=
    GM09.GraphDrawing.glue_edges hK hN hv he hd τinj inside outside inτ outτ meet
  have inPos (v : K.vertexSet) :
      (joint.iso.vertexEquiv ⟨v.val, hK.vertexSet_mono v.2⟩).val =
        (inside.iso.vertexEquiv v).val :=
    (hjregister ⟨v.val, hK.vertexSet_mono v.2⟩).trans (inτ v).symm
  have outPos (v : N.G.vertexSet) :
      (joint.iso.vertexEquiv ⟨v.val, hN.vertexSet_mono v.2⟩).val =
        (outside.iso.vertexEquiv v).val :=
    (hjregister ⟨v.val, hN.vertexSet_mono v.2⟩).trans (outτ v).symm
  have noArc {G : Graph V E} (Γ : GraphDrawing G S) {e : E} (h : e ∉ E(G)) :
      graphDrawingEdgeSet Γ e = ∅ := by
    simp [graphDrawingEdgeSet, h]
  have traceN (R : Graph V E) (hR : R ≤ N.G) :
      graphDrawingSubgraphU joint R = f '' graphDrawingSubgraphU P.Γ R := by
    rw [← hout_trace R]
    apply receiver_trace_eq_of_arc_eq joint outside (hR.trans hN) hR
      (fun v => outPos ⟨v.val, hR.vertexSet_mono v.2⟩)
    intro e heR
    rw [hjedges e, noArc inside (disjoint_right.1 hd (hR.edgeSet_mono heR)), empty_union]
  refine ⟨outside, joint, f, hout_B, hj, inPos, hc, f_inj, hf, hout,
    fun v => (hjregister ⟨v.val, hN.vertexSet_mono v.2⟩).trans (τN v.val v.2), ?_, traceN, ?_, ?_⟩
  · intro R hR
    apply receiver_trace_eq_of_arc_eq joint inside (hR.trans hK) hR
      (fun v => inPos ⟨v.val, hR.vertexSet_mono v.2⟩)
    intro e heR
    rw [hjedges e, noArc outside (disjoint_left.1 hd (hR.edgeSet_mono heR)), union_empty]
  · rintro z ⟨hz, hb⟩
    have hz' : z ∈ outside.drawing.U := hout.symm ▸ image_mono
      (graphDrawingSubgraphU_subset_drawing_U P.Γ N.G) (traceN N.G le_rfl ▸ hz)
    obtain ⟨v, hv, eq⟩ := hout_bd hz' hb
    let hvJ := hK.vertexSet_mono (bar_K hv)
    refine ⟨v, hv, ?_⟩
    rw [graphDrawingVertexSet_eq_singleton joint hvJ, mem_singleton_iff]
    exact eq.symm.trans (((inPos ⟨v, bar_K hv⟩).trans (hregister ⟨v, bar_K hv⟩)).symm)
  · let g (x : S) : EuclideanPlane := if hx : x ∈ B then (F.symm ⟨x, hx⟩).val else 0
    have gval (x : B) : g x.val = (F.symm x).val := dite_eq_left x.2
    refine ⟨g, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      rw [show B.domRestrict g = (fun x : B => (F.symm x).val) from funext gval]
      exact continuous_subtype_val.comp F.symm.continuous
    · intro x hx
      have h : (⟨f x, hf hx⟩ : B) = F ⟨x, hx⟩ := Subtype.ext (hfval ⟨x, hx⟩)
      rw [gval ⟨f x, hf hx⟩, h, F.symm_apply_apply]

/-- Glue a clean rural presentation to the receiver interior along its
registered rim, keeping the map of the entire rural disc. -/
theorem receiver_glue_registered_presentation_with_image {K J : Graph V E} {N : Neighborhood V E}
    [Nonempty S] (inside : GraphDrawing K S) (P : Presentation N)
    (clean : P.Γ.drawing.U ∩ subBd P.Δ = ⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P.Γ v)
    (hK : K ≤ J) (hN : N.G ≤ J) (hv : V(K) ∪ V(N.G) = V(J))
    (he : E(K) ∪ E(N.G) = E(J)) (hd : Disjoint E(K) E(N.G))
    (hshared : V(K) ∩ V(N.G) = N.Ω.bar)
    (A : Set S) {B : Set S} (hB : IsClosedDisc B)
    (hin : inside.drawing.U ⊆ A) (hab : A ∩ B ⊆ discBd B)
    {ν : V → S} (e : discBd P.Δ ≃ₜ discBd B)
    (hregister : ∀ v : V(K), (inside.iso.vertexEquiv v).val = ν v.val)
    (align : ∀ v ∈ N.Ω.bar, ∀ z : discBd P.Δ, z.val = vertexPt P.Γ v → (e z).val = ν v) :
    ∃ (outside : GraphDrawing N.G S) (joint : GraphDrawing J S) (f : EuclideanPlane → S),
      outside.drawing.U ⊆ B ∧ joint.drawing.U = inside.drawing.U ∪ outside.drawing.U ∧
      (∀ v : V(K), (joint.iso.vertexEquiv ⟨v.val, hK.vertexSet_mono v.2⟩).val =
        (inside.iso.vertexEquiv v).val) ∧
      ContinuousOn f P.Δ ∧ InjOn f P.Δ ∧ MapsTo f P.Δ B ∧ outside.drawing.U = f '' P.Γ.drawing.U ∧
      ∀ v : V(N.G), (joint.iso.vertexEquiv ⟨v.val, hN.vertexSet_mono v.2⟩).val =
        f (vertexPt P.Γ v.val) := by
  obtain ⟨outside, joint, f, out, glued, inPos, fc, fi, fr, trace, outPos, _, _, _⟩ :=
    receiver_glue_registered_presentation_with_traces inside P clean hK hN hv he hd hshared
      A hB hin hab e hregister align
  exact ⟨outside, joint, f, out, glued, inPos, fc, fi, fr, trace, outPos⟩

/-- Glue a clean rural presentation to the receiver interior along its registered rim. -/
theorem receiver_glue_registered_presentation {K J : Graph V E} {N : Neighborhood V E}
    [Nonempty S] (inside : GraphDrawing K S) (P : Presentation N)
    (clean : P.Γ.drawing.U ∩ subBd P.Δ = ⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P.Γ v)
    (hK : K ≤ J) (hN : N.G ≤ J) (hv : V(K) ∪ V(N.G) = V(J))
    (he : E(K) ∪ E(N.G) = E(J)) (hd : Disjoint E(K) E(N.G))
    (hshared : V(K) ∩ V(N.G) = N.Ω.bar)
    (A : Set S) {B : Set S} (hB : IsClosedDisc B)
    (hin : inside.drawing.U ⊆ A) (hab : A ∩ B ⊆ discBd B)
    {ν : V → S} (e : discBd P.Δ ≃ₜ discBd B)
    (hregister : ∀ v : V(K), (inside.iso.vertexEquiv v).val = ν v.val)
    (align : ∀ v ∈ N.Ω.bar, ∀ z : discBd P.Δ, z.val = vertexPt P.Γ v → (e z).val = ν v) :
    ∃ (outside : GraphDrawing N.G S) (joint : GraphDrawing J S),
      outside.drawing.U ⊆ B ∧ joint.drawing.U = inside.drawing.U ∪ outside.drawing.U ∧
      ∀ v : V(K), (joint.iso.vertexEquiv ⟨v.val, hK.vertexSet_mono v.2⟩).val =
        (inside.iso.vertexEquiv v).val := by
  obtain ⟨outside, joint, _, hOut, hJoint, hInside, _⟩ :=
    receiver_glue_registered_presentation_with_image inside P clean hK hN hv he hd hshared
      A hB hin hab e hregister align
  exact ⟨outside, joint, hOut, hJoint, hInside⟩

end Paper2.HighTangle
