module

public import Paper2.Surfaces.ArcDrawing
import GraphMinor.GM01.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The relation between spherical drawings, plane embeddings and the
minor models used by the Graph Minors library. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Topology

/-- Retain the same branch sets when passing to the Graph Minors library's
minor relation. -/
theorem MinorModel.isIsoMinor {U V : Type} [Finite U] [Finite V]
    {F : SimpleGraph U} {G : SimpleGraph V} (M : MinorModel F G) :
    IsIsoMinor (Graph.ofSimpleGraph F) (Graph.ofSimpleGraph G) := by
  let H := SimpleGraph.toSubgraph G le_top
  let B (u : U) := H.induce (M.bag u)
  rw [GM01.ofSimpleGraph_eq_toGraph G]
  refine GM01.isIsoMinor_ofSimpleGraph_of_connected_subgraphs F (Set.toFinite H.verts) B
    (fun _ => ⟨fun _ _ => trivial, fun _ _ h => h.2.2⟩) ?_ M.disjoint M.contact
  intro u
  let f : G.induce (M.bag u) →g (B u).coe :=
    ⟨id, fun {x y} h => ⟨x.property, y.property, h⟩⟩
  exact ⟨(M.connected u).map f Function.surjective_id⟩

private theorem no_circle_in_real (g : Circle → ℝ) (hc : Continuous g)
    (hi : Function.Injective g) : False := by
  let a (z : Circle) := g z - g (-z)
  have ha : Continuous a := hc.sub (hc.comp continuous_neg)
  have hs : (range a).OrdConnected := by
    rw [← image_univ]
    exact (isPreconnected_univ.image a ha.continuousOn).ordConnected
  have h₁ : a 1 ∈ range a := mem_range_self _
  have h₂ : -a 1 ∈ range a := ⟨-1, by simp [a, neg_sub]⟩
  have hz : (0 : ℝ) ∈ range a := by
    by_cases h : 0 ≤ a 1
    · exact hs.out h₂ h₁ ⟨by linarith, h⟩
    · exact hs.out h₁ h₂ ⟨le_of_not_ge h, by linarith⟩
  obtain ⟨z,hz⟩ := hz
  exact Circle.neg_ne_self z (hi (sub_eq_zero.mp hz).symm)

/-- A compact arc in a Hausdorff space cannot contain an injective
continuous image of the circle. -/
private theorem no_circle_in_arc {X : Type} [TopologicalSpace X] [T2Space X]
    (f : unitInterval → X) (hf : Continuous f) (hi : Function.Injective f)
    (g : Circle → X) (hg : Continuous g) (hj : Function.Injective g)
    (hsub : range g ⊆ range f) : False := by
  let e : unitInterval ≃ₜ range f :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hi) hf.rangeFactorization
  let r (z : Circle) : range f := ⟨g z, hsub (mem_range_self z)⟩
  have hr : Continuous r := hg.subtype_mk _
  exact no_circle_in_real (fun z => (e.symm (r z)).val)
    (continuous_subtype_val.comp (e.symm.continuous.comp hr))
    (Subtype.val_injective.comp (e.symm.injective.comp
      (fun _ _ h => hj (congrArg Subtype.val h))))

/-- Inside a plane chart, the inverse image of a compact arc has empty
interior. A ball there would contain a scaled copy of the circle. -/
private theorem arc_preimage_nowhereDense {X : Type} [TopologicalSpace X] [T2Space X]
    (p : ℂ → X) (hp : Continuous p) (hpi : Function.Injective p)
    (f : unitInterval → X) (hf : Continuous f) (hfi : Function.Injective f) :
    IsNowhereDense (p ⁻¹' range f) := by
  rw [((isCompact_range hf).isClosed.preimage hp).isNowhereDense_iff]
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  let c (z : Circle) : ℂ := w + ((r / 2 : ℝ) : ℂ) * (z : ℂ)
  have hc : Continuous c := by unfold c; fun_prop
  have hci : Function.Injective c := by
    intro z t h
    have hr' : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr).ne'
    exact Circle.coe_injective (mul_left_cancel₀ hr' (add_left_cancel h))
  apply no_circle_in_arc f hf hfi (p ∘ c) (hp.comp hc) (hpi.comp hci)
  rintro _ ⟨z,rfl⟩
  have hz : c z ∈ Metric.ball w r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), Circle.norm_coe, mul_one]
    linarith
  exact (show c z ∈ p ⁻¹' range f from interior_subset (hball hz))

private theorem point_preimage_nowhereDense {X : Type}
    (p : ℂ → X) (hpi : Function.Injective p) (x : X) :
    IsNowhereDense (p ⁻¹' {x}) := by
  by_cases h : (p ⁻¹' {x}).Nonempty
  · obtain ⟨w,hw⟩ := h
    have hw' : p w = x := hw
    have hset : p ⁻¹' {x} = {w} := by
      ext z
      change p z = x ↔ z = w
      rw [← hw']
      exact hpi.eq_iff
    rw [hset, IsNowhereDense, closure_singleton, interior_singleton]
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isNowhereDense_empty

namespace ArcLayout

variable {s : SurfaceKind} {V : Type} {G : SimpleGraph V}
  (A : ArcLayout s (fun (v : V) (e : G.edgeSet) => v ∈ e.val))

private theorem exists_off_support [Finite V] [T2Space s.Space]
    (p : ℂ → s.Space) (hp : Continuous p) (hi : Function.Injective p) :
    ∃ z, p z ∉ A.support := by
  have hV : IsNowhereDense (p ⁻¹' range A.point) := by
    rw [← iUnion_singleton_eq_range, preimage_iUnion]
    exact IsNowhereDense.iUnion fun v => point_preimage_nowhereDense p hi (A.point v)
  have hE : IsNowhereDense (p ⁻¹' (⋃ e, range (A.arc e))) := by
    rw [preimage_iUnion]
    exact IsNowhereDense.iUnion fun e =>
      arc_preimage_nowhereDense p hp hi (A.arc e) (A.continuous e) (A.injective e)
  have hn : IsNowhereDense (p ⁻¹' A.support) := hV.union hE
  by_contra! he
  have hAll : p ⁻¹' A.support = univ := eq_univ_of_forall he
  rw [hAll] at hn
  simp [IsNowhereDense] at hn

/-- A continuous injection of the support of a simple arc drawing into the
complex plane yields a plane embedding with the original labels. -/
noncomputable def toPlaneEmbedding [Finite V] (f : s.Space → ℂ)
    (hc : ContinuousOn f A.support) (hi : InjOn f A.support) :
    HP25.PlaneEmbedding G univ := by
  classical
  let trace (q : Sym2 V) : Set ℂ :=
    if he : q ∈ G.edgeSet then range (f ∘ A.arc ⟨q,he⟩) else ∅
  have htrace {u v : V} (h : G.Adj u v) :
      trace s(u,v) = range (f ∘ A.arc ⟨s(u,v),h⟩) := by simp [trace,h]
  have hvertex (u : V) : A.point u ∈ A.support := Or.inl (mem_range_self u)
  have harc (e : G.edgeSet) (t : unitInterval) : A.arc e t ∈ A.support :=
    Or.inr (mem_iUnion_of_mem e (mem_range_self t))
  have ends {u v : V} (h : G.Adj u v) :
      let e : G.edgeSet := ⟨s(u,v),h⟩
      (u = A.first e ∧ v = A.last e) ∨ (v = A.first e ∧ u = A.last e) := by
    let e : G.edgeSet := ⟨s(u,v),h⟩
    rcases (A.incident u e).mp (Sym2.mem_mk_left ..) with hu | hu <;>
      rcases (A.incident v e).mp (Sym2.mem_mk_right ..) with hv | hv
    · exact (h.ne (hu.trans hv.symm)).elim
    · exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨hv,hu⟩
    · exact (h.ne (hu.trans hv.symm)).elim
  have point_on_edge (e : G.edgeSet) {t : unitInterval} {v : V} (hm : A.arc e t = A.point v) :
      v ∈ e.val := by
    apply (A.incident v e).mpr
    rcases ArcLayout.endpoint_or_interior t with rfl | rfl | ht
    · exact Or.inl (A.point.injective (hm.symm.trans (A.at_first e)))
    · exact Or.inr (A.point.injective (hm.symm.trans (A.at_last e)))
    · exact (Set.disjoint_left.mp (A.avoids_vertices e) ⟨t,ht,hm⟩ (mem_range_self v)).elim
  refine {
    pt := f ∘ A.point
    line := fun u v => trace s(u,v)
    finite := finite_univ
    injOn := fun u _ v _ h => A.point.injective (hi (hvertex u) (hvertex v) h)
    line_comm := fun u v => congrArg trace (Sym2.eq_swap ..)
    isLine := ?_
    inter := ?_
    avoid := ?_ }
  · intro u _ v _ h
    let e : G.edgeSet := ⟨s(u,v),h⟩
    rw [htrace h]
    have hcont : Continuous (f ∘ A.arc e) := hc.comp_continuous (A.continuous e) (harc e)
    have hinj : Function.Injective (f ∘ A.arc e) :=
      fun _ _ ht => A.injective e (hi (harc e _) (harc e _) ht)
    let H : unitInterval ≃ₜ range (f ∘ A.arc e) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective _ hinj) hcont.rangeFactorization
    have h0 : (H 0).val = f (A.point (A.first e)) := congrArg f (A.at_first e)
    have h1 : (H 1).val = f (A.point (A.last e)) := congrArg f (A.at_last e)
    rcases ends h with ⟨hu,hv⟩ | ⟨hv,hu⟩
    · exact ⟨H, h0.trans (congrArg (f ∘ A.point) hu.symm),
        h1.trans (congrArg (f ∘ A.point) hv.symm)⟩
    · exact ⟨unitInterval.symmHomeomorph.trans H, by
        simpa using h1.trans (congrArg (f ∘ A.point) hu.symm), by
        simpa using h0.trans (congrArg (f ∘ A.point) hv.symm)⟩
  · intro u _ v _ u' _ v' _ h h' hn
    rw [htrace h,htrace h']
    let e : G.edgeSet := ⟨s(u,v),h⟩
    let g : G.edgeSet := ⟨s(u',v'),h'⟩
    rintro z ⟨⟨t,ht⟩,⟨r,hr⟩⟩
    have heq : A.arc e t = A.arc g r := hi (harc e _) (harc g _) (ht.trans hr.symm)
    have hcommon : ∃ w, A.arc e t = A.point w := by
      rcases ArcLayout.endpoint_or_interior t with rfl | rfl | ht'
      · exact ⟨_, A.at_first e⟩
      · exact ⟨_, A.at_last e⟩
      · rcases ArcLayout.endpoint_or_interior r with rfl | rfl | hr'
        · exact ⟨_, heq.trans (A.at_first g)⟩
        · exact ⟨_, heq.trans (A.at_last g)⟩
        · exact (Set.disjoint_left.mp (A.disjoint (fun he => hn (congrArg Subtype.val he)))
            ⟨t,ht',heq⟩ ⟨r,hr',rfl⟩).elim
    obtain ⟨w,hw⟩ := hcommon
    exact ⟨w, ⟨Sym2.mem_iff.mp (point_on_edge e hw),
      Sym2.mem_iff.mp (point_on_edge g (heq.symm.trans hw))⟩, (congrArg f hw.symm).trans ht⟩
  · intro u _ v _ h w _
    rw [htrace h]
    let e : G.edgeSet := ⟨s(u,v),h⟩
    rintro ⟨t,ht⟩
    exact Sym2.mem_iff.mp (point_on_edge e (hi (harc e _) (hvertex w) ht))

end ArcLayout

private theorem exists_simple_arcLayout {s : SurfaceKind} [T2Space s.Space] {V : Type}
    {G : SimpleGraph V} (D : SimpleDrawing s G) :
    ∃ A : ArcLayout s (fun (v : V) (e : G.edgeSet) => v ∈ e.val), A.support ⊆ D.drawing.U := by
  obtain ⟨A,hpoint,hedge⟩ := D.exists_arcLayout fun e => by
    obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
    change s(u,v) = e.val at he
    have h := e.property
    rw [← he] at h
    exact ⟨u,v,h.ne,he ▸ Sym2.mem_mk_left ..,he ▸ Sym2.mem_mk_right ..⟩
  refine ⟨A,?_⟩
  rintro x (⟨v,rfl⟩ | hx)
  · exact D.drawing.V_subset_U ((hpoint v).symm ▸ (D.vertex v).property)
  · obtain ⟨e,he⟩ := mem_iUnion.mp hx
    have hcl : closure (A.openEdge e) = range (A.arc e) :=
      closure_arcInterior_image (A.continuous e)
    rw [← hcl,hedge e] at he
    exact closure_minimal (fun _ h => ((D.edge e).property.2.1 h).1) D.drawing.isClosed_U he

/-- A chart containing the drawn graph gives a plane embedding even if the
rest of the surface cannot be embedded in the plane. -/
theorem SimpleDrawing.isPlanar_of_chart {s : SurfaceKind} [T2Space s.Space] {V : Type}
    {G : SimpleGraph V} (D : SimpleDrawing s G) (f : s.Space → ℂ)
    (hc : ContinuousOn f D.drawing.U) (hi : InjOn f D.drawing.U) : Paper2.IsPlanar G := by
  let : Finite D.drawing.V := D.drawing.finite_V.to_subtype
  let : Finite V := Finite.of_equiv _ D.vertex.symm
  obtain ⟨A,hA⟩ := exists_simple_arcLayout D
  exact ⟨A.toPlaneEmbedding f (hc.mono hA) (hi.mono hA)⟩

local instance : T2Space SurfaceKind.sphere.Space :=
  inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

private noncomputable def planeCoordinates : ℂ ≃ₜ EuclideanPlane :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph

/-- A homeomorphism to the sphere gives a plane chart on the finite drawing
by stereographic projection from a point off its support. -/
theorem SimpleDrawing.isPlanar_of_sphere_homeomorph {s : SurfaceKind} [T2Space s.Space]
    {V : Type} {G : SimpleGraph V} (D : SimpleDrawing s G)
    (e : s.Space ≃ₜ SurfaceKind.sphere.Space) : Paper2.IsPlanar G := by
  let : Finite D.drawing.V := D.drawing.finite_V.to_subtype
  let : Finite V := Finite.of_equiv _ D.vertex.symm
  obtain ⟨A,_⟩ := exists_simple_arcLayout D
  let pole : SurfaceKind.sphere.Space :=
    ⟨EuclideanSpace.single (0 : Fin 3) 1, by
      rw [mem_sphere_zero_iff_norm]
      simp [PiLp.norm_single]⟩
  let c₀ := stereographic' 2 pole
  have ht : c₀.target = univ := stereographic'_target pole
  have hp : Continuous c₀.symm := continuousOn_univ.mp (ht ▸ c₀.continuousOn_symm)
  have hi : Function.Injective c₀.symm := by
    intro u v he
    exact c₀.symm.injOn (by rw [c₀.symm_source,ht]; trivial)
      (by rw [c₀.symm_source,ht]; trivial) he
  obtain ⟨z,hz⟩ := A.exists_off_support (e.symm ∘ c₀.symm ∘ planeCoordinates)
    (e.symm.continuous.comp (hp.comp planeCoordinates.continuous))
    (e.symm.injective.comp (hi.comp planeCoordinates.injective))
  let q := c₀.symm (planeCoordinates z)
  let c := stereographic' 2 q
  have hs : MapsTo e A.support c.source := by
    unfold MapsTo
    rw [stereographic'_source]
    intro x hx he
    have h : x = e.symm q := e.injective
      ((mem_singleton_iff.mp he).trans (e.apply_symm_apply q).symm)
    exact hz (show e.symm q ∈ A.support from h ▸ hx)
  exact ⟨A.toPlaneEmbedding (planeCoordinates.symm ∘ c ∘ e)
    (planeCoordinates.symm.continuous.comp_continuousOn
      (c.continuousOn.comp e.continuous.continuousOn hs))
    (planeCoordinates.symm.injective.injOn.comp (c.injOn.comp e.injective.injOn hs)
      (mapsTo_univ _ _))⟩

/-- A spherical drawing gives a plane embedding. -/
theorem SimpleDrawing.isPlanar {V : Type} {G : SimpleGraph V}
    (D : SimpleDrawing .sphere G) : Paper2.IsPlanar G :=
  D.isPlanar_of_sphere_homeomorph (Homeomorph.refl _)

end Paper2.Surfaces
