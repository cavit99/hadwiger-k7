module

public import Paper2.Surfaces.KleinBridgeRealisation
import GraphMinor.HP25.Embedding
import GraphMinor.Surface.PlaneDisc
import GraphMinor.GM12.Section3DiscBoundaryExtension

/-! Match the boundary of a planar bridge patch to a prescribed facial disc. -/

public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set Topology GraphMinor Surface

private theorem exists_homeomorph_of_equal_fibres
    {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {f : X → Y} {g : X → Z} (hf : Continuous f) (hg : Continuous g)
    (same : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ h : range f ≃ₜ range g, ∀ x, (h ⟨f x, mem_range_self x⟩).val = g x := by
  classical
  let choose (y : range f) : X := Classical.choose y.property
  have hchoose (y : range f) : f (choose y) = y.val := Classical.choose_spec y.property
  let f' (x : X) : range f := ⟨f x, mem_range_self x⟩
  let h (y : range f) : range g := ⟨g (choose y), mem_range_self _⟩
  have hval (x : X) : h (f' x) = ⟨g x, mem_range_self x⟩ :=
    Subtype.ext ((same _ _).mp (hchoose (f' x)))
  have hf' : Continuous f' := hf.rangeFactorization
  have hsurj : Function.Surjective f' := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  have hcont : Continuous h :=
    (hf'.isClosedMap.isQuotientMap hf' hsurj).continuous_iff.mpr
      (hg.rangeFactorization.congr fun x => (hval x).symm)
  have hbij : Function.Bijective h := by
    constructor
    · intro x y he
      exact Subtype.ext ((hchoose x).symm.trans
        (((same _ _).mpr (congrArg Subtype.val he)).trans (hchoose y)))
    · rintro ⟨y,x,rfl⟩
      exact ⟨f' x,hval x⟩
  let : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hbij) hcont,
    fun x => congrArg Subtype.val (hval x)⟩

private theorem equal_arc_points_iff
    {X V E : Type} (point : V ↪ X) (first last : E → V)
    (arc : E → unitInterval → X)
    (hinj : ∀ e, Function.Injective (arc e))
    (hfirst : ∀ e, arc e 0 = point (first e)) (hlast : ∀ e, arc e 1 = point (last e))
    (havoid : ∀ e, Disjoint (arc e '' arcInterior) (range point))
    (hdisjoint : Pairwise fun e f => Disjoint (arc e '' arcInterior) (arc f '' arcInterior))
    {e f : E} {t u : unitInterval} :
    arc e t = arc f u ↔ (e = f ∧ t = u) ∨
      ∃ v, ((t = 0 ∧ first e = v) ∨ (t = 1 ∧ last e = v)) ∧
        ((u = 0 ∧ first f = v) ∨ (u = 1 ∧ last f = v)) := by
  have atVertex (i : E) (a : unitInterval) (v : V) :
      arc i a = point v ↔ (a = 0 ∧ first i = v) ∨ (a = 1 ∧ last i = v) := by
    constructor
    · intro he
      rcases ArcLayout.endpoint_or_interior a with rfl | rfl | ha
      · exact Or.inl ⟨rfl,point.injective ((hfirst i).symm.trans he)⟩
      · exact Or.inr ⟨rfl,point.injective ((hlast i).symm.trans he)⟩
      · exact (Set.disjoint_left.mp (havoid i) ⟨a,ha,he⟩ (mem_range_self v)).elim
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact hfirst i
      · exact hlast i
  constructor
  · intro he
    by_cases hef : e = f
    · subst f
      exact Or.inl ⟨rfl,hinj e he⟩
    rcases ArcLayout.endpoint_or_interior t with rfl | rfl | ht
    · exact Or.inr ⟨first e,Or.inl ⟨rfl,rfl⟩,(atVertex _ _ _).mp (he.symm.trans (hfirst e))⟩
    · exact Or.inr ⟨last e,Or.inr ⟨rfl,rfl⟩,(atVertex _ _ _).mp (he.symm.trans (hlast e))⟩
    rcases ArcLayout.endpoint_or_interior u with rfl | rfl | hu
    · exact Or.inr ⟨first f,(atVertex _ _ _).mp (he.trans (hfirst f)),Or.inl ⟨rfl,rfl⟩⟩
    · exact Or.inr ⟨last f,(atVertex _ _ _).mp (he.trans (hlast f)),Or.inr ⟨rfl,rfl⟩⟩
    · exact (Set.disjoint_left.mp (hdisjoint hef) ⟨t,ht,he⟩ ⟨u,hu,rfl⟩).elim
  · rintro (⟨rfl,rfl⟩ | ⟨v,ht,hu⟩)
    · rfl
    · exact ((atVertex _ _ _).mpr ht).trans ((atVertex _ _ _).mpr hu).symm

variable {W : Type} {H : SimpleGraph W} {C K S : H.Subgraph}

private def planeRim (P : HP25.PlaneEmbedding K.spanningCoe K.verts) (C : H.Subgraph) : Set ℂ :=
  ⋃ x, ⋃ y, ⋃ (_ : C.Adj x y), P.line x y

private theorem exists_rim_match {s : SurfaceKind} [T2Space s.Space] [Finite W]
    {Δ : Set s.Space} (base : SubgraphDrawing s S)
    (P : HP25.PlaneEmbedding K.spanningCoe K.verts) (hCS : C ≤ S) (hCK : C ≤ K)
    (hIncident : ∀ x ∈ C.verts, ∃ e : C.edgeSet, x ∈ e.val)
    (hBd : discBd Δ = ⋃ e : S.edgeSet, ⋃ (_ : e.val ∈ C.edgeSet), closure (base.edge e).val) :
    ∃ m : planeRim P C ≃ₜ discBd Δ,
      ∀ x : C.verts, ∃ hx : P.pt x.val ∈ planeRim P C,
        (m ⟨P.pt x.val,hx⟩).val = (base.vertex ⟨x.val,hCS.1 x.property⟩).val := by
  classical
  have hLoopless (e : S.edgeSet) :
      ∃ u v : S.verts, u ≠ v ∧ u.val ∈ e.val ∧ v.val ∈ e.val := by
    obtain ⟨⟨u,v⟩,h⟩ := e
    exact ⟨⟨u,h.fst_mem⟩,⟨v,h.snd_mem⟩,
      fun he => h.adj_sub.ne (congrArg Subtype.val he),Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩
  obtain ⟨A,hPoint,hArc⟩ := base.exists_arcLayout hLoopless
  let liftE (e : C.edgeSet) : S.edgeSet := ⟨e.val,Subgraph.edgeSet_mono hCS e.property⟩
  have hlift : Function.Injective liftE := fun _ _ h =>
    Subtype.ext (congrArg (fun e : S.edgeSet => e.val) h)
  let l (e : C.edgeSet) : C.verts := ⟨(A.first (liftE e)).val,
    Subgraph.mem_verts_of_mem_edge e.property ((A.incident _ _).mpr (Or.inl rfl))⟩
  let r (e : C.edgeSet) : C.verts := ⟨(A.last (liftE e)).val,
    Subgraph.mem_verts_of_mem_edge e.property ((A.incident _ _).mpr (Or.inr rfl))⟩
  have hNe (e : C.edgeSet) : (l e).val ≠ (r e).val := by
    intro he
    have hv : A.first (liftE e) = A.last (liftE e) := Subtype.ext he
    exact zero_ne_one (A.injective (liftE e) ((A.at_first (liftE e)).trans
      ((congrArg A.point hv).trans (A.at_last (liftE e)).symm)))
  have hLabel (e : C.edgeSet) : e.val = s((l e).val,(r e).val) :=
    Sym2.eq_of_ne_mem (hNe e) ((A.incident _ _).mpr (Or.inl rfl))
      ((A.incident _ _).mpr (Or.inr rfl)) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  have hAdj (e : C.edgeSet) : C.Adj (l e).val (r e).val :=
    (show s((l e).val,(r e).val) ∈ C.edgeSet from hLabel e ▸ e.property)
  let q : C.verts ↪ ℂ := ⟨fun x => P.pt x.val,
    fun x y he => Subtype.ext (P.injOn (hCK.1 x.property) (hCK.1 y.property) he)⟩
  let p : C.verts ↪ s.Space := ⟨fun x => A.point ⟨x.val,hCS.1 x.property⟩,
    fun x y he => Subtype.ext (congrArg (fun v : S.verts => v.val) (A.point.injective he))⟩
  choose γ hγ₀ hγ₁ using fun e =>
    P.isLine (l e).val (hCK.1 (l e).property) (r e).val (hCK.1 (r e).property) (hCK.2 (hAdj e))
  let a (e : C.edgeSet) (t : unitInterval) : ℂ := (γ e t).val
  let b (e : C.edgeSet) (t : unitInterval) : s.Space := A.arc (liftE e) t
  have hNoVertex (e : C.edgeSet) (t : unitInterval) (ht : t ∈ arcInterior)
      (v : W) (hv : v ∈ K.verts) (he : a e t = P.pt v) : False := by
    rcases P.avoid _ (hCK.1 (l e).property) _ (hCK.1 (r e).property)
        (hCK.2 (hAdj e)) v hv (he ▸ (γ e t).property) with hv' | hv'
    · have ht0 : t = 0 := (γ e).injective (Subtype.ext (he.trans (hv' ▸ (hγ₀ e).symm)))
      subst t
      exact (lt_irrefl (0 : ℝ)) ht.1
    · have ht1 : t = 1 := (γ e).injective (Subtype.ext (he.trans (hv' ▸ (hγ₁ e).symm)))
      subst t
      exact (lt_irrefl (1 : ℝ)) ht.2
  have hAvoid (e : C.edgeSet) : Disjoint (a e '' arcInterior) (range q) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t,ht,he⟩ ⟨v,rfl⟩
    exact hNoVertex e t ht v.val (hCK.1 v.property) he
  have hDisjoint : Pairwise fun e f => Disjoint (a e '' arcInterior) (a f '' arcInterior) := by
    intro e f hef
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t,ht,he⟩ ⟨u,_,hu⟩
    have hne : s((l e).val,(r e).val) ≠ s((l f).val,(r f).val) := fun h =>
      hef (Subtype.ext ((hLabel e).trans (h.trans (hLabel f).symm)))
    have hMeet : a e t ∈ P.line (l f).val (r f).val :=
      (hu.trans he.symm) ▸ (show a f u ∈ P.line (l f).val (r f).val from (γ f u).property)
    obtain ⟨v,hv,hv'⟩ := P.inter _ (hCK.1 (l e).property) _ (hCK.1 (r e).property)
      _ (hCK.1 (l f).property) _ (hCK.1 (r f).property) (hCK.2 (hAdj e)) (hCK.2 (hAdj f)) hne
      ⟨(γ e t).property,hMeet⟩
    have hVK : v ∈ K.verts := hv.1.elim
      (fun h => h.symm ▸ hCK.1 (l e).property) (fun h => h.symm ▸ hCK.1 (r e).property)
    exact hNoVertex e t ht v hVK hv'.symm
  have hAvoid' (e : C.edgeSet) : Disjoint (b e '' arcInterior) (range p) := by
    refine (A.avoids_vertices (liftE e)).mono_right ?_
    intro x hx
    obtain ⟨v,hv⟩ := mem_range.mp hx
    exact ⟨⟨v.val,hCS.1 v.property⟩,hv⟩
  have hDisjoint' : Pairwise fun e f => Disjoint (b e '' arcInterior) (b f '' arcInterior) :=
    fun _ _ hef => A.disjoint (hlift.ne hef)
  let a' (x : Σ _ : C.edgeSet, unitInterval) := a x.1 x.2
  let b' (x : Σ _ : C.edgeSet, unitInterval) := b x.1 x.2
  have ha' : Continuous a' := continuous_sigma_iff.mpr fun e =>
    continuous_subtype_val.comp (γ e).continuous
  have hb' : Continuous b' := continuous_sigma_iff.mpr fun e => A.continuous (liftE e)
  have same (x y : Σ _ : C.edgeSet, unitInterval) : a' x = a' y ↔ b' x = b' y :=
    (equal_arc_points_iff q l r a (fun e _ _ h => (γ e).injective (Subtype.ext h))
      hγ₀ hγ₁ hAvoid hDisjoint).trans
      (equal_arc_points_iff p l r b (fun e => A.injective (liftE e))
        (fun e => A.at_first (liftE e)) (fun e => A.at_last (liftE e)) hAvoid' hDisjoint').symm
  obtain ⟨m,hm⟩ := exists_homeomorph_of_equal_fibres ha' hb' same
  have haRim : range a' = planeRim P C := by
    ext x
    constructor
    · rintro ⟨⟨e,t⟩,rfl⟩
      exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hAdj e,(γ e t).property⟩⟩⟩
    · intro hx
      obtain ⟨u,hu⟩ := mem_iUnion.mp hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp hu
      obtain ⟨huv,hx⟩ := mem_iUnion.mp hv
      let e : C.edgeSet := ⟨s(u,v),huv⟩
      have hline : P.line u v = P.line (l e).val (r e).val := by
        rcases Sym2.eq_iff.mp (hLabel e) with ⟨hu,hv⟩ | ⟨hu,hv⟩
        · rw [hu,hv]
        · rw [hu,hv,P.line_comm]
      let x' : P.line (l e).val (r e).val := ⟨x,hline ▸ hx⟩
      exact ⟨⟨e,(γ e).symm x'⟩,congrArg Subtype.val ((γ e).apply_symm_apply x')⟩
  have edgeRange (e : C.edgeSet) : range (b e) = closure (base.edge (liftE e)).val := by
    rw [← hArc (liftE e)]
    exact (closure_arcInterior_image (A.continuous (liftE e))).symm
  have hbRim : range b' = discBd Δ := by
    rw [hBd]
    ext x
    constructor
    · rintro ⟨⟨e,t⟩,rfl⟩
      exact mem_iUnion.mpr ⟨liftE e,mem_iUnion.mpr ⟨e.property,edgeRange e ▸ mem_range_self t⟩⟩
    · intro hx
      obtain ⟨e,hx⟩ := mem_iUnion.mp hx
      obtain ⟨he,hx⟩ := mem_iUnion.mp hx
      let e' : C.edgeSet := ⟨e.val,he⟩
      have he' : liftE e' = e := Subtype.ext rfl
      rw [← he', ← edgeRange] at hx
      obtain ⟨t,rfl⟩ := hx
      exact ⟨⟨e',t⟩,rfl⟩
  let m' := (Homeomorph.setCongr haRim.symm).trans (m.trans (Homeomorph.setCongr hbRim))
  refine ⟨m',fun x => ?_⟩
  obtain ⟨e,hxe⟩ := hIncident x.val x.property
  rw [hLabel e,Sym2.mem_iff] at hxe
  rcases hxe with h | h
  · have hxl : x = l e := Subtype.ext h
    subst x
    have hf : P.pt (l e).val ∈ planeRim P C := haRim ▸ ((hγ₀ e) ▸ mem_range_self (f := a') ⟨e,0⟩)
    refine ⟨hf,?_⟩
    have he : (⟨P.pt (l e).val,haRim.symm ▸ hf⟩ : range a') =
        ⟨a' ⟨e,0⟩,mem_range_self _⟩ := Subtype.ext (hγ₀ e).symm
    change (m ⟨P.pt (l e).val,haRim.symm ▸ hf⟩).val = _
    rw [he,hm]
    exact (A.at_first (liftE e)).trans (hPoint _)
  · have hxr : x = r e := Subtype.ext h
    subst x
    have hf : P.pt (r e).val ∈ planeRim P C := haRim ▸ ((hγ₁ e) ▸ mem_range_self (f := a') ⟨e,1⟩)
    refine ⟨hf,?_⟩
    have he : (⟨P.pt (r e).val,haRim.symm ▸ hf⟩ : range a') =
        ⟨a' ⟨e,1⟩,mem_range_self _⟩ := Subtype.ext (hγ₁ e).symm
    change (m ⟨P.pt (r e).val,haRim.symm ▸ hf⟩).val = _
    rw [he,hm]
    exact (A.at_last (liftE e)).trans (hPoint _)

/-- A planar patch whose outer boundary is the prescribed rim can be drawn
inside the facial disc, with every original boundary vertex fixed. -/
theorem BridgePatchDrawing.of_facial_disc {s : SurfaceKind} [T2Space s.Space] [Finite W]
    {Δ : Set s.Space} (base : SubgraphDrawing s S)
    (hCS : C ≤ S) (hCK : C ≤ K) (hCommon : K ⊓ S ≤ C)
    (hIncident : ∀ x ∈ C.verts, ∃ e : C.edgeSet, x ∈ e.val)
    (hDisc : IsClosedDisc Δ)
    (hBd : discBd Δ = ⋃ e : S.edgeSet, ⋃ (_ : e.val ∈ C.edgeSet), closure (base.edge e).val)
    (hPlane : BoundsUnboundedFace C K) :
    Nonempty (BridgePatchDrawing K base (Δ \ discBd Δ)) := by
  classical
  obtain ⟨P,F,hF,hU,hFr⟩ := hPlane
  obtain ⟨m,hm⟩ := exists_rim_match base P hCS hCK hIncident hBd
  let B := planeRim P C
  have hBSub : B ⊆ P.U := by
    intro z hz
    obtain ⟨u,hu⟩ := mem_iUnion.mp hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hu
    obtain ⟨h,hz⟩ := mem_iUnion.mp hv
    exact P.line_subset_U (hCK.1 h.fst_mem) (hCK.1 h.snd_mem) (hCK.2 h) hz
  obtain ⟨o⟩ := hDisc.isOArc_discBd
  let o' := o.trans m.symm
  have J : IsJordanParts B := isJordanParts o'
  have hOuter : F = outer B := P.eq_outer_of_frontier J hF hBSub hFr hU
  obtain ⟨hClosed,hClosedBd⟩ := isClosedDisc_closedInner ⟨o'⟩
  let p : discBd (closedInner B) ≃ₜ discBd Δ := (Homeomorph.setCongr hClosedBd).trans m
  obtain ⟨g,hg⟩ := GM12.exists_disc_homeomorph_extending_boundary hClosed hDisc p
  have hInside : P.U ⊆ closedInner B := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr h
    · exact Or.inl ((show x ∈ inner B ∪ outer B from J.union_eq.symm ▸ h).resolve_right
        (fun hx' => (P.isOpen_of_mem_faces hF).2.2 (hOuter.symm ▸ hx') hx))
  obtain ⟨z,hz⟩ := J.isConnected_inner.nonempty
  let f (x : ℂ) : s.Space := if hx : x ∈ closedInner B then (g ⟨x,hx⟩).val
    else (g ⟨z,Or.inl hz⟩).val
  have hf (x : ℂ) (hx : x ∈ closedInner B) : f x = (g ⟨x,hx⟩).val := dite_eq_left hx
  have hCont : ContinuousOn f (closedInner B) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp g.continuous).congr fun x => (hf _ x.property).symm)
  have hInj : InjOn f (closedInner B) := by
    intro x hx y hy he
    rw [hf _ hx,hf _ hy] at he
    exact congrArg Subtype.val (g.injective (Subtype.ext he))
  have hRim (x : B) : f x.val = (m x).val := by
    rw [hf _ (Or.inr x.property)]
    exact hg ⟨x.val,hClosedBd.symm ▸ x.property⟩
  have hToInterior (x : ℂ) (hx : x ∈ P.U) (hOff : x ∉ B) : f x ∈ Δ \ discBd Δ := by
    rw [hf _ (hInside hx)]
    refine ⟨(g ⟨x,hInside hx⟩).property,?_⟩
    intro he
    let y := m.symm ⟨(g ⟨x,hInside hx⟩).val,he⟩
    have hy : (m y).val = (g ⟨x,hInside hx⟩).val :=
      congrArg Subtype.val (m.apply_symm_apply _)
    have heq := (hf _ (Or.inr y.property)).symm.trans ((hRim y).trans hy)
    have hxy : y.val = x := congrArg Subtype.val (g.injective (Subtype.ext heq))
    exact hOff (hxy ▸ y.property)
  apply BridgePatchDrawing.of_plane_chart P f (hCont.mono hInside) (hInj.mono hInside)
  · intro x hx
    obtain ⟨h,he⟩ := hm ⟨x.val,hCommon.1 ⟨x.property,hx⟩⟩
    exact (hRim ⟨_,h⟩).trans he
  · intro x hOff
    apply hToInterior _ (P.pt_mem_U x.property)
    intro h
    obtain ⟨u,hu⟩ := mem_iUnion.mp h
    obtain ⟨v,hv⟩ := mem_iUnion.mp hu
    obtain ⟨hC,hx⟩ := mem_iUnion.mp hv
    rcases P.avoid u (hCK.1 hC.fst_mem) v (hCK.1 hC.snd_mem) (hCK.2 hC) _ x.property hx with h | h
    · exact hOff (h.symm ▸ hCS.1 hC.fst_mem)
    · exact hOff (h.symm ▸ hCS.1 hC.snd_mem)
  · intro x y hK hS
    rintro _ ⟨w,⟨hw,hwOff⟩,rfl⟩
    apply hToInterior _ (P.line_subset_U hK.fst_mem hK.snd_mem hK hw)
    intro h
    obtain ⟨u,hu⟩ := mem_iUnion.mp h
    obtain ⟨v,hv⟩ := mem_iUnion.mp hu
    obtain ⟨hC,hwC⟩ := mem_iUnion.mp hv
    have hne : s(x,y) ≠ s(u,v) := fun he =>
      hS (show s(x,y) ∈ S.edgeSet from he.symm ▸ hCS.2 hC)
    obtain ⟨a,ha,rfl⟩ := P.inter x hK.fst_mem y hK.snd_mem u (hCK.1 hC.fst_mem)
      v (hCK.1 hC.snd_mem) hK (hCK.2 hC) hne ⟨hw,hwC⟩
    rcases ha.1 with ha | ha
    · exact hwOff (Or.inl (congrArg P.pt ha))
    · exact hwOff (Or.inr (congrArg P.pt ha))

/-- Every vertex of a facial circuit is incident with an edge of that
circuit. -/
theorem IsCircuit.exists_incident_edge (hC : IsCircuit C) {x : W} (hx : x ∈ C.verts) :
    ∃ e : C.edgeSet, x ∈ e.val := by
  obtain ⟨v,P,hP,rfl⟩ := hC
  obtain ⟨e,he,hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hP.not_nil).mp
    ((Walk.mem_verts_toSubgraph P).mp hx)
  exact ⟨⟨e,P.mem_edges_toSubgraph.mpr he⟩,hxe⟩

/-- Subdivision preserves the existence of an incident edge at every
vertex of the boundary. -/
theorem Subdivision.exists_incident_edge_of_image {V : Type} {G : SimpleGraph V}
    {D : G.Subgraph} (M : Subdivision G H) (hD : IsCircuit D) {x : W}
    (hx : x ∈ (M.image D).verts) : ∃ e : (M.image D).edgeSet, x ∈ e.val := by
  have onPath {u v : V} (huv : D.Adj u v) {y : W}
      (hy : y ∈ (M.path (D.adj_sub huv)).support) :
      ∃ e : (M.image D).edgeSet, y ∈ e.val := by
    let P := M.path (D.adj_sub huv)
    have hN : ¬ P.Nil := fun h => (D.adj_sub huv).ne
      (M.branch.injective (((M.isPath (D.adj_sub huv)).nil_iff_eq).mp h))
    obtain ⟨e,he,hye⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hN).mp hy
    have he' := P.mem_edges_toSubgraph.mpr he
    obtain ⟨a,b⟩ := e
    exact ⟨⟨s(a,b),⟨u,v,huv,he'⟩⟩,hye⟩
  rcases hx with ⟨v,hv,rfl⟩ | ⟨u,v,huv,hx⟩
  · obtain ⟨⟨⟨a,b⟩,hab⟩,hve⟩ := hD.exists_incident_edge hv
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact onPath hab (M.path (D.adj_sub hab)).start_mem_support
    · exact onPath hab (M.path (D.adj_sub hab)).end_mem_support
  · exact onPath huv hx

/-- Locally planar patches on the boundaries of pairwise disjoint face
interiors assemble to a drawing of the whole graph. -/
theorem exists_drawing_of_locallyPlanar_facial_discs {s : SurfaceKind} [T2Space s.Space]
    [Finite W] {D : Disks H} (localPlanarity : LocallyPlanar S D)
    (hBoundary : ∀ C ∈ D, C ≤ S) (base : SubgraphDrawing s S)
    (disc : D → Set s.Space)
    (hDisc : ∀ C, IsClosedDisc (disc C))
    (hInc : ∀ (C : D) x, x ∈ C.val.verts → ∃ e : C.val.edgeSet, x ∈ e.val)
    (hRim : ∀ C, discBd (disc C) =
      ⋃ e : S.edgeSet, ⋃ (_ : e.val ∈ C.val.edgeSet), closure (base.edge e).val)
    (hFaces : Pairwise fun C C' =>
      Disjoint (disc C \ discBd (disc C)) (disc C' \ discBd (disc C')))
    (hOff : ∀ C, Disjoint base.drawing.U (disc C \ discBd (disc C))) :
    Nonempty (SimpleDrawing s H) := by
  refine exists_drawing_of_locallyPlanar localPlanarity hBoundary base
    (fun C => disc C \ discBd (disc C)) hFaces hOff ?_
  intro C K hCK hCommon hPlane
  exact BridgePatchDrawing.of_facial_disc base (hBoundary _ C.property) hCK hCommon
    (hInc C) (hDisc C) (hRim C) hPlane

end Paper2.Surfaces.HegdeThomas
