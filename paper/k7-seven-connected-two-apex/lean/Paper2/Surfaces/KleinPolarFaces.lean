module

public import Paper2.Surfaces.KleinConforming
public import Paper2.Surfaces.KleinHalfEdges
public import GraphMinor.GM06.Section5PolarRimCoordinates
public import GraphMinor.GM11.LocalCone
public import GraphMinor.Surface.Circle
import GraphMinor.GM06.Section5PolarAngularProjection
import GraphMinor.GM06.Section5PolarEdgeAccess
import GraphMinor.GM06.Section5PolarHalfedgeEquiv
import GraphMinor.GM06.Section5PolarRayCurves
import GraphMinor.GM06.Section5PolarRegionProjection
import GraphMinor.GM06.Section5PolarSubdrawingRegions
import GraphMinor.GM11.EdgeSides
import GraphMinor.GM11.PaintingCells
import GraphMinor.GM11.RadialCorners

/-! The directions belonging to one closed facial disc form one
corner in a polar chart of the drawing. -/

public section

namespace Paper2.Surfaces.HegdeThomas

open Set Topology GraphMinor Surface GM11 GM06 SimpleGraph unitInterval

/-- In a small polar chart, each labelled edge incident with the
centre occupies one ray, and no other edge occupies a rim direction. -/
theorem FacialDrawing.exists_labelled_polar_chart {s : SurfaceKind} {V : Type}
    {G : SimpleGraph V} {D : Disks G} (hSurface : IsClosedSurface s.Space)
    (F : FacialDrawing s G D) (v : V) (hTwo : 2 ≤ (G.neighborSet v).ncard)
    (A : ArcLayout s (fun (x : V) (e : G.edgeSet) => x ∈ e.val))
    (hV : ∀ x, A.point x = (F.drawing.vertex x).val)
    (hEdge : ∀ e, A.openEdge e = (F.drawing.edge e).val) :
    ∃ (Φ : C(ClosedUnitDisc,s.Space))
      (E : Set Circle) (d : G.neighborSet v ≃ E),
      IsPolar F.drawing.drawing (F.drawing.vertex v).val Φ ∧
      (∀ w, polarRimMap Φ w ∈ F.drawing.drawing.U ↔ w ∈ E) ∧
      (∀ a : G.neighborSet v, polarRimMap Φ (d a).val ∈
        (F.drawing.edge ⟨s(v,a.val),a.property⟩).val) ∧
      ∀ (a : G.neighborSet v) (x : s.Space), x ∈ range Φ →
        x ∈ (F.drawing.edge ⟨s(v,a.val),a.property⟩).val →
        ∃ t : I, 0 < t ∧ Φ (polarDiscPoint t (d a).val) = x := by
  let : T2Space s.Space := hSurface.2.1
  let Γ := F.drawing.drawing
  let z := (F.drawing.vertex v).val
  have hz : z ∈ Γ.V := (F.drawing.vertex v).property
  obtain ⟨γ,hγ,_,q,hq⟩ := F.drawing.exists_parametrised_halfEdges A hV hEdge v
  have hDeg : 2 ≤ Nat.card (halfEdges Γ γ z) := by
    rw [Nat.card_congr q]
    exact hTwo
  obtain ⟨Φ₀,hΦ₀⟩ := exists_isPolar_of_sectors hSurface hγ hz hDeg
  let O := (Γ.V \ {z})ᶜ
  have hO : IsOpen O := (Γ.finite_V.sdiff (t := {z})).isClosed.isOpen_compl
  have hzO : z ∈ O := fun h => h.2 (mem_singleton z)
  obtain ⟨Φ,hΦ,hΦO,e,he⟩ :=
    exists_polar_chart_with_halfedge_equiv hSurface hγ hz hΦ₀ hO hzO
  let E := {w : Circle | ∃ edge ∈ Γ.E, polarRimMap Φ w ∈ edge}
  let d : G.neighborSet v ≃ E := q.symm.trans e
  have hAvoid (w : Circle) : polarRimMap Φ w ∉ Γ.V := by
    intro h
    have hEq : polarRimMap Φ w = z := by
      by_contra hn
      exact hΦO (mem_range_self (polarDiscPoint 1 w)) ⟨h,hn⟩
    exact polarDiscPoint_one_ne_centre w (hΦ.inj (hEq.trans hΦ.centre.symm))
  have hDE (w : Circle) : polarRimMap Φ w ∈ Γ.U ↔ w ∈ E := by
    rw [Γ.U_eq]
    constructor
    · rintro (h | h)
      · exact (hAvoid w h).elim
      · obtain ⟨edge,hEdge',hClose⟩ := mem_iUnion₂.mp h
        exact ⟨edge,hEdge',(Γ.closure_diff_V hEdge').subset ⟨hClose,hAvoid w⟩⟩
    · rintro ⟨edge,he',hw⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨edge,he',subset_closure hw⟩)
  have hLabel (a : G.neighborSet v) : polarRimMap Φ (d a).val ∈
      (F.drawing.edge ⟨s(v,a.val),a.property⟩).val := by
    have h := polar_rim_mem_edge_of_halfedge_ray hγ hΦ (q.symm a) (d a).val (he (q.symm a))
    simpa only [← hq (q.symm a),q.apply_symm_apply] using h
  refine ⟨Φ,E,d,hΦ,hDE,hLabel,?_⟩
  intro a x hxΦ hxE
  have hx : x ≠ z := fun h => ((F.drawing.edge ⟨s(v,a.val),a.property⟩).property.2.1 hxE).2
    (h.symm ▸ hz)
  obtain ⟨θ,_,_,hθ⟩ := exists_polar_angular_projection hΦ
  obtain ⟨t,ht,heq⟩ := hθ x ⟨hxΦ,hx⟩
  have hθE : polarRimMap Φ (θ x) ∈ (F.drawing.edge ⟨s(v,a.val),a.property⟩).val := by
    apply (polar_ray_mem_atom_iff hΦ
      (Or.inl (Or.inr (F.drawing.edge ⟨s(v,a.val),a.property⟩).property))
        (polarDiscPoint_one_ne_centre (θ x)) t ht).mpr
    rwa [discScale_polarDiscPoint_one,heq]
  let w : E := ⟨θ x,⟨_,(F.drawing.edge ⟨s(v,a.val),a.property⟩).property,hθE⟩⟩
  obtain ⟨b,hb⟩ := d.surjective w
  have hb' : (d b).val = θ x := congrArg Subtype.val hb
  have hθB : polarRimMap Φ (θ x) ∈ (F.drawing.edge ⟨s(v,b.val),b.property⟩).val :=
    hb' ▸ hLabel b
  have he' := Γ.edge_eq_of_mem (F.drawing.edge ⟨s(v,a.val),a.property⟩).property
    (F.drawing.edge ⟨s(v,b.val),b.property⟩).property hθE hθB
  have hAB : s(v,a.val) = s(v,b.val) :=
    congrArg Subtype.val (F.drawing.edge.injective (Subtype.ext he'))
  have hab : a = b := by
    rcases Sym2.eq_iff.mp hAB with ⟨_,h⟩ | ⟨h,_⟩
    · exact Subtype.ext h
    · exact ((show G.Adj v b.val from b.property).ne h).elim
  exact ⟨t,ht,by rw [hab,hb',heq]⟩

/-- Two positive polar accesses to an open facial disc lie in a
common angular interval of that face. A small half-neighbourhood
inside the closed facial disc supplies the connected set of directions. -/
theorem FacialDrawing.isPreconnected_polar_rim_face {s : SurfaceKind}
    {V : Type} {G : SimpleGraph V} {D : Disks G}
    (hSurface : IsClosedSurface s.Space) (F : FacialDrawing s G D)
    {z : s.Space} (hz : z ∈ F.drawing.drawing.V)
    {Φ : C(ClosedUnitDisc,s.Space)} (hΦ : IsPolar F.drawing.drawing z Φ) (C : D) :
    IsPreconnected ((polarRimMap Φ) ⁻¹' F.face C) := by
  let : T2Space s.Space := hSurface.2.1
  let : LocallyConnectedSpace s.Space := IsClosedSurface.locallyConnectedSpace hSurface
  let Γ := F.drawing.drawing
  let R := F.face C
  let Δ := closure R
  have hDisc (Q : D) : IsOpenDisc (F.face Q) := by
    rw [← F.disc_interior]
    exact isOpenDisc_interior hSurface (F.closed_disc Q)
  have hRegions : Γ.R = range F.face :=
    regions_of_open_discs Γ F.face F.covers hDisc F.disjoint_faces
  have hR : R ∈ Γ.R := hRegions.symm ▸ mem_range_self C
  have hzU : z ∈ Γ.U := Γ.V_subset_U hz
  have hzR : z ∉ R := Set.disjoint_left.mp (F.off_support C) hzU
  have hSub : Γ.IsSubdrawing Γ := ⟨Subset.rfl,Subset.rfl⟩
  obtain ⟨q,hqc,hRayQ,hRegionQ⟩ :=
    exists_region_preserving_polar_angular_projection hSub hΦ hR hzU
  have hRay (w : Circle) (hw : polarRimMap Φ w ∈ R) (t : I) (ht : 0 < t) :
      polarRayCurve Φ w t ∈ R := by
    have hh := polar_ray_mem_region_of_subdrawing hSub hΦ hR
      (polarDiscPoint_one_ne_centre w) hw t ht
    rwa [discScale_polarDiscPoint_one] at hh
  apply isPreconnected_of_forall_pair
  intro w₁ hw₁ w₂ hw₂
  have hZero : (0 : I) ∈ closure (Ioi (0 : I)) := by
    rw [closure_Ioi' ⟨1,zero_lt_one⟩]
    exact le_rfl
  have hCentre : z ∈ Δ := by
    have h := mem_closure_image (polarRayCurve Φ w₁).continuous.continuousAt hZero
    rw [polarRayCurve_zero hΦ] at h
    refine closure_mono ?_ h
    rintro _ ⟨t,ht,rfl⟩
    exact hRay w₁ hw₁ t ht
  have hzBd : z ∈ discBd Δ := by
    by_contra h
    exact hzR ((F.disc_interior C).subset ⟨hCentre,h⟩)
  obtain ⟨U,W,hW,hzW,hU,hUD,hUBd,hUOff,hWU,_⟩ :=
    exists_half_nbhd (F.closed_disc C) isOpen_interior.isClosed_compl hzBd
      (show z ∉ (interior (range Φ))ᶜ from fun h => h hΦ.nhd)
  have hUR : U ⊆ R := by
    intro x hx
    exact (F.disc_interior C).subset ⟨hUD hx,fun h => Set.disjoint_left.mp hUBd hx h⟩
  have hUΦ : U ⊆ range Φ \ {z} := by
    intro x hx
    refine ⟨interior_subset (by
      by_contra h
      exact Set.disjoint_left.mp hUOff hx h),?_⟩
    rintro rfl
    exact hzR (hUR hx)
  have hUQ : q '' U ⊆ (polarRimMap Φ) ⁻¹' R := by
    rintro _ ⟨x,hx,rfl⟩
    exact hRegionQ x ⟨(hUΦ hx).1,hUR hx⟩
  have hAccess (w : Circle) (hw : polarRimMap Φ w ∈ R) : w ∈ q '' U := by
    obtain ⟨t,ht,_,htW⟩ := exists_pos_le (polarRayCurve Φ w).continuous hW
      (by rw [polarRayCurve_zero hΦ]; exact hzW) (show (0 : I) < 1 from zero_lt_one)
    have htR := hRay w hw t ht
    have htU : polarRayCurve Φ w t ∈ U := by
      apply hWU
      refine ⟨⟨htW t le_rfl,subset_closure htR⟩,?_⟩
      exact (show polarRayCurve Φ w t ∈ Δ \ discBd Δ from (F.disc_interior C).symm ▸ htR).2
    exact ⟨_,htU,hRayQ t ht w⟩
  exact ⟨q '' U,hUQ,hAccess w₁ hw₁,hAccess w₂ hw₂,hU.image q (hqc.mono hUΦ)⟩


/-- The rim slice of a face met on the rim is a full complementary
component of the occupied directions. -/
theorem FacialDrawing.polar_rim_face_eq_component {s : SurfaceKind}
    {V : Type} {G : SimpleGraph V} {D : Disks G}
    (hSurface : IsClosedSurface s.Space) (F : FacialDrawing s G D)
    {z : s.Space} (hz : z ∈ F.drawing.drawing.V)
    {Φ : C(ClosedUnitDisc,s.Space)} (hΦ : IsPolar F.drawing.drawing z Φ)
    {E : Set Circle} (hE : ∀ w, polarRimMap Φ w ∈ F.drawing.drawing.U ↔ w ∈ E)
    {C : D} {w : Circle} (hw : polarRimMap Φ w ∈ F.face C) :
    (polarRimMap Φ) ⁻¹' F.face C = connectedComponentIn Eᶜ w := by
  let Γ := F.drawing.drawing
  have hDisc (A : D) : IsOpenDisc (F.face A) := by
    rw [← F.disc_interior]
    exact isOpenDisc_interior hSurface (F.closed_disc A)
  have hRegions : Γ.R = range F.face :=
    regions_of_open_discs Γ F.face F.covers hDisc F.disjoint_faces
  have hSub : (polarRimMap Φ) ⁻¹' F.face C ⊆ Eᶜ := by
    intro a ha hb
    exact Set.disjoint_left.mp (F.off_support C) ((hE a).mpr hb) ha
  refine subset_antisymm
    ((F.isPreconnected_polar_rim_face hSurface hz hΦ C).subset_connectedComponentIn hw hSub) ?_
  have hImage : polarRimMap Φ '' connectedComponentIn Eᶜ w ⊆ Γ.Uᶜ := by
    rintro _ ⟨a,ha,rfl⟩ h
    exact (connectedComponentIn_subset _ _ ha) ((hE a).mp h)
  have hw' : polarRimMap Φ w ∈ Γ.Uᶜ := fun h => Set.disjoint_left.mp (F.off_support C) h hw
  have hwImage : polarRimMap Φ w ∈ polarRimMap Φ '' connectedComponentIn Eᶜ w :=
    mem_image_of_mem _ (mem_connectedComponentIn (hSub hw))
  have hImgConnected := (isPreconnected_connectedComponentIn (F := Eᶜ) (x := w)).image (polarRimMap Φ)
    (polarRimMap Φ).continuous.continuousOn
  have hC : F.face C ∈ Γ.R := hRegions.symm ▸ mem_range_self C
  have hComp : connectedComponentIn Γ.Uᶜ (polarRimMap Φ w) ∈ Γ.R := by
    apply (mem_R_iff Γ).mpr
    exact ⟨polarRimMap Φ w,hw',by simp only [compl_eq_univ_sdiff]⟩
  have he := region_eq_of_mem hComp hC (mem_connectedComponentIn hw') hw
  intro a ha
  exact he ▸ hImgConnected.subset_connectedComponentIn hwImage hImage (mem_image_of_mem _ ha)

private theorem endpoints_mem_closure_circleOpenArc (a b : Circle) :
    a ∈ closure (circleOpenArc a b) ∧ b ∈ closure (circleOpenArc a b) := by
  have hEq : closure (Ioo (0 : I) 1) = Icc (0 : I) 1 := closure_Ioo zero_ne_one
  have h0 : (0 : I) ∈ closure (Ioo (0 : I) 1) := hEq.symm ▸ left_mem_Icc.mpr zero_le_one
  have h1 : (1 : I) ∈ closure (Ioo (0 : I) 1) := hEq.symm ▸ right_mem_Icc.mpr zero_le_one
  have hL := mem_closure_image (Circle.path a b).continuous.continuousAt h0
  have hR := mem_closure_image (Circle.path a b).continuous.continuousAt h1
  rw [(Circle.path a b).source] at hL
  rw [(Circle.path a b).target] at hR
  exact ⟨hL,hR⟩

private theorem FacialDrawing.edge_mem_face_of_rim_point {s : SurfaceKind} [T2Space s.Space]
    {V : Type} {G : SimpleGraph V} {D : Disks G} (F : FacialDrawing s G D)
    {C : D} {e : G.edgeSet} {x : s.Space}
    (hx : x ∈ (F.drawing.edge e).val) (hxC : x ∈ closure (F.face C)) :
    e.val ∈ C.val.edgeSet := by
  let Γ := F.drawing.drawing
  have hxUV := (F.drawing.edge e).property.2.1 hx
  have hB : x ∈ discBd (closure (F.face C)) := by
    by_contra h
    have hC := (F.disc_interior C).subset ⟨hxC,h⟩
    exact Set.disjoint_left.mp (F.off_support C) hxUV.1 hC
  rw [F.boundary C] at hB
  obtain ⟨f,hf,hxf⟩ := mem_iUnion₂.mp hB
  have hxf' : x ∈ (F.drawing.edge f).val :=
    (Γ.closure_diff_V (F.drawing.edge f).property).subset ⟨hxf,hxUV.2⟩
  have he := Γ.edge_eq_of_mem (F.drawing.edge e).property (F.drawing.edge f).property hx hxf'
  exact (F.drawing.edge.injective (Subtype.ext he)).symm ▸ hf

/-- A sufficiently small polar chart bijects its consecutive rim gaps
with the incident faces, and identifies both end edges of every gap. -/
theorem FacialDrawing.exists_polar_face_gaps {s : SurfaceKind} {V : Type} [Finite V]
    {G : SimpleGraph V} {D : Disks G} (hSurface : IsClosedSurface s.Space)
    (F : FacialDrawing s G D) {v : V}
    {Φ : C(ClosedUnitDisc,s.Space)} (hΦ : IsPolar F.drawing.drawing (F.drawing.vertex v).val Φ)
    {E : Set Circle} (d : G.neighborSet v ≃ E)
    (hE : ∀ w, polarRimMap Φ w ∈ F.drawing.drawing.U ↔ w ∈ E)
    (hEnd : ∀ a : E, polarRimMap Φ a.val ∈
      (F.drawing.edge ⟨s(v,(d.symm a).val),(d.symm a).property⟩).val)
    (hTwo : 2 ≤ E.ncard) :
    ∃ (next : E → E) (face : E → D), (∀ a, next a ≠ a) ∧ Function.Injective face ∧
      (∀ a, (polarRimMap Φ) ⁻¹' F.face (face a) = circleOpenArc a.val (next a).val) ∧
      (∀ a, nextSegment E a.val = circleOpenArc a.val (next a).val) ∧
      (∀ a x, (face a).val.Adj v x ↔ x = (d.symm a).val ∨ x = (d.symm (next a)).val) ∧
      ∀ C : D, v ∈ C.val.verts → C ∈ range face := by
  classical
  let : T2Space s.Space := hSurface.2.1
  let : LocallyConnectedSpace s.Space := IsClosedSurface.locallyConnectedSpace hSurface
  let Γ := F.drawing.drawing
  let z := (F.drawing.vertex v).val
  have hz : z ∈ Γ.V := (F.drawing.vertex v).property
  let : Finite E := Finite.of_equiv (G.neighborSet v) d
  have hFinite : E.Finite := Set.toFinite _
  have hOther (a : E) : (E \ {a.val}).Nonempty := by
    by_contra h
    have he : E = {a.val} := subset_antisymm
      (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp h))
      (singleton_subset_iff.mpr a.property)
    rw [he,ncard_singleton] at hTwo
    omega
  have hNext (a : E) : ∃ b : E, b ≠ a ∧ nextSegment E a.val = circleOpenArc a.val b.val := by
    obtain ⟨b,hb,hmin⟩ := exists_min_on_finite (hFinite.sdiff) (hOther a) (a.val.angleDiff)
    exact ⟨⟨b,hb.1⟩,fun h => hb.2 (congrArg Subtype.val h),
      nextSegment_eq_circleOpenArc_of_min hb hmin⟩
  choose next hNe hArc using hNext
  have hFace (a : E) : ∃ C : D, (polarRimMap Φ) ⁻¹' F.face C = circleOpenArc a.val (next a).val := by
    obtain ⟨w,hw⟩ := nextSegment_nonempty hFinite a.property
    have hw' : polarRimMap Φ w ∈ Γ.Uᶜ :=
      fun h => nextSegment_subset_compl hw ((hE w).mp h)
    obtain ⟨C,hC⟩ := mem_iUnion.mp (F.covers.subset hw')
    refine ⟨C,?_⟩
    rw [F.polar_rim_face_eq_component hSurface hz hΦ hE hC,
      connectedComponentIn_compl_eq_nextSegment hFinite a.property hw, hArc a]
  choose face hArcFace using hFace
  have hInj : Function.Injective face := by
    intro a b h
    obtain ⟨w,hw⟩ := nextSegment_nonempty hFinite a.property
    have hw' : w ∈ nextSegment E b.val := by
      rwa [hArc b,← hArcFace b,← h,hArcFace a,← hArc a]
    have hUnique := exists_unique_nextSegment_of_mem_compl hFinite ⟨a.val,a.2⟩
      (nextSegment_subset_compl hw)
    exact Subtype.ext (hUnique.unique ⟨a.2,hw⟩ ⟨b.2,hw'⟩)
  have hAdj (a : E) :
      (face a).val.Adj v (d.symm a).val ∧ (face a).val.Adj v (d.symm (next a)).val := by
    have hClose (w : Circle) (hw : w ∈ closure (circleOpenArc a.val (next a).val)) :
        polarRimMap Φ w ∈ closure (F.face (face a)) := by
      rw [← hArcFace a] at hw
      exact closure_mono (image_preimage_subset ..)
        (mem_closure_image (polarRimMap Φ).continuous.continuousAt hw)
    have hEnds := endpoints_mem_closure_circleOpenArc a.val (next a).val
    exact ⟨F.edge_mem_face_of_rim_point (hEnd a) (hClose a.val hEnds.1),
      F.edge_mem_face_of_rim_point (hEnd (next a)) (hClose (next a).val hEnds.2)⟩
  have hSector (a : E) (x : V) :
      (face a).val.Adj v x ↔ x = (d.symm a).val ∨ x = (d.symm (next a)).val := by
    have hNe' (h : (d.symm a).val = (d.symm (next a)).val) : False :=
      hNe a (d.symm.injective (Subtype.ext h)).symm
    let A := (face a).val
    have hCard : (A.neighborSet v).ncard = 2 := by
      obtain ⟨u,p,hp,he⟩ := F.circuit A (face a).property
      have hv : v ∈ A.verts := A.edge_vert (hAdj a).1
      rw [← he] at hv ⊢
      exact hp.ncard_neighborSet_toSubgraph_eq_two ((p.mem_verts_toSubgraph).mp hv)
    have he : ({(d.symm a).val,(d.symm (next a)).val} : Set V) = A.neighborSet v :=
      Set.eq_of_subset_of_ncard_le (by
        rw [insert_subset_iff,singleton_subset_iff]
        exact hAdj a) (by rw [hCard,ncard_pair hNe'])
    change x ∈ A.neighborSet v ↔ _
    rw [← he,mem_insert_iff,mem_singleton_iff]
  refine ⟨next,face,hNe,hInj,hArcFace,hArc,hSector,?_⟩
  intro C hCv
  obtain ⟨u,p,hp,he⟩ := F.circuit C.val C.property
  rw [← he] at hCv
  obtain ⟨e,he',hvE⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp
    ((p.mem_verts_toSubgraph).mp hCv)
  let e' : G.edgeSet := ⟨e,p.edges_subset_edgeSet he'⟩
  have hzClose : z ∈ closure (F.face C) := by
    apply Surface.discBd_subset _
    rw [F.boundary C]
    exact mem_iUnion₂.mpr ⟨e',he ▸ p.mem_edges_toSubgraph.mpr he',
      (F.drawing.incident v e').mpr hvE⟩
  obtain ⟨y,hyN,hyC⟩ := mem_closure_iff_nhds.mp hzClose _ (isOpen_interior.mem_nhds hΦ.nhd)
  have hDisc (A : D) : IsOpenDisc (F.face A) := by
    rw [← F.disc_interior]
    exact isOpenDisc_interior hSurface (F.closed_disc A)
  have hRegions : Γ.R = range F.face := regions_of_open_discs Γ F.face F.covers hDisc F.disjoint_faces
  have hCr : F.face C ∈ Γ.R := hRegions.symm ▸ mem_range_self C
  obtain ⟨q,_,_,hQ⟩ := exists_region_preserving_polar_angular_projection
    (show Γ.IsSubdrawing Γ from ⟨Subset.rfl,Subset.rfl⟩) hΦ hCr (Γ.V_subset_U hz)
  have hRimC := hQ y ⟨interior_subset hyN,hyC⟩
  have hMiss : q y ∈ Eᶜ :=
    fun h => Set.disjoint_left.mp (F.off_support C) ((hE _).mpr h) hRimC
  have hNonempty : E.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,ncard_empty] at hTwo
    omega
  obtain ⟨a,⟨ha,hw⟩,_⟩ := exists_unique_nextSegment_of_mem_compl hFinite hNonempty hMiss
  let a' : E := ⟨a,ha⟩
  have hWa : q y ∈ (polarRimMap Φ) ⁻¹' F.face (face a') := by
    rw [hArcFace a',← hArc a']
    exact hw
  exact ⟨a',by
    by_contra hne
    exact Set.disjoint_left.mp (F.disjoint_faces hne) hWa hRimC⟩


/-- Conformality singles out exactly two mixed gaps in the polar
rotation. A gap is mixed precisely when its labelled face crosses. -/
theorem Split.two_crossed_polar_gaps {V A : Type} {G : SimpleGraph V} {v : V}
    (S : Split G v) {D : Disks G} (hS : S.Conforming D)
    {next : A → A} (u : A → V) {face : A → D}
    (hInj : Function.Injective face)
    (hSector : ∀ a x, (face a).val.Adj v x ↔ x = u a ∨ x = u (next a))
    (hFaces : ∀ C : D, v ∈ C.val.verts → C ∈ range face) :
    (∀ a, S.Crosses (face a).val ↔ ¬ (u a ∈ S.first ↔ u (next a) ∈ S.first)) ∧
    ∃ a b, a ≠ b ∧ ∀ k, S.Crosses (face k).val ↔ k = a ∨ k = b := by
  classical
  have hCross a := S.crosses_iff_of_sector (hSector a)
  refine ⟨fun a => ?_,?_⟩
  · rw [hCross a]
    by_cases ha : u a ∈ S.first <;> by_cases hb : u (next a) ∈ S.first <;> simp [ha,hb]
  · obtain ⟨C,hC,C',hC',hne,hBoth,hBoth',hOnly,_⟩ := hS
    have hAt {P : G.Subgraph} (h : S.Crosses P) : v ∈ P.verts := by
      obtain ⟨_,_,_,_,h,_⟩ := h
      exact P.edge_vert h
    obtain ⟨a,ha⟩ := hFaces ⟨C,hC⟩ (hAt hBoth)
    obtain ⟨b,hb⟩ := hFaces ⟨C',hC'⟩ (hAt hBoth')
    have ha' : (face a).val = C := congrArg Subtype.val ha
    have hb' : (face b).val = C' := congrArg Subtype.val hb
    refine ⟨a,b,fun h => hne (ha'.symm.trans ((congrArg (fun k => (face k).val) h).trans hb')),?_⟩
    intro k
    constructor
    · intro hk
      rcases hOnly _ (face k).property hk with h | h
      · exact Or.inl (hInj (Subtype.ext (h.trans ha'.symm)))
      · exact Or.inr (hInj (Subtype.ext (h.trans hb'.symm)))
    · rintro (rfl | rfl)
      · exact ha'.symm ▸ hBoth
      · exact hb'.symm ▸ hBoth'

end Paper2.Surfaces.HegdeThomas
