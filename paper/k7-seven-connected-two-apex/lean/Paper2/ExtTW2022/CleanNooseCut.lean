module

public import Paper2.ExtTW2022.NooseExterior
public import Paper2.ExtTW2022.RimCross
import Paper2.ExtTW2022.RestrictedOrder
import GraphMinor.Compute.Bridge13
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section4a
import GraphMinor.GM14.Section8
import GraphMinor.GM14.Section8Core
import GraphMinor.GM07.MatchDiscs

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem ends_mem_wholly_enclosed_cells {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} (hS : IsClosedSurface S) (D : TWDecomposition S G)
    {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (hCells : ∀ C ∈ D.cells, Disjoint (discInt C) (discBd Δ))
    {U : Set V} (hU : U = ⋃ C ∈ D.cells, ⋃ (_ : C ⊆ Δ), D.cellVertices C)
    (f : G.edgeSet) (hMeet : ((D.drawing.line f \ range D.drawing.point) ∩ Δ).Nonempty)
    {v : V} (hv : v ∈ f.val) : v ∈ U := by
  obtain ⟨z,hzF,hzΔ⟩ := hMeet
  obtain ⟨C,hC,hCF⟩ := D.edges_in_cells f
  have hIn := hCF hzF
  have hCΔ : C ⊆ Δ := (D.cell_in_crop_or_int_disjoint hS hΔ hC (hCells C hC)).resolve_right
    (fun h => Set.disjoint_left.mp h hIn hzΔ)
  have hF : D.drawing.line f ⊆ C := by
    obtain ⟨⟨x,y⟩,he⟩ := Sym2.mk_surjective f.val
    apply GM07.line_subset_of_inner (D.drawing.ends f he.symm) (D.closedDisc C hC).isClosed
    rintro z ⟨hz,hn⟩
    refine (hCF ⟨hz,?_⟩).1
    rintro ⟨w,rfl⟩
    have hw := (D.drawing.line_vertices f w).mp hz
    rw [← he] at hw
    change w ∈ s(x,y) at hw
    rw [Sym2.mem_iff] at hw
    exact hn (hw.imp (congrArg D.drawing.point) (congrArg D.drawing.point))
  rw [hU]
  exact mem_iUnion₂.mpr ⟨C,hC,mem_iUnion.mpr ⟨hCΔ,hF ((D.drawing.line_vertices f v).mpr hv)⟩⟩

private theorem exists_inner_walk {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (D : TWDecomposition S G)
    {Δ : Set S} {U : Set V}
    (hClosed : ∀ f : G.edgeSet, ((D.drawing.line f \ range D.drawing.point) ∩ Δ).Nonempty →
      ∀ v ∈ f.val, v ∈ U)
    {A : Graph V (Sym2 V)} (hA : A ≤ Graph.ofSimpleGraph G)
    (hEdge : ∀ e ∈ A.edgeSet, ∃ f : G.edgeSet, f.val = e ∧
      ((D.drawing.line f \ range D.drawing.point) ∩ Δ).Nonempty)
    {a b : V} (p : GraphWalk A a b) (ha : a ∈ U) (hp : p.IsSimple) :
    ∃ hx : a ∈ U, ∃ hy : b ∈ U, ∃ q : (G.induce U).Walk ⟨a,hx⟩ ⟨b,hy⟩,
      q.IsPath ∧ ∀ v : U, v ∈ q.support ↔ v.val ∈ p.support := by
  have hEnds {e : Sym2 V} (he : e ∈ A.edgeSet) {v : V} (hv : v ∈ e) : v ∈ U := by
    obtain ⟨f,rfl,hf⟩ := hEdge e he
    exact hClosed f hf v hv
  have hAll : ∀ x ∈ p.support, x ∈ U := by
    clear hp
    induction p with
    | nil => simpa [GraphWalk.support] using ha
    | @cons x y z e h p ih =>
      have heq := (Graph.ofSimpleGraph_isLink G e x y).mp (hA.isLink_mono h)
      have hy := hEnds h.edge_mem (heq.1.symm ▸ Sym2.mem_iff.mpr (Or.inr rfl) : y ∈ e)
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ha
      · exact ih hy v hv
  obtain ⟨w,hSupp,_⟩ := exists_walk_up_of_le hA p
  let q := w.toSimpleGraphWalk
  have hSuppQ : q.support = p.support := w.support_toSimpleGraphWalk.trans hSupp
  have hUq : ∀ v ∈ q.support, v ∈ U := fun v hv => hAll v (hSuppQ ▸ hv)
  have hPath : q.IsPath := w.isPath_toSimpleGraphWalk (by simpa [GraphWalk.IsSimple,hSupp] using hp)
  have hInd := q.map_induce hUq
  refine ⟨_,_,q.induce U hUq, ?_,?_⟩
  · apply Walk.IsPath.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    rw [hInd]
    exact hPath
  · intro v
    rw [← hSuppQ, Walk.support_induce]
    exact List.mem_attachWith hUq v

/-- A retained cross pulls back to the inner graph once that graph
contains all endpoints of edges drawn on the inner side of the noose. -/
private theorem cross_pulls_back_to_inner_vertices {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hV : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ range R.point)
    {U : Set V}
    (hClosed : ∀ f : G.edgeSet,
      ((R.rendition.dec.drawing.line f \ range R.point) ∩ Δ).Nonempty → ∀ v ∈ f.val, v ∈ U)
    (hX : R.rendition.dec.boundary Δ ⊆ U) {Ψ : CyclicPerm U}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {W : Set V} (hCross : HasCrossIn G Ω W) :
    HasCrossIn (G.induce U) Ψ (Subtype.val ⁻¹' W) := by
  classical
  let D := R.rendition.dec
  let X := W ∩ D.boundary Δ
  obtain ⟨A,B,Y,hSep,hAW,hBW,hEdge,hY,hVtx,_,_,_⟩ :=
    exists_noose_separation_with_drawing hS R hClean hΔ hV hBd W
  have hAB : A.vertexSet ∩ B.vertexSet = X := by
    rw [hAW,hBW]
    ext v
    change (v ∈ W ∧ R.point v ∈ Δ) ∧ (v ∈ W ∧ R.point v ∉ discInt Δ) ↔
      v ∈ W ∧ R.point v ∈ discBd Δ
    exact ⟨fun ⟨⟨hw,hi⟩,_,hn⟩ => ⟨hw,by by_contra hb; exact hn ⟨hi,hb⟩⟩,
      fun ⟨hw,hb⟩ => ⟨⟨hw,discBd_subset Δ hb⟩,hw,fun h => h.2 hb⟩⟩
  obtain ⟨Ωw,hRim⟩ := Ω.exists_isRestriction W
  have hNat : GM14.IsNaturalOrderFrom R.point Ωw (discBd R.rendition.disk) := by
    obtain ⟨hc,φ,hMem,hClock⟩ := R.rendition.order
    exact ⟨hc,φ,fun v hv => hMem v (hRim.bar_subset hv),fun _ _ _ h => hClock _ _ _
      ((hRim.isClockwise3_iff.mp h).2.2.2)⟩
  obtain ⟨Ψ₀,hBar₀,hNat₀⟩ := GM14.exists_natural_order_injOn hΔ.isOArc_discBd
    (Set.toFinite X) R.point.injective.injOn (fun _ hx => hx.2)
  let : CompactSpace S := hS.1
  let : Nonempty S := ⟨(hΔ.some ⟨0, by simp [ClosedUnitDisc]⟩).val⟩
  obtain ⟨Ψ₁,_,hBar₁,hNat₁,hPres⟩ :=
    GM14.exists_presentation_of_drawing (β := Sym2 V) R.rendition.isDisc hΔ hSub hNat hNat₀
  have hInnerBar : Ψ₁.bar = X := hBar₁.trans hBar₀
  have hOuterRim (v : V) : R.point v ∈ discBd R.rendition.disk ↔ v ∈ Ω.bar := by
    change v ∈ D.boundary R.rendition.disk ↔ _
    rw [← R.rendition.rim]
  have hRimB : Ωw.bar ⊆ B.vertexSet := by
    intro v hv
    have hv' : v ∈ Ω.bar ∩ W := hRim.1 ▸ hv
    rw [hBW]
    exact ⟨hv'.2, fun ht => (discInt_mono (fun z => (hS.2.2 z).isManifoldPoint) hΔ hSub ht).2
      ((hOuterRim v).mpr hv'.1)⟩
  let N : Neighborhood V (Sym2 V) :=
    ⟨B,Ωw,Ψ₁,Set.toFinite _,Set.toFinite _,hRimB,
      hInnerBar.symm ▸ (hAB ▸ inter_subset_right)⟩
  let Sin : Society V (Sym2 V) :=
    ⟨A,Ψ₁,Set.toFinite _,Set.toFinite _,hInnerBar.symm ▸ (hAB ▸ inter_subset_left)⟩
  let Sout : Society V (Sym2 V) :=
    ⟨(Graph.ofSimpleGraph G).induce W,Ωw,Set.toFinite _,Set.toFinite _,hRim.1 ▸ inter_subset_right⟩
  obtain ⟨P,_,_,_,_,_,_⟩ := hPres N Y rfl rfl hY hVtx
    (fun v hv => by
      have hvW : v ∈ W := (hBW ▸ hv).1
      change R.point v ∈ discBd R.rendition.disk ↔ v ∈ Ωw.bar
      rw [hRim.1]
      exact ⟨fun hb => ⟨(hOuterRim v).mp hb,hvW⟩,fun h => (hOuterRim v).mpr h.1⟩)
    (fun v hv => by
      have hvW : v ∈ W := (hBW ▸ hv).1
      change R.point v ∈ discBd Δ ↔ v ∈ Ψ₁.bar
      rw [hInnerBar]
      exact ⟨fun hb => ⟨hvW,hb⟩,fun h => h.2⟩)
  have hComp : Sout.IsComposition Sin N := ⟨⟨hSep,hRimB⟩,rfl,rfl,hInnerBar.trans hAB.symm⟩
  obtain ⟨a,c,b,d,p,q,_,_,hDis,hCr,hSupport⟩ := hCross
  have hpW (x) (hx : x ∈ p.support) : x ∈ W := hSupport (Or.inl hx)
  have hqW (x) (hx : x ∈ q.support) : x ∈ W := hSupport (Or.inr hx)
  have hProjection {x y : V} (w : G.Walk x y) (hw : ∀ v ∈ w.support, v ∈ W) :
      ∃ w' : GraphWalk Sout.G x y, {x | x ∈ w'.support} ⊆ twWalkVertices w := by
    have hW (v) (hv : v ∈ w.toGraphWalk.support) : v ∈ W := hw v (w.support_toGraphWalk ▸ hv)
    refine ⟨w.toGraphWalk.toInduce hW, ?_⟩
    have hSupp : ∀ {x y : V} (p : GraphWalk (Graph.ofSimpleGraph G) x y)
        (h : ∀ v ∈ p.support, v ∈ W), (p.toInduce h).support = p.support := by
      intro _ _ p
      induction p <;> intro h <;> simp [GraphWalk.toInduce, GraphWalk.support, *]
    intro v hv
    change v ∈ (w.toGraphWalk.toInduce hW).support at hv
    change v ∈ w.support
    rwa [hSupp _ hW, w.support_toGraphWalk] at hv
  obtain ⟨ha,hc,hb,hd,_,_⟩ := Compute.crosses_mem_and_ne hCr
  have ha' : a ∈ Ωw.bar := hRim.1 ▸ ⟨ha,hpW _ p.start_mem_support⟩
  have hc' : c ∈ Ωw.bar := hRim.1 ▸ ⟨hc,hpW _ p.end_mem_support⟩
  have hb' : b ∈ Ωw.bar := hRim.1 ▸ ⟨hb,hqW _ q.start_mem_support⟩
  have hd' : d ∈ Ωw.bar := hRim.1 ▸ ⟨hd,hqW _ q.end_mem_support⟩
  have hCr' : Ωw.Crosses a c b d := hRim.crosses_iff.mpr ⟨ha',hc',hb',hd',hCr⟩
  obtain ⟨P₁,P₂,hOuterCross⟩ := Sout.exists_isCross_of_disjoint_walks
    ha' hc' hb' hd'
    hCr' hDis (hProjection p hpW) (hProjection q hqW)
  obtain ⟨hCrooked,hTwo⟩ := hOuterCross.isCrookedTransaction_pair
  have hRural : N.IsRural :=
    ⟨P.Γ,P.Δ,P.Δ₀,P.isClosedDisc_Δ,P.Δ₀_subset_Δ,P.U_subset,
      P.mem_bd_Δ_iff,P.mem_bd_Δ₀_iff,P.agrees_Δ,P.agrees_Δ₀⟩
  obtain ⟨F,hF,hN⟩ := theorem_9_1_proof hComp hRural hCrooked (by rw [hTwo])
  obtain ⟨G₁,_,G₂,_,hNe,hPair⟩ := Sin.exists_crooked_pair_of_nonempty hF
    (Set.nonempty_of_ncard_ne_zero (by omega))
  obtain ⟨J,K,hInnerCross⟩ := GM14.Society.exists_isCross_of_isCrookedTransaction hPair (ncard_pair hNe)
  clear hCr' hOuterCross hCrooked hTwo hCr ha hc hb hd ha' hc' hb' hd'
  obtain ⟨hJK,a',c',b',d',⟨hJ,_,ha,hc⟩,⟨hK,_,hb,hd⟩,hCross⟩ := hInnerCross
  obtain ⟨hJA,j,hj,hJV,_⟩ := hJ
  obtain ⟨hKA,k,hk,hKV,_⟩ := hK
  have hLift : A ≤ Graph.ofSimpleGraph G :=
    hSep.1.trans ((Graph.ofSimpleGraph G).induce_le (subset_univ _))
  have hAin {v : V} (hv : v ∈ Ψ₁.bar) : v ∈ U := hX ((hInnerBar ▸ hv).2)
  obtain ⟨j',hJ',_⟩ := exists_walk_up_of_le hJA j
  obtain ⟨k',hK',_⟩ := exists_walk_up_of_le hKA k
  obtain ⟨aU,cU,p',hp',hP'⟩ := exists_inner_walk D hClosed hLift hEdge j'
    (hAin ha) (by simpa [GraphWalk.IsSimple,hJ'] using hj)
  obtain ⟨bU,dU,q',hq',hQ'⟩ := exists_inner_walk D hClosed hLift hEdge k'
    (hAin hb) (by simpa [GraphWalk.IsSimple,hK'] using hk)
  have hPsi {v : V} (hv : v ∈ Ψ₁.bar) (hvU : v ∈ U) : (⟨v,hvU⟩ : U) ∈ Ψ.bar := by
    rw [hBar]
    exact (hInnerBar ▸ hv).2
  let point : U ↪ S := ⟨R.point ∘ Subtype.val,R.point.injective.comp Subtype.val_injective⟩
  have hBack := (crosses_iff_pairs_cross_on hOrder (point := point)
    (hPsi ha aU) (hPsi hc cU) (hPsi hb bU) (hPsi hd dU)).mpr
    ((crosses_iff_pairs_cross_on hNat₁ ha hc hb hd).mp hCross)
  have hPV (v : U) (hv : v ∈ p'.support) : v.val ∈ J.vertexSet := by
    rw [hJV]
    exact hJ' ▸ (hP' v).mp hv
  have hQV (v : U) (hv : v ∈ q'.support) : v.val ∈ K.vertexSet := by
    rw [hKV]
    exact hK' ▸ (hQ' v).mp hv
  refine ⟨_,_,_,_,p',q',hp',hq',?_,hBack,?_⟩
  · exact Set.disjoint_left.mpr fun v hv hw => Set.disjoint_left.mp hJK (hPV v hv) (hQV v hw)
  · rintro v (hv | hv)
    · exact (hAW ▸ hJA.vertexSet_mono (hPV v hv)).1
    · exact (hAW ▸ hKA.vertexSet_mono (hQV v hv)).1

/-- A cross-killing set in the inner graph of a clean noose produces a
vortex-free shore of the original society with the same separator size. -/
private theorem vortexFreeSide_of_inner_vertex_cut {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hV : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ range R.point)
    {U : Set V}
    (hClosed : ∀ f : G.edgeSet,
      ((R.rendition.dec.drawing.line f \ range R.point) ∩ Δ).Nonempty → ∀ v ∈ f.val, v ∈ U)
    (hX : R.rendition.dec.boundary Δ ⊆ U) {Ψ : CyclicPerm U}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {Z : Set U} {k : ℕ} (hSize : Z.ncard ≤ k) (hNo : ¬ HasCrossIn (G.induce U) Ψ (univ \ Z)) :
    TWVortexFreeSide S G Ω k := by
  let B : Set V := Subtype.val '' Z
  let W : Set V := univ \ B
  obtain ⟨Ω', Ω₀, hRestr, hBar₀, hFun, hOrder₀⟩ :=
    exists_restricted_natural_order R.rendition.order W
  have hLe : (univ ∩ B).ncard ≤ k := by
    rw [univ_inter, show B = Subtype.val '' Z from rfl, ncard_image_of_injective _ Subtype.val_injective]
    exact hSize
  have hR : Ω.bar ∩ B ⊆ univ ∩ B := inter_subset_inter_left _ (subset_univ _)
  apply vortexFreeSide_of_no_cross_on_retained_side R.rendition.isDisc (univ_union B) hLe
    (fun _ _ _ hy => (hy.2 (mem_univ _)).elim) hR hRestr hBar₀ hFun
  intro h
  obtain ⟨a,c,b,d,p,q,hp,hq,hDis,hCross⟩ := exists_cross_walks h
  let f : G.induce W →g G := (SimpleGraph.Embedding.induce W).toHom
  let point : W ↪ S := ⟨R.point ∘ Subtype.val,R.point.injective.comp Subtype.val_injective⟩
  obtain ⟨ha,hc,hb,hd,_,_⟩ := Compute.crosses_mem_and_ne hCross
  have hRim {v : W} (hv : v ∈ Ω₀.bar) : v.val ∈ Ω.bar := by
    rw [hBar₀] at hv
    exact hRestr.bar_subset hv
  have hCr := (crosses_iff_pairs_cross_on R.rendition.order
    (hRim ha) (hRim hc) (hRim hb) (hRim hd)).mpr
    ((crosses_iff_pairs_cross_on hOrder₀ (point := point) ha hc hb hd).mp hCross)
  have hMap {a b : W} (p : (G.induce W).Walk a b) :
      twWalkVertices (p.map f) = Subtype.val '' twWalkVertices p := by
    ext v
    change v ∈ (p.map f).support ↔ _
    rw [Walk.support_map, List.mem_map]
    rfl
  have hSubP {a b : W} (p : (G.induce W).Walk a b) : twWalkVertices (p.map f) ⊆ W := by
    rw [hMap]
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  have hDisMap : Disjoint (twWalkVertices (p.map f)) (twWalkVertices (q.map f)) := by
    apply Set.disjoint_left.mpr
    intro v hpv hqv
    obtain ⟨x,hx,hxv⟩ := (hMap p).subset hpv
    obtain ⟨y,hy,hyv⟩ := (hMap q).subset hqv
    have he : x = y := Subtype.ext (hxv.trans hyv.symm)
    exact Set.disjoint_left.mp hDis hx (he.symm ▸ hy)
  have hOuter : HasCrossIn G Ω W :=
    ⟨a.val,c.val,b.val,d.val,p.map f,q.map f,hp.map Subtype.val_injective,
      hq.map Subtype.val_injective,hDisMap,hCr,union_subset (hSubP p) (hSubP q)⟩
  have hW : (Subtype.val ⁻¹' W : Set U) = univ \ Z := by
    ext v
    refine ⟨fun h => ⟨mem_univ _,fun hv => h.2 (mem_image_of_mem _ hv)⟩, ?_⟩
    rintro ⟨_,hv⟩
    refine ⟨mem_univ _,?_⟩
    rintro ⟨w,hw,hwv⟩
    exact hv (Subtype.ext hwv ▸ hw)
  exact hNo (hW ▸ cross_pulls_back_to_inner_vertices hS R hClean hΔ hSub hV hBd
    hClosed hX hBar hOrder hOuter)

/-- An exterior with clean cells transports surviving rim crosses
into the wholly enclosed cells of a noose avoiding cell interiors. -/
theorem cross_pulls_back_through_clean_noose {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hV : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ range R.point)
    (hCells : ∀ C ∈ R.rendition.dec.cells, Disjoint (discInt C) (discBd Δ))
    {U : Set V} (hU : U = ⋃ C ∈ R.rendition.dec.cells, ⋃ (_ : C ⊆ Δ), R.rendition.dec.cellVertices C)
    (hX : R.rendition.dec.boundary Δ ⊆ U) {Ψ : CyclicPerm U}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {W : Set V} (hCross : HasCrossIn G Ω W) :
    HasCrossIn (G.induce U) Ψ (Subtype.val ⁻¹' W) :=
  cross_pulls_back_to_inner_vertices hS R hClean hΔ hSub hV hBd
    (fun f hf _ hv => ends_mem_wholly_enclosed_cells hS R.rendition.dec hΔ hCells hU f hf hv)
    hX hBar hOrder hCross

/-- Deleting an inner cross-killing set gives a vortex-free shore with
the same budget when the tight noose avoids all cell interiors. -/
theorem vortexFreeSide_of_crossFree_inner_cut {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hV : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ range R.point)
    (hCells : ∀ C ∈ R.rendition.dec.cells, Disjoint (discInt C) (discBd Δ))
    {U : Set V} (hU : U = ⋃ C ∈ R.rendition.dec.cells, ⋃ (_ : C ⊆ Δ), R.rendition.dec.cellVertices C)
    (hX : R.rendition.dec.boundary Δ ⊆ U) {Ψ : CyclicPerm U}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {Z : Set U} {k : ℕ} (hSize : Z.ncard ≤ k) (hNo : ¬ HasCrossIn (G.induce U) Ψ (univ \ Z)) :
    TWVortexFreeSide S G Ω k :=
  vortexFreeSide_of_inner_vertex_cut hS R hClean hΔ hSub hV hBd
    (fun f hf _ hv => ends_mem_wholly_enclosed_cells hS R.rendition.dec hΔ hCells hU f hf hv)
    hX hBar hOrder hSize hNo

/-- Taking all vertices drawn in the closed inner disc permits the same
cut across a clean exterior even when the noose cuts cell interiors. -/
theorem vortexFreeSide_of_crossFree_drawn_inner_cut {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hV : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ range R.point)
    {Ψ : CyclicPerm (R.rendition.dec.discVertices Δ)}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {Z : Set (R.rendition.dec.discVertices Δ)} {k : ℕ} (hSize : Z.ncard ≤ k)
    (hNo : ¬ HasCrossIn (G.induce (R.rendition.dec.discVertices Δ)) Ψ (univ \ Z)) :
    TWVortexFreeSide S G Ω k :=
  vortexFreeSide_of_inner_vertex_cut hS R hClean hΔ hSub hV hBd
    (fun f hf v hv => edge_ends_in_disc_of_open_arc_meets hS R.rendition.dec.drawing hΔ hBd f hf
      ((R.rendition.dec.drawing.line_vertices f v).mpr hv))
    (preimage_mono (discBd_subset Δ)) hBar hOrder hSize hNo

end Paper2.ExtTW2022
