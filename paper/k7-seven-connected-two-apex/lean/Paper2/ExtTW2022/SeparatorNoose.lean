module

public import Paper2.ExtTW2022.NooseExterior
public import Paper2.ExtTW2022.NodeSeparator
import GraphMinor.GM07.SideDisc
import Paper2.ExtTW2022.NooseSeparator
import GraphMinor.GM07.CuffArcWalk
import GraphMinor.GM09.DiscDrawing
import GraphMinor.Surface.Gluing
import GraphMinor.GM16.DrawingSkeletonPaths
import GraphMinor.GM12.Section3OneDiscComplement
public import GraphMinor.Thomas.Separator
import GraphMinor.GM16.Section3

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- The noose part of the planar Menger argument, for a specified
separator. Its intersection with the drawing lies in that separator. -/
theorem exists_disc_of_drawing_separator {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (hSphere : IsSphere S) (Y : Drawing S)
    {D E X : Set S} (hD : IsClosedDisc D) (hE : IsClosedDisc E) (hDE : Disjoint D E)
    (hDI : Disjoint Y.U (discInt D)) (hEI : Disjoint Y.U (discInt E))
    (hDV : Y.U ∩ D ⊆ Y.V) (hEV : Y.U ∩ E ⊆ Y.V)
    (hSep : Thomas.Separates Y.toHypergraph.skeleton Y.V (Y.V ∩ D) (Y.V ∩ E) X) :
    ∃ B, IsClosedDisc B ∧ D ⊆ B ∧ Disjoint (discInt E) B ∧ discBd B ∩ Y.U ⊆ X := by
  let G := Y.toHypergraph.skeleton
  let K := Thomas.sepCompLeft G Y.V X (Y.V ∩ D)
  let Reach (u : S) (n : ℕ) := ∃ z ∈ (Y.V ∩ D) \ X, ∃ p : G.Walk z u,
    (∀ w ∈ p.support, w ∈ Y.V \ X) ∧ p.length = n
  let ρ (u : S) := sInf {n | Reach u n}
  have hρ (u : S) (hu : u ∈ K) : Reach u (ρ u) := by
    obtain ⟨_, z,hz,p,hp⟩ := hu
    exact Nat.sInf_mem (show ∃ n, Reach u n from ⟨_,z,hz,p,hp,rfl⟩)
  have hK : K ⊆ Y.V \ X := Thomas.sepCompLeft_subset_sdiff _ _ _ _
  have hKE : Disjoint K E := by
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨hu,z,hz,p,hp⟩ huE
    obtain ⟨x,hx,hxX⟩ := hSep.2 hz.1 ⟨hu.1,huE⟩ p (fun w h => (hp w h).1)
    exact (hp x hx).2 hxX
  have hCuff : Y.V ∩ discBd D ⊆ K ∪ X :=
    (inter_subset_inter_right _ (discBd_subset D)).trans
      (Thomas.subset_sepCompLeft_union G (Z₁ := Y.V ∩ D) (X := X) inter_subset_left)
  have hAdj {e : Set S} (he : e ∈ Y.E) {u v : S} (hu : u ∈ K) (hue : u ∈ closure e)
      (hv : v ∈ Y.V) (hve : v ∈ closure e) : v ∈ K ∪ X := by
    by_cases h : u = v
    · exact Or.inl (h ▸ hu)
    by_contra hn
    exact Thomas.not_adj_sepCompLeft_sepCompRight hu
      ⟨⟨hv,fun hx => hn (Or.inr hx)⟩,fun hx => hn (Or.inl hx)⟩
      ⟨h,e,⟨he,(hK hu).1,hue⟩,⟨he,hv,hve⟩⟩
  have hReach (u : S) (hu : u ∈ K) (huD : u ∉ discBd D) :
      ∃ e ∈ Y.E, ∃ v ∈ K, v ≠ u ∧ u ∈ closure e ∧ v ∈ closure e ∧
        (v ∉ discBd D → ρ v < ρ u) := by
    obtain ⟨z,hz,p,hp,hl⟩ := hρ u hu
    have huz : u ≠ z := fun e => huD (e.symm ▸ (show z ∈ discBd D from by
      by_contra hn
      exact Set.disjoint_left.mp hDI (Y.V_subset_U hz.1.1) ⟨hz.1.2,hn⟩))
    obtain ⟨v,hadj,q,hq⟩ := Walk.exists_eq_cons_of_ne huz p.reverse
    obtain ⟨huv,e,he,he'⟩ := hadj
    have hqW (w : S) (hw : w ∈ q.reverse.support) : w ∈ Y.V \ X := by
      rw [Walk.support_reverse, List.mem_reverse] at hw
      apply hp
      rw [← List.mem_reverse, ← Walk.support_reverse, hq]
      exact List.mem_cons_of_mem _ hw
    have hvK : v ∈ K := ⟨hqW v q.reverse.end_mem_support,z,hz,q.reverse,hqW⟩
    refine ⟨e,he.1,v,hvK,huv.symm,he.2.2,he'.2.2,fun _ => ?_⟩
    have hle : ρ v ≤ q.reverse.length := Nat.sInf_le (show Reach v q.reverse.length from
      ⟨z,hz,q.reverse,hqW,rfl⟩)
    have hlen : p.length = q.length + 1 := by
      rw [← p.length_reverse,hq]
      rfl
    rw [q.length_reverse] at hle
    omega
  exact GM07.exists_disc_of_side hS hSphere Y hD hE hDE
    (fun _ hx => hDV ⟨hx.1,discBd_subset _ hx.2⟩) hDI hEV hEI (hK.trans sdiff_subset)
    hSep.1 (Thomas.disjoint_sepCompLeft_sep _ _ _ _).symm hCuff hKE
    (fun _ he _ hu hue _ hv hve => hAdj he hu hue hv hve) hReach

private theorem exists_walk_of_drawing_walk {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {B : Graph V (Sym2 V)} (hB : B ≤ Graph.ofSimpleGraph G)
    (Y : GraphDrawing B S) (point : V ↪ S)
    (hPoint : ∀ v : B.vertexSet, (Y.iso.vertexEquiv v).val = point v.val)
    {u v : S} (w : GraphWalk Y.drawing.toGraph u v) :
    ∃ x y : V, point x = u ∧ point y = v ∧ ∃ p : G.Walk x y,
      ∀ z ∈ p.support, point z ∈ w.support := by
  let back (x : Y.drawing.V) := Y.iso.vertexEquiv.symm x
  have hBack (x : Y.drawing.V) : point (back x).val = x.val :=
    (hPoint (back x)).symm.trans (congrArg Subtype.val (Y.iso.vertexEquiv.apply_symm_apply x))
  induction w with
  | @nil z hz =>
    exact ⟨_,_,hBack ⟨z,hz⟩,hBack ⟨z,hz⟩,Walk.nil,by
      intro w hw
      have he : w = (back ⟨z,hz⟩).val := List.mem_singleton.mp hw
      rw [he,hBack]
      exact List.mem_singleton.mpr rfl⟩
  | @cons u w v e hLink tail ih =>
    obtain ⟨y,z,hy,hz,p,hp⟩ := ih
    let a := back ⟨u,hLink.left_mem⟩
    let b := back ⟨w,hLink.right_mem⟩
    let f := Y.iso.edgeEquiv.symm ⟨e,hLink.edge_mem⟩
    have hLink' : B.IsLink f.val a.val b.val := by
      apply (Y.iso.isLink_iff f a b).mpr
      have ha : Y.iso.vertexEquiv a = ⟨u,hLink.left_mem⟩ :=
        Y.iso.vertexEquiv.apply_symm_apply _
      have hb : Y.iso.vertexEquiv b = ⟨w,hLink.right_mem⟩ :=
        Y.iso.vertexEquiv.apply_symm_apply _
      have hf : Y.iso.edgeEquiv f = ⟨e,hLink.edge_mem⟩ :=
        Y.iso.edgeEquiv.apply_symm_apply _
      rw [ha,hb,hf]
      exact hLink
    have hb : b.val = y := point.injective ((hBack ⟨w,hLink.right_mem⟩).trans hy.symm)
    have hAdj : G.Adj a.val y := by
      obtain ⟨hE,he⟩ := (Graph.ofSimpleGraph_isLink G _ _ _).mp (hB.isLink_mono hLink')
      exact hb ▸ G.mem_edgeSet.mp (hE ▸ he)
    refine ⟨a.val,z,hBack ⟨u,hLink.left_mem⟩,hz,p.cons hAdj,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · change point a.val ∈ u :: tail.support
      rw [hBack ⟨u,hLink.left_mem⟩]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hp s hs)

private theorem exists_noose_of_exterior_drawing_on_sphere {S V : Type}
    [TopologicalSpace S] [T2Space S] {G : SimpleGraph V} {B : Graph V (Sym2 V)}
    (hS : IsClosedSurface S) (hSphere : IsSphere S) (hB : B ≤ Graph.ofSimpleGraph G)
    (Y : GraphDrawing B S) (point : V ↪ S)
    (hPoint : ∀ v : B.vertexSet, (Y.iso.vertexEquiv v).val = point v.val)
    {D F : Set S} (hD : IsClosedDisc D) (hF : IsClosedDisc F) (hStrict : D ⊆ discInt F)
    (hY : Y.drawing.U ⊆ F \ discInt D)
    (hDNormal : Y.drawing.U ∩ discBd D ⊆ Y.drawing.V)
    (hFNormal : Y.drawing.U ∩ discBd F ⊆ Y.drawing.V)
    {A C Z : Set V} (hA : ∀ v, point v ∈ discBd F → v ∈ A)
    (hC : ∀ v, point v ∈ discBd D → v ∈ C) (hZ : Z ⊆ B.vertexSet)
    (hHit : ∀ ⦃x y⦄, x ∈ A → y ∈ C → ∀ p : G.Walk x y, (twWalkVertices p ∩ Z).Nonempty) :
    ∃ Δ, IsClosedDisc Δ ∧ D ⊆ Δ ∧ Δ ⊆ F ∧ discBd Δ ∩ Y.drawing.U ⊆ point '' Z := by
  let E := closure (univ \ F)
  obtain ⟨hE,hEb⟩ := GM12.isClosedDisc_closure_compl_of_sphere hS hSphere hF
  have hEb' : discBd E = discBd F := hEb
  have hEeq : E = closure (Fᶜ) := by
    apply congrArg closure
    ext x
    exact ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩
  have hEd : discInt E = Fᶜ := by
    have hFront := GM11.IsClosedDisc.frontier_eq_discBd hS hF
    ext x
    change x ∈ E \ discBd E ↔ x ∉ F
    rw [hEb',← hFront,frontier_eq_closure_inter_closure,hF.isClosed.closure_eq,← hEeq]
    exact ⟨fun ⟨hx,hn⟩ hi => hn ⟨hi,hx⟩,
      fun hn => ⟨subset_closure ⟨mem_univ _,hn⟩,fun h => hn h.1⟩⟩
  have hDis : Disjoint D E := by
    refine Set.disjoint_left.mpr fun x hx he => ?_
    rw [hEeq] at he
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp he _
      (hF.isOpen_discInt (fun z => (hS.2.2 z).isManifoldPoint)) (hStrict hx)
    exact hy' hy.1
  have hEIn : Disjoint Y.drawing.U (discInt E) :=
    Set.disjoint_left.mpr fun _ hx he => (hEd ▸ he) (hY hx).1
  have hInV : Y.drawing.U ∩ D ⊆ Y.drawing.V := fun x ⟨hx,hxD⟩ => by
    apply hDNormal
    exact ⟨hx,by by_contra hn; exact (hY hx).2 ⟨hxD,hn⟩⟩
  have hOutV : Y.drawing.U ∩ E ⊆ Y.drawing.V := fun x ⟨hx,hxE⟩ => by
    apply hFNormal
    exact ⟨hx,hEb' ▸ (show x ∈ discBd E from by
      by_contra hn
      exact Set.disjoint_left.mp hEIn hx ⟨hxE,hn⟩)⟩
  have hSepY : Thomas.Separates Y.drawing.toHypergraph.skeleton Y.drawing.V
      (Y.drawing.V ∩ D) (Y.drawing.V ∩ E) (point '' Z) := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact hPoint ⟨v,hZ hv⟩ ▸ (Y.iso.vertexEquiv ⟨v,hZ hv⟩).property
    intro u v hu hv p _
    have hSk := GM16.drawing_ofGraph_toGraph Y.drawing
    have hLift {J : Hypergraph S (Set S)} (hJ : J =
        Hypergraph.ofGraph Y.drawing.toGraph Y.drawing.finite_V Y.drawing.finite_edges)
        (p : J.skeleton.Walk u v) : ∃ q : GraphWalk Y.drawing.toGraph u v, q.support = p.support := by
      subst J
      exact GM16.exists_graphWalk_of_skeleton_walk Y.drawing.finite_V Y.drawing.finite_edges hu.1 p
    obtain ⟨q,hSupp⟩ := hLift hSk.symm p
    obtain ⟨y,x,hy,hx,w,hMap⟩ := exists_walk_of_drawing_walk hB Y point hPoint q
    have hTarget : y ∈ C := by
      apply hC
      rw [hy]
      by_contra hn
      exact (hY (Y.drawing.V_subset_U hu.1)).2 ⟨hu.2,hn⟩
    have hSrc : x ∈ A := by
      apply hA
      rw [hx,← hEb']
      by_contra hn
      exact Set.disjoint_left.mp hEIn (Y.drawing.V_subset_U hv.1) ⟨hv.2,hn⟩
    obtain ⟨z,hz,hzZ⟩ := hHit hSrc hTarget w.reverse
    have hz' : z ∈ w.support := by
      change z ∈ w.reverse.support at hz
      simpa only [Walk.support_reverse,List.mem_reverse] using hz
    exact ⟨point z,hSupp ▸ hMap z hz',mem_image_of_mem _ hzZ⟩
  obtain ⟨Δ,hΔ,hVΔ,hΔE,hΔZ⟩ := exists_disc_of_drawing_separator hS hSphere Y.drawing (E := E) hD hE hDis
    (Set.disjoint_left.mpr fun _ hp => (hY hp).2) hEIn hInV hOutV hSepY
  exact ⟨Δ,hΔ,hVΔ,fun z hz => by
    by_contra hn
    exact Set.disjoint_left.mp hΔE (hEd.symm ▸ hn) hz,hΔZ⟩

/-- A separating node set has an enclosing noose in a clean rendition
when the vortex is strictly inside the outer disc. -/
theorem exists_noose_of_node_separator {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    (hStrict : R.vortex ⊆ discInt R.rendition.disk) {Z : Set V}
    (hZ : Z ⊆ R.rendition.dec.nodes)
    (hHit : ∀ ⦃x y⦄, x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
      ∀ p : G.Walk x y, (twWalkVertices p ∩ Z).Nonempty) :
    ∃ Δ, IsClosedDisc Δ ∧ R.vortex ⊆ Δ ∧ Δ ⊆ R.rendition.disk ∧
      discBd Δ ∩ R.support ⊆ R.point '' Z := by
  classical
  let D := R.rendition.dec
  let F := R.rendition.disk
  have hF := R.rendition.isDisc
  have hV := D.closedDisc R.vortex R.vortex_mem
  have hVF : R.vortex ⊆ F := hStrict.trans (discInt_subset _)
  have hBd := (D.boundary_vertices R.vortex R.vortex_mem :
    discBd R.vortex ∩ R.support ⊆ range R.point)
  obtain ⟨_,B,Y,hSep,_,hBW,_,hY,hYp,hCover,hYS⟩ :=
    exists_noose_separation_with_drawing hS R hClean hV Subset.rfl hBd univ
  have hZB : Z ⊆ B.vertexSet := fun v hv =>
    hBW.symm ▸ ⟨mem_univ _, hZ hv R.vortex R.vortex_mem⟩
  have hPointV {p : S} (hp : p ∈ Y.drawing.U) (hV : p ∈ range R.point) : p ∈ Y.drawing.V := by
    obtain ⟨v,rfl⟩ := hV
    have hv : v ∈ B.vertexSet := hBW.symm ▸ ⟨mem_univ _,(hY hp).2⟩
    exact hYp ⟨v,hv⟩ ▸ (Y.iso.vertexEquiv ⟨v,hv⟩).property
  have hDNormal : Y.drawing.U ∩ discBd R.vortex ⊆ Y.drawing.V :=
    fun _ ⟨hp,hBd'⟩ => hPointV hp (hBd ⟨hBd',hYS hp⟩)
  have hFNormal : Y.drawing.U ∩ discBd F ⊆ Y.drawing.V :=
    fun _ ⟨hp,hBd'⟩ => hPointV hp (image_subset_range _ _ (R.rendition.rim_drawing ⟨hBd',hYS hp⟩))
  have hB : B ≤ Graph.ofSimpleGraph G := hSep.2.1.trans
    ((Graph.ofSimpleGraph G).induce_le (subset_univ _))
  obtain ⟨T,tT,ι,hT2,hT,hSphere,hιc,hιi⟩ := GM07.exists_sphere_chart
  let : TopologicalSpace T := tT
  let : T2Space T := hT2
  let chart := hF.some.symm
  let q (x : F) : T := ι (complexPlane.symm (chart x).val)
  let f (x : S) : T := if hx : x ∈ F then q ⟨x,hx⟩ else ι 0
  have hq (x : F) : f x = q x := dite_eq_left x.property
  have hfc : ContinuousOn f F := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hqC : Continuous q := hιc.comp (complexPlane.symm.continuous.comp
      (continuous_subtype_val.comp chart.continuous))
    exact hqC.congr (fun x => (hq x).symm)
  have hfi : InjOn f F := by
    intro x hx y hy he
    have he' : q ⟨x,hx⟩ = q ⟨y,hy⟩ := (hq ⟨x,hx⟩).symm.trans (he.trans (hq ⟨y,hy⟩))
    exact congrArg Subtype.val (chart.injective (Subtype.ext (complexPlane.symm.injective (hιi he'))))
  obtain ⟨hF',hFb⟩ := hF.image_injOn hfc hfi
  obtain ⟨hD',hDb⟩ := hV.image_injOn (hfc.mono hVF) (hfi.mono hVF)
  have hDiff {A B : Set S} (hAF : A ⊆ F) (hBF : B ⊆ F) :
      f '' (A \ B) = f '' A \ f '' B := by
    apply subset_antisymm ?_ (subset_image_sdiff _ _ _)
    rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro ⟨y,hy,he⟩
    exact hn (hfi (hBF hy) (hAF hx) he ▸ hy)
  have hDiscInt {B : Set S} (hBF : B ⊆ F) (hBd' : discBd (f '' B) = f '' discBd B) :
      discInt (f '' B) = f '' discInt B := by
    rw [discInt,hBd',← hDiff hBF ((discBd_subset _).trans hBF)]
    rfl
  have hD'F' : f '' R.vortex ⊆ discInt (f '' F) := by
    rw [hDiscInt Subset.rfl hFb]
    exact image_mono hStrict
  have hYF : Y.drawing.U ⊆ F := hY.trans sdiff_subset
  let : Nonempty S := ⟨(hF.some ⟨0,by simp [ClosedUnitDisc]⟩).val⟩
  obtain ⟨Y',hYU,hYV,hY'p,_,_,_⟩ := GM09.GraphDrawing.transportOn Y
    (hF.isCompact.of_isClosed_subset Y.drawing.isClosed_U hYF) (hfc.mono hYF) (hfi.mono hYF)
  have hPosF : range R.point ⊆ F := fun _ hp => R.rendition.drawing_le (Or.inl hp)
  let pos : V ↪ T := ⟨f ∘ R.point,fun x y he =>
    R.point.injective (hfi (hPosF (mem_range_self _)) (hPosF (mem_range_self _)) he)⟩
  have hY'F : Y'.drawing.U ⊆ (f '' F) \ discInt (f '' R.vortex) := by
    rw [hYU,hDiscInt hVF hDb,← hDiff Subset.rfl ((discInt_subset _).trans hVF)]
    exact image_mono hY
  have hNormal' {B : Set S} (hBF : B ⊆ F)
      (hBb : discBd (f '' B) = f '' discBd B)
      (hNorm : Y.drawing.U ∩ discBd B ⊆ Y.drawing.V) :
      Y'.drawing.U ∩ discBd (f '' B) ⊆ Y'.drawing.V := by
    rw [hYU,hBb,hYV,← hfi.image_inter hYF ((discBd_subset _).trans hBF)]
    exact image_mono hNorm
  have hPreBd {B : Set S} (hBF : B ⊆ F)
      (hB' : discBd (f '' B) = f '' discBd B) {v : V}
      (hv : pos v ∈ discBd (f '' B)) : R.point v ∈ discBd B := by
    obtain ⟨p,hp,he⟩ := hB' ▸ hv
    exact hfi (hBF (discBd_subset _ hp)) (hPosF (mem_range_self v)) he ▸ hp
  have hVt (v : B.vertexSet) : (Y'.iso.vertexEquiv v).val = pos v.val :=
    (hY'p v).trans (congrArg f (hYp v))
  obtain ⟨Δ',hΔ',hDΔ',hΔ'F',hBdΔ'⟩ := exists_noose_of_exterior_drawing_on_sphere
    hT hSphere hB Y' pos hVt hD' hF' hD'F' hY'F (hNormal' hVF hDb hDNormal)
    (hNormal' Subset.rfl hFb hFNormal)
    (fun v hv => R.rendition.rim.symm ▸
      (show v ∈ D.boundary F from hPreBd Subset.rfl hFb hv))
    (fun _ hv => hPreBd hVF hDb hv) hZB hHit
  obtain ⟨g,hgc,hgf⟩ := Surface.exists_inv_of_compactOn hF.isCompact hfc hfi
  have hfg {t : T} (ht : t ∈ f '' F) : f (g t) = t := by
    obtain ⟨x,hx,rfl⟩ := ht
    rw [hgf hx]
  have hgi : InjOn g (f '' F) := fun _ hx _ hy e =>
    (hfg hx).symm.trans ((congrArg f e).trans (hfg hy))
  obtain ⟨hΔ,hBb⟩ := hΔ'.image_injOn (hgc.mono hΔ'F') (hgi.mono hΔ'F')
  have hΔF : g '' Δ' ⊆ F := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hΔ'F' hy
    exact (hgf hx).symm ▸ hx
  have hVΔ : R.vortex ⊆ g '' Δ' :=
    fun p hp => ⟨f p,hDΔ' (mem_image_of_mem _ hp),hgf (hVF hp)⟩
  refine ⟨g '' Δ',hΔ,hVΔ,hΔF,?_⟩
  rintro p ⟨hp,hSup⟩
  obtain ⟨y,hy,rfl⟩ := hBb ▸ hp
  have hyD : y ∈ Δ' := discBd_subset _ hy
  have hOff : g y ∉ discInt R.vortex := fun hn =>
    (discInt_mono (fun s => (hS.2.2 s).isManifoldPoint) hV hVΔ hn).2 hp
  have hyYU : y ∈ Y'.drawing.U := by
    rw [hYU,← hfg (hΔ'F' hyD)]
    exact mem_image_of_mem _ (hCover rfl ⟨hSup,hOff⟩)
  obtain ⟨v,hv,he⟩ := hBdΔ' ⟨hy,hyYU⟩
  have he' : R.point v = g y := (hgf (hPosF (mem_range_self v))).symm.trans (congrArg g he)
  exact ⟨v,hv,he'⟩

/-- A minimum node separator can be realised exactly by a noose in the
clean closed-surface case. Its boundary order carries a linkage of that order. -/
theorem exists_minimum_separator_noose {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    (hStrict : R.vortex ⊆ discInt R.rendition.disk) :
    ∃ Δ : Set S, IsClosedDisc Δ ∧ R.vortex ⊆ Δ ∧ Δ ⊆ R.rendition.disk ∧
      discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes ∧
      (∀ ⦃x y⦄, x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
        ∀ p : G.Walk x y, (twWalkVertices p ∩ R.rendition.dec.boundary Δ).Nonempty) ∧
      Nonempty (TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) (R.rendition.dec.boundary Δ).ncard) := by
  classical
  let D := R.rendition.dec
  obtain ⟨X,hX,hHit,⟨L⟩⟩ := exists_minimum_node_separator_linkage hS R
  obtain ⟨Δ,hΔ,hV,hSub,hBd⟩ := exists_noose_of_node_separator hS R hClean hStrict hX hHit
  have hNoose : discBd Δ ∩ R.support ⊆ R.point '' D.nodes := hBd.trans (image_mono hX)
  have hCuts {a b : V} (ha : a ∈ Ω.bar) (hb : b ∈ D.boundary R.vortex) (p : G.Walk a b) :
      (twWalkVertices p ∩ D.boundary Δ).Nonempty :=
    noose_meets_rim_vortex_walk hS R hΔ hSub hV hNoose ha hb p
  choose f hf using fun i => hCuts (L.first_mem i) (L.last_mem i) (L.path i)
  have hInj : Function.Injective f := by
    intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (L.disjoint hn) (hf i).1 (h.symm ▸ (hf j).1)
  have hCard := ncard_le_ncard (show range f ⊆ D.boundary Δ from range_subset_iff.mpr fun i => (hf i).2)
  rw [ncard_range_of_injective hInj,Nat.card_fin] at hCard
  have hBdX : D.boundary Δ ⊆ X := by
    intro v hv
    obtain ⟨u,hu,he⟩ := hBd ⟨hv,Or.inl (mem_range_self _)⟩
    exact R.point.injective he ▸ hu
  have hEq : D.boundary Δ = X := Set.eq_of_subset_of_ncard_le hBdX hCard
  exact ⟨Δ,hΔ,hV,hSub,hNoose,@hCuts, hEq.symm ▸ ⟨L⟩⟩

end Paper2.ExtTW2022
