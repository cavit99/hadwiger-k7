module

public import Paper2.Surfaces.TWPatchDrawing
public import Paper2.Surfaces.TWCropTightness
import Paper2.Surfaces.DrawingRelabel
import GraphMinor.GM09.Restriction
import GraphMinor.GM09.Basic

/-! Restore the original labels and the prescribed rim geometry after
a local vortex cut. -/

public section

namespace Paper2.Surfaces

open GraphMinor GM09 Surface Set Function SimpleGraph

private theorem clockwise3_of_subtype {V : Type} {U : Set V}
    {Ω₀ : CyclicPerm U} {Ω' : CyclicPerm V}
    (hBar : Ω₀.bar = Subtype.val ⁻¹' Ω'.bar)
    (hFun : ∀ x ∈ Ω₀.bar, (Ω₀ x).val = Ω' x.val)
    {a b c : U} (h : Ω₀.IsClockwise3 a b c) :
    Ω'.IsClockwise3 a.val b.val c.val := by
  have hIter (x : U) (hx : x ∈ Ω₀.bar) (k : ℕ) :
      ((Ω₀.toFun^[k]) x).val = (Ω'.toFun^[k]) x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        hFun _ (Ω₀.iterate_mem k hx)]
      exact congrArg Ω'.toFun ih
  have hFirst {X : Set U} {x y : U} (hx : x ∈ Ω₀.bar)
      (hxy : Ω₀.FirstHitIn X x y) :
      Ω'.FirstHitIn (Subtype.val '' X) x.val y.val := by
    obtain ⟨k,hk,hEnd,hY,hLess⟩ := hxy
    refine ⟨k,hk,(hIter x hx k).symm.trans (congrArg Subtype.val hEnd),
      mem_image_of_mem _ hY,?_⟩
    rintro j hj hjk ⟨z,hz,he⟩
    exact hLess j hj hjk (Subtype.val_injective (he.trans (hIter x hx j).symm) ▸ hz)
  obtain ⟨hab,hac,hbc,ha,hb,hc,h₁,h₂,h₃⟩ := (Ω₀.isClockwise3_iff).mp h
  have hImage : Subtype.val '' ({a,b,c} : Set U) = ({a.val,b.val,c.val} : Set V) := by
    rw [image_insert_eq,image_insert_eq,image_singleton]
  exact (Ω'.isClockwise3_iff).mpr
    ⟨Subtype.val_injective.ne hab,Subtype.val_injective.ne hac,Subtype.val_injective.ne hbc,
      hBar.subset ha,hBar.subset hb,hBar.subset hc,hImage ▸ hFirst ha h₁,
      hImage ▸ hFirst hb h₂,hImage ▸ hFirst hc h₃⟩

/-- The vortex-free shore gives a drawing on the original node labels.
Its surviving rim vertices stay at the prescribed points. -/
theorem TWVortexFreeSide.exists_fitted_cut {V : Type} [Finite V]
    {s : SurfaceKind} [T2Space s.Space] (hS : IsClosedSurface s.Space)
    {G : SimpleGraph V} (F : G.Subgraph) {Ω : CyclicPerm F.verts} {k : ℕ}
    (h : TWVortexFreeSide s.Space F.coe Ω k) {Δ : Set s.Space} (hΔ : IsClosedDisc Δ)
    (point : F.verts → s.Space) (hInject : InjOn point Ω.bar)
    (hOrder : GM14.IsNaturalOrderFrom point Ω (discBd Δ)) :
    ∃ (C : LocalVortexCut G) (P : SimpleDrawing s (F.induce C.nodes).coe),
      C.inside = F ∧ C.rim = Subtype.val '' Ω.bar ∧
      (C.keep ∩ C.drop).ncard ≤ k ∧ Nonempty (VortexEdgePartition.SmallCellCover C) ∧
      (∀ v, (P.vertex v).val ∈ Δ) ∧
      (∀ v, (P.vertex v).val ∈ discBd Δ ↔ v.val ∈ C.rim) ∧
      (∀ (v : (F.induce C.nodes).verts) (x : F.verts), v.val = x.val → x ∈ Ω.bar →
        (P.vertex v).val = point x) ∧
      ∀ e, (P.edge e).val ⊆ Δ \ discBd Δ := by
  obtain ⟨A,B,Ω',Ω₀,D,C,hOrd,hBar,hFun,hSmall,hInside,hRim,_,_,hNodes,hSize,hCover⟩ :=
    TWVortexFreeSide.local_cut hS F h
  have hSubset : Ω'.bar ⊆ Ω.bar := hOrd.bar_subset
  have hOrder₀ : GM14.IsNaturalOrderFrom (point ∘ Subtype.val) Ω₀ (discBd Δ) := by
    obtain ⟨hCirc,φ,hMem,hClock⟩ := hOrder
    refine ⟨hCirc,φ,fun x hx => hMem x.val (hSubset (hBar.subset hx)),?_⟩
    intro a b c hCW
    have hcw' := clockwise3_of_subtype hBar hFun hCW
    exact hClock a.val b.val c.val ((hOrd.isClockwise3_iff).mp hcw').2.2.2
  have hInj₀ : InjOn (point ∘ Subtype.val) Ω₀.bar := by
    intro x hx y hy he
    exact Subtype.ext (hInject (hSubset (hBar.subset hx)) (hSubset (hBar.subset hy)) he)
  obtain ⟨Q,hQpos,hQbd,hQrim,hQedges⟩ :=
    D.exists_fitted_node_drawing hS hS hSmall hΔ (point ∘ Subtype.val) hInj₀ hOrder₀
  let lab (x : D.dec.nodes) : (F.induce C.nodes).verts :=
    ⟨x.val.val.val,hNodes.symm.subset ⟨x.val,x.property,rfl⟩⟩
  have hLab : Bijective lab := by
    refine ⟨fun x y e => ?_,?_⟩
    · exact Subtype.ext (Subtype.ext (Subtype.ext
        (congrArg (fun v : (F.induce C.nodes).verts => v.val) e)))
    · intro x
      obtain ⟨y,hy,he⟩ := hNodes.subset x.property
      exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  let iso : (F.coe.induce (A \ B)).induce D.dec.nodes ≃g (F.induce C.nodes).coe :=
    { toEquiv := Equiv.ofBijective lab hLab
      map_rel_iff' := by
        intro x y
        exact ⟨fun h => h.2.2,fun h => ⟨(lab x).property,(lab y).property,h⟩⟩ }
  let P := Q.relabel iso.symm
  refine ⟨C,P,hInside,hRim,hSize,hCover,?_,?_,?_,?_⟩
  · intro x
    exact hQpos (iso.symm x)
  · intro x
    obtain ⟨y,rfl⟩ := iso.surjective x
    change (Q.vertex (iso.symm (iso y))).val ∈ discBd Δ ↔ (lab y).val ∈ C.rim
    rw [iso.symm_apply_apply,hQbd y,hBar,hOrd.1,hRim]
    change y.val.val ∈ Ω.bar ∩ (A \ B) ↔ y.val.val.val ∈ Subtype.val '' Ω.bar
    exact ⟨fun hy => mem_image_of_mem _ hy.1,fun ⟨z,hz,he⟩ =>
      ⟨Subtype.val_injective he ▸ hz,y.val.property⟩⟩
  · intro v x he hx
    obtain ⟨y,rfl⟩ := iso.surjective v
    have he' : y.val.val = x := Subtype.val_injective he
    have hY : y.val ∈ Ω₀.bar := by
      rw [hBar,hOrd.1]
      exact ⟨he'.symm ▸ hx,y.val.property⟩
    change (Q.vertex (iso.symm (iso y))).val = point x
    rw [iso.symm_apply_apply, hQrim y hY]
    exact congrArg point he'
  · intro e
    exact hQedges (iso.symm.mapEdgeSet e)

/-- Apply vortex removal in the cropped graph, then draw the retained
nodes in the original disc. The inside graph uses the crop's edges and
the rim uses the ambient labels. -/
theorem TWLemma31.exists_fitted_crop_cut (h31 : TWLemma31) (ext : SurfaceExternalInputs) :
    ∃ c : ℕ, 0 < c ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V} {s : SurfaceKind}
      [T2Space s.Space] {hS : IsClosedSurface s.Space} {D : TWDecomposition s.Space G}
      {n θ : ℕ} (L : TWCroppedNest hS D n),
      ¬ HasK7Minor G → 18 ≤ θ → 12 * 18 ^ 2 + c ≤ n → L.cylindrical.IsTight θ →
      L.cylindrical.rendition.dec.VortexDepthAtMost L.cylindrical.vortex θ →
      ∃ (C : LocalVortexCut G) (P : SimpleDrawing s ((D.cropGraph L.disk).induce C.nodes).coe),
        C.inside = D.cropGraph L.disk ∧ C.rim = D.boundary L.disk ∧
        (C.keep ∩ C.drop).ncard ≤ 12 * θ * 17 ∧
        Nonempty (VortexEdgePartition.SmallCellCover C) ∧
        (∀ v, (P.vertex v).val ∈ L.disk) ∧
        (∀ v, (P.vertex v).val ∈ discBd L.disk ↔ v.val ∈ C.rim) ∧
        (∀ v, v.val ∈ C.rim → (P.vertex v).val = D.drawing.point v.val) ∧
        ∀ e, (P.edge e).val ⊆ discInt L.disk := by
  obtain ⟨c,hc,hCut⟩ := h31.exists_vortexFreeSide ext
  refine ⟨c,hc,?_⟩
  intro V _ G s _ hS D n θ L hFree hθ hn hTight hDepth
  let F := D.cropGraph L.disk
  have hSide := hCut F L.cylindrical L.nest hFree hθ hn L.rim hTight hDepth
  have hPoint (x : F.verts) : L.cylindrical.point x = D.drawing.point x.val := by
    unfold TWCylindricalRendition.point
    rw [L.decomposition]
    rfl
  have hRim (x : F.verts) : x ∈ L.order.bar ↔ x.val ∈ D.boundary L.disk := by
    rw [L.cylindrical.rendition.rim,L.outer,L.decomposition]
    rfl
  have hImage : Subtype.val '' L.order.bar = D.boundary L.disk := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (hRim v).mp hv
    · intro hx
      let v : F.verts := ⟨x,discBd_subset L.disk hx⟩
      exact ⟨v,(hRim v).mpr hx,rfl⟩
  have hOrder : GM14.IsNaturalOrderFrom L.cylindrical.point L.order (discBd L.disk) :=
    congrArg discBd L.outer ▸ L.cylindrical.rendition.order
  obtain ⟨C,P,hInside,hB,hSize,hCover,hV,hBd,hRimP,hE⟩ :=
    hSide.exists_fitted_cut hS F L.closed L.cylindrical.point
      L.cylindrical.point.injective.injOn hOrder
  refine ⟨C,P,hInside,hB.trans hImage,hSize,hCover,hV,hBd,?_,hE⟩
  intro v hv
  obtain ⟨x,hx,he⟩ := hB ▸ hv
  exact (hRimP v x he.symm hx).trans ((hPoint x).trans (congrArg D.drawing.point he))

end Paper2.Surfaces
