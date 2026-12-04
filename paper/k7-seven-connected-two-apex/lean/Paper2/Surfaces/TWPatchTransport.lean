module

public import Paper2.Surfaces.TWLiteralAssembly
public import Paper2.Surfaces.TWLiteralOwnership
public import Paper2.Surfaces.DrawingRelabel
import Paper2.ExtTW2022.KillingVortexDrawn
import Paper2.Surfaces.VortexCellDrawing

/-! Return a fitted collar patch to the labels of the ambient drawing. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Function

/-- A fitted patch in an ambient crossing drawing, with its edges
assigned by the original literal arcs. -/
structure LiteralFittedCrop {s : SurfaceKind} {V : Type} {G : SimpleGraph V}
    (D : TWCrossingDrawing s.Space G) (disk : Set s.Space) (k : ℕ) where
  cut : LocalVortexCut G
  inside_eq : cut.inside = D.regionGraph disk
  rim_eq : cut.rim = D.point ⁻¹' discBd disk
  order_bound : (cut.keep ∩ cut.drop).ncard ≤ k
  cells : VortexEdgePartition.SmallCellCover cut
  drawing : SimpleDrawing s (cut.inside.induce cut.nodes).coe
  in_disk : ∀ x, (drawing.vertex x).val ∈ disk
  on_rim : ∀ x, (drawing.vertex x).val ∈ discBd disk ↔ x.val ∈ cut.rim
  rim_position : ∀ x, x.val ∈ cut.rim → (drawing.vertex x).val = D.point x.val
  edges_inside : ∀ e, (drawing.edge e).val ⊆ discInt disk

/-- Transport a fitted patch through a graph embedding that preserves
the edge-owned crop and its rim positions. The cut, cell cover and
drawing use the original ambient vertex and edge labels. -/
noncomputable def FittedVortexCrop.map {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V}
    {s : SurfaceKind} [T2Space s.Space] {D : TWDecomposition s.Space H}
    {E : TWCrossingDrawing s.Space G} {Γ : Set s.Space} {k : ℕ}
    (P : FittedVortexCrop D Γ k) (f : H →g G) (hf : Injective f)
    (hInside : (D.cropGraph Γ).map f = E.regionGraph Γ)
    (hRim : f '' D.boundary Γ = E.point ⁻¹' discBd Γ)
    (hPoint : ∀ x ∈ D.boundary Γ, E.point (f x) = D.drawing.point x) :
    LiteralFittedCrop E Γ k := by
  let C := P.cut
  have hAdj (J : H.Subgraph) {x y : U} : (J.map f).Adj (f x) (f y) ↔ J.Adj x y := by
    constructor
    · rintro ⟨a,b,hab,ha,hb⟩
      exact (hf ha) ▸ (hf hb) ▸ hab
    · exact fun h => ⟨x,y,h,rfl,rfl⟩
  let C' : LocalVortexCut G := {
    inside := C.inside.map f
    rim := f '' C.rim
    keep := f '' C.keep
    drop := f '' C.drop
    shores := by
      change f '' C.keep ∪ f '' C.drop = f '' C.inside.verts
      rw [← image_union,C.shores]
    rim_keep := image_mono C.rim_keep
    separated := by
      intro x y hx hy hxy
      change x ∈ f '' C.keep \ f '' C.drop at hx
      change y ∈ f '' C.drop \ f '' C.keep at hy
      rw [← image_sdiff hf] at hx hy
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact C.separated ha hb ((hAdj C.inside).mp hxy)
    nodes := f '' C.nodes
    nodes_keep := by rw [← image_sdiff hf]; exact image_mono C.nodes_keep
    rim_nodes := by rw [← image_sdiff hf]; exact image_mono C.rim_nodes }
  let cover : VortexEdgePartition.SmallCellCover C' := {
    Index := P.cells.Index
    cell i := (P.cells.cell i).map f
    edges := by
      intro x y hx hy hxy
      change x ∈ f '' C.keep \ f '' C.drop at hx
      change y ∈ f '' C.keep \ f '' C.drop at hy
      rw [← image_sdiff hf] at hx hy
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      obtain ⟨j,hj⟩ := P.cells.edges ha hb ((hAdj C.inside).mp hxy)
      exact ⟨j,(hAdj (P.cells.cell j)).mpr hj⟩
    shared := by
      intro j l hjl x hx
      change x ∈ (f '' (P.cells.cell j).verts) ∩ (f '' (P.cells.cell l).verts) at hx
      rw [← image_inter hf] at hx
      obtain ⟨v,hv,rfl⟩ := hx
      exact mem_image_of_mem f (P.cells.shared hjl hv)
    node_bound := by
      intro j
      change ((f '' C.nodes) ∩ (f '' (P.cells.cell j).verts)).ncard ≤ 3
      rw [← image_inter hf,ncard_image_of_injective _ hf]
      exact P.cells.node_bound j }
  let lab : (C.inside.induce C.nodes).verts → (C'.inside.induce C'.nodes).verts :=
    fun x => ⟨f x.val,mem_image_of_mem f x.property⟩
  have hLab : Bijective lab := by
    refine ⟨fun x y h => Subtype.ext (hf (congrArg Subtype.val h)),?_⟩
    intro x
    obtain ⟨y,hy,he⟩ := x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  let iso : (C.inside.induce C.nodes).coe ≃g (C'.inside.induce C'.nodes).coe := {
    toEquiv := Equiv.ofBijective lab hLab
    map_rel_iff' := by
      intro x y
      exact ⟨fun h => ⟨x.property,y.property,(hAdj C.inside).mp h.2.2⟩,
        fun h => ⟨(lab x).property,(lab y).property,(hAdj C.inside).mpr h.2.2⟩⟩ }
  have hRimLab (x : (C.inside.induce C.nodes).verts) : f x.val ∈ C'.rim ↔ x.val ∈ C.rim := by
    exact ⟨fun ⟨y,hy,he⟩ => hf he ▸ hy,fun h => mem_image_of_mem f h⟩
  exact {
    cut := C'
    inside_eq := by
      change C.inside.map f = E.regionGraph Γ
      rw [show C.inside = D.cropGraph Γ from P.inside_eq,hInside]
    rim_eq := by
      change f '' C.rim = E.point ⁻¹' discBd Γ
      rw [show C.rim = D.boundary Γ from P.rim_eq,hRim]
    order_bound := by
      change ((f '' C.keep) ∩ (f '' C.drop)).ncard ≤ k
      rw [← image_inter hf,ncard_image_of_injective _ hf]
      exact P.order_bound
    cells := cover
    drawing := P.drawing.relabel iso.symm
    in_disk := fun x => P.in_disk (iso.symm x)
    on_rim := by
      intro x
      obtain ⟨y,rfl⟩ := iso.surjective x
      change (P.drawing.vertex (iso.symm (iso y))).val ∈ _ ↔ f y.val ∈ C'.rim
      rw [iso.symm_apply_apply,P.on_rim y,hRimLab y]
    rim_position := by
      intro x hx
      obtain ⟨y,rfl⟩ := iso.surjective x
      have hy := (hRimLab y).mp hx
      have hy' : y.val ∈ D.boundary Γ := by
        rw [← P.rim_eq]
        exact hy
      change (P.drawing.vertex (iso.symm (iso y))).val = E.point (f y.val)
      rw [iso.symm_apply_apply]
      exact (P.rim_position y hy).trans (hPoint y.val hy').symm
    edges_inside := fun e => P.edges_inside (iso.symm.mapEdgeSet e) }

/-- Keep the boundary vertices of a small society at their original
positions and draw its boundary edges inside the disc. The entire crop
is one cell of the cover, including its omitted interior vertices. -/
theorem TWCrossingDrawing.exists_shallow_patch {V : Type} [Finite V]
    {s : SurfaceKind} [T2Space s.Space] {G : SimpleGraph V}
    (D : TWCrossingDrawing s.Space G) {Γ : Set s.Space} (hΓ : IsClosedDisc Γ)
    (hSmall : (D.point ⁻¹' discBd Γ).ncard ≤ 3) {k : ℕ} :
    ∃ P : LiteralFittedCrop D Γ k, P.cut.drop = ∅ := by
  let F := D.regionGraph Γ
  let B := D.point ⁻¹' discBd Γ
  have hRim : B ⊆ F.verts := fun _ h => discBd_subset Γ h
  let C : LocalVortexCut G := {
    inside := F
    rim := B
    keep := F.verts
    drop := ∅
    shores := union_empty _
    rim_keep := hRim
    separated := by
      intro _ _ _ h _
      exact h.1.elim
    nodes := B
    nodes_keep := fun _ h => ⟨hRim h,notMem_empty _⟩
    rim_nodes := sdiff_subset }
  let cover : VortexEdgePartition.SmallCellCover C := {
    Index := Unit
    cell := fun _ => F
    edges := by
      intro _ _ _ _ h
      exact ⟨(),h⟩
    shared := by
      intro _ _ h _ _
      exact (h (Subsingleton.elim _ _)).elim
    node_bound := fun _ => (ncard_le_ncard inter_subset_left).trans hSmall }
  let H := (F.induce B).coe
  let point : B ↪ s.Space := ⟨D.point ∘ Subtype.val,
    D.point.injective.comp Subtype.val_injective⟩
  have hEnds (e : H.edgeSet) : ∃ x y : B, e.val = s(x,y) ∧ x ≠ y := by
    obtain ⟨⟨x,y⟩,he⟩ := Sym2.mk_surjective e.val
    have he' : s(x,y) = e.val := he
    exact ⟨x,y,he'.symm,(H.mem_edgeSet.mp (he'.symm ▸ e.property)).ne⟩
  choose first last hLabel hNe using hEnds
  have hInc (x : B) (e : H.edgeSet) : x ∈ e.val ↔ x = first e ∨ x = last e := by
    rw [hLabel e]
    exact Sym2.mem_iff
  have hCard : Nat.card B ≤ 3 := by rwa [Nat.card_coe_set_eq]
  obtain ⟨drawing,hPoints,hEdges⟩ :=
    exists_small_vortex_cell_drawing (s := s) point hΓ (by rintro _ ⟨x,rfl⟩; exact x.property)
      hCard first last hNe hInc
  refine ⟨{
    cut := C
    inside_eq := rfl
    rim_eq := rfl
    order_bound := by simp [C]
    cells := cover
    drawing := drawing
    in_disk := ?_
    on_rim := ?_
    rim_position := fun x _ => hPoints x
    edges_inside := hEdges },rfl⟩
  · intro x
    exact discBd_subset Γ ((hPoints x).symm ▸ x.property)
  · intro x
    exact ⟨fun _ => x.property,fun _ => (hPoints x).symm ▸ x.property⟩

/-- Return a fitted crop of a refitted collar to its literal ambient
arcs. Society edges are contained in the surrounded cell and the
ownership test for every collar edge is invariant under refitting. -/
noncomputable def TWVortexCollar.Refitted.map_fitted_patch
    {V : Type} {s : SurfaceKind} [T2Space s.Space] {G : SimpleGraph V}
    {D : TWCrossingDrawing s.Space G} {Γ : Set s.Space}
    {B : TWVortexCollar s.Space (D.regionGraph Γ).verts (D.regionGraph Γ).coe}
    {cycleDisk : B.Edge → Option (Set s.Space)} (F : B.Refitted cycleDisk)
    (hS : IsClosedSurface s.Space) (C : B.LiteralCycle)
    (hChoice : ∀ i, cycleDisk (C.edgeAt i) = some C.disk)
    (hDisk : B.disk = Γ) (hPoint : ∀ x, B.point x = D.point x.val)
    (hLine : ∀ e : B.Edge, B.line e = D.line ((D.regionGraph Γ).hom.mapEdgeSet e.val))
    (hSoc : ∀ e : (D.regionGraph Γ).coe.edgeSet, e.val ∈ B.society.edgeSet →
      D.line ((D.regionGraph Γ).hom.mapEdgeSet e) ⊆ B.vortex)
    {k : ℕ} (P : FittedVortexCrop F.cylindrical.rendition.dec C.disk k) :
    LiteralFittedCrop D C.disk k := by
  let J := D.regionGraph Γ
  let A := F.cylindrical.rendition.dec
  have hCΓ : C.disk ⊆ Γ :=
    Eq.mp (congrArg (fun Δ : Set s.Space => C.disk ⊆ Δ) hDisk) C.disk_le
  have hAPoint (x : J.verts) : A.drawing.point x = D.point x.val := by
    change F.cylindrical.rendition.dec.drawing.point x = D.point x.val
    rw [F.point_eq,hPoint]
  have hEdge (e : J.coe.edgeSet) : e.val ∈ (A.cropGraph C.disk).edgeSet ↔
      D.line (J.hom.mapEdgeSet e) ⊆ C.disk := by
    by_cases he : e.val ∈ B.society.edgeSet
    · have hLocal : A.drawing.line e ⊆ B.vortex := by
        obtain ⟨⟨x,y⟩,hxy⟩ := e
        have h : (A.cellSubgraph B.vortex).Adj x y := by
          change (F.cylindrical.rendition.dec.cellSubgraph B.vortex).Adj x y
          rw [F.society_eq]
          exact he
        obtain ⟨f,hf,hEq⟩ := h
        exact (show f = (⟨s(x,y),hxy⟩ : J.coe.edgeSet) from Subtype.ext hEq) ▸ hf
      have hMem : e.val ∈ (A.cropGraph C.disk).edgeSet := by
        obtain ⟨⟨x,y⟩,hxy⟩ := e
        exact Subgraph.mem_edgeSet.mpr ⟨⟨s(x,y),hxy⟩,hLocal.trans C.surrounds,rfl⟩
      exact iff_of_true hMem ((hSoc e he).trans C.surrounds)
    · let f : B.Edge := ⟨e,he⟩
      have hMatch := F.cropEdge_iff_literal hS C hChoice f
      rw [hLine f] at hMatch
      exact hMatch
  have hInside : (A.cropGraph C.disk).map J.hom = D.regionGraph C.disk := by
    refine Subgraph.ext (Set.ext fun x => ?_) ?_
    · constructor
      · rintro ⟨y,hy,rfl⟩
        change D.point y.val ∈ C.disk
        rw [← hAPoint y]
        exact hy
      · intro hx
        let y : J.verts := ⟨x,hCΓ hx⟩
        have hy : y ∈ (A.cropGraph C.disk).verts := by
          change A.drawing.point y ∈ C.disk
          rwa [hAPoint y]
        exact ⟨y,hy,rfl⟩
    · funext x y
      apply propext
      constructor
      · rintro ⟨u,v,huv,rfl,rfl⟩
        let e : J.coe.edgeSet := ⟨s(u,v),(A.cropGraph C.disk).adj_sub huv⟩
        exact ⟨J.hom.mapEdgeSet e,(hEdge e).mp (Subgraph.mem_edgeSet.mpr huv),rfl⟩
      · rintro ⟨e,he,hEq⟩
        have hJ : e.val ∈ J.edgeSet := (D.regionGraph_edge_iff Γ e).mpr (he.trans hCΓ)
        let a : J.verts := ⟨x,hCΓ (he (D.ends e hEq).left_mem)⟩
        let b : J.verts := ⟨y,hCΓ (he (D.ends e hEq).right_mem)⟩
        let f : J.coe.edgeSet := ⟨s(a,b),Subgraph.mem_edgeSet.mp (hEq ▸ hJ)⟩
        have hMap : J.hom.mapEdgeSet f = e := Subtype.ext hEq.symm
        have hOwn : f.val ∈ (A.cropGraph C.disk).edgeSet := (hEdge f).mpr (hMap.symm ▸ he)
        exact ⟨a,b,Subgraph.mem_edgeSet.mp hOwn,rfl,rfl⟩
  have hRim : J.hom '' A.boundary C.disk = D.point ⁻¹' discBd C.disk := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change D.point y.val ∈ discBd C.disk
      rw [← hAPoint y]
      exact hy
    · intro hx
      let y : J.verts := ⟨x,hCΓ (discBd_subset _ hx)⟩
      have hy : A.drawing.point y ∈ discBd C.disk := by rwa [hAPoint y]
      exact ⟨y,hy,rfl⟩
  exact P.map (E := D) J.hom Subtype.val_injective hInside hRim (fun x _ => (hAPoint x).symm)

/-- Remove the vortex from a minimal literal crop using the drawn TW
lemmas at order 18, and return the fitted patch to the ambient labels. -/
theorem TWVortexCollar.exists_literal_deep_patch (ext : SurfaceExternalInputs) :
    ∃ c > 0, ∀ {V : Type} [Finite V] {s : SurfaceKind} [T2Space s.Space]
      {G : SimpleGraph V} {D : TWCrossingDrawing s.Space G} {Γ : Set s.Space}
      (B : TWVortexCollar s.Space (D.regionGraph Γ).verts (D.regionGraph Γ).coe),
      IsClosedSurface s.Space → B.disk = Γ →
      (∀ x, B.point x = D.point x.val) →
      (∀ e : B.Edge, B.line e = D.line ((D.regionGraph Γ).hom.mapEdgeSet e.val)) →
      (∀ e : (D.regionGraph Γ).coe.edgeSet, e.val ∈ B.society.edgeSet →
        D.line ((D.regionGraph Γ).hom.mapEdgeSet e) ⊆ B.vortex) →
      ∀ {n θ : ℕ}, ¬ HasK7Minor G → 18 ≤ θ → 12 * 18 ^ 2 + c ≤ n + 1 → n + 1 ≤ θ / 2 →
      B.DepthAtMost θ → Nonempty (B.LiteralNest (n + 1)) →
      ∃ C : B.LiteralCycle, Nonempty (LiteralFittedCrop D C.disk (12 * θ * 17)) := by
  obtain ⟨c,hc,hRemove⟩ :=
    ExtTW2022.tw_killing_vortex_of_minimal_nest_at_fixed_order 18 (by decide)
  refine ⟨c,hc,?_⟩
  intro V _ s _ G D Γ B hS hDisk hPoint hLine hSoc n θ hFree hθ hn hnθ hDepth hNest
  obtain ⟨N,F,L,hLast,hClean,hFinite,hDepth',hMin⟩ := B.exists_minimal_crop hS hDepth hNest
  let crop := F.cylindrical.rendition.dec.cropGraph L.disk
  have hSide : TWVortexFreeSide s.Space crop.coe L.order (12 * θ * 17) := by
    rcases hRemove hS L.cylindrical hClean hFinite L.nest L.rim hθ hn hnθ hDepth' hMin with
      hSide | hGrid
    · exact hSide
    · let incl := (D.regionGraph Γ).hom.comp crop.hom
      have hMinor : IsMinor crop.coe G :=
        ⟨MinorModel.ofHom incl (Subtype.val_injective.comp Subtype.val_injective)⟩
      exact (hFree (ext.TW2022_K7.trans (hGrid.trans hMinor))).elim
  obtain ⟨P⟩ := L.exists_fitted_patch hSide
  let C := N.cycle (Fin.last n)
  have fit : FittedVortexCrop F.cylindrical.rendition.dec C.disk (12 * θ * 17) := by
    change FittedVortexCrop F.cylindrical.rendition.dec (N.cycle (Fin.last n)).disk (12 * θ * 17)
    rwa [← hLast]
  have hChoice (i : Fin C.walk.length) : N.cycleDisk (C.edgeAt i) = some C.disk :=
    N.cycleDisk_eq (Fin.last n) (C.edgeAt i) (C.edgeAt_mem i)
  exact ⟨C,⟨F.map_fitted_patch hS C hChoice hDisk hPoint hLine hSoc fit⟩⟩

end Paper2.Surfaces
