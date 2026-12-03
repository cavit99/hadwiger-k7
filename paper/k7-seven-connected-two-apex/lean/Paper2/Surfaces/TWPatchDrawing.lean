module

public import Paper2.Surfaces.TWVortexFreeSide
public import Paper2.Surfaces.VortexCellDrawing
import GraphMinor.GM16.ProperDiscTransport
import GraphMinor.GM14.DiscSlope
import GraphMinor.Surface.EdgeLens

/-! Place the graph induced on the nodes of a vortex-free rendition in
a prescribed surgery disc, matching the surviving rim labels. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Function Topology

/-- A vortex-free disc rendition gives a crossing-free drawing of its
node graph in any closed disc with the same order of surviving rim labels.
All edge interiors stay within the open disc. -/
theorem TWDiscRendition.exists_fitted_node_drawing
    {X V : Type} [TopologicalSpace X] [T2Space X] [Finite V]
    {s : SurfaceKind} [T2Space s.Space]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V}
    (D : TWDiscRendition X G Ω)
    (hX : IsClosedSurface X) (hS : IsClosedSurface s.Space)
    (hSmall : ∀ Δ ∈ D.dec.cells, ¬ D.dec.IsVortex Δ)
    {B : Set s.Space} (hB : IsClosedDisc B)
    (position : V → s.Space) (hInj : InjOn position Ω.bar)
    (hOrder : GM14.IsNaturalOrderFrom position Ω (discBd B)) :
    ∃ F : SimpleDrawing s (G.induce D.dec.nodes),
      (∀ v, (F.vertex v).val ∈ B) ∧
      (∀ v, (F.vertex v).val ∈ discBd B ↔ v.val ∈ Ω.bar) ∧
      (∀ v, v.val ∈ Ω.bar → (F.vertex v).val = position v.val) ∧
      ∀ e, (F.edge e).val ⊆ B \ discBd B := by
  obtain ⟨_,φ,hφ⟩ := D.order
  obtain ⟨_,ψ,hψ⟩ := hOrder
  obtain ⟨rim,hRim⟩ := GM16.exists_bd_homeo_of_agreesWithOArcHomeo hφ hψ
    D.dec.drawing.point.injective.injOn hInj
  obtain ⟨f,g,hf,hg,hfc,_,hfg,_,hBd⟩ :=
    GM16.exists_disc_extension_of_bd_homeo D.isDisc hB rim
  have hV (v : V) : D.dec.drawing.point v ∈ D.disk :=
    D.drawing_le (Or.inl (mem_range_self v))
  have hMapBd : f '' discBd D.disk = discBd B := by
    apply subset_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (hBd ⟨x,hx⟩).symm ▸ (rim ⟨x,hx⟩).property
    · intro y hy
      obtain ⟨x,hx⟩ := rim.surjective ⟨y,hy⟩
      exact ⟨x.val,x.property,(hBd x).trans (congrArg Subtype.val hx)⟩
  let q : D.dec.nodes ↪ s.Space :=
    ⟨fun x => f (D.dec.drawing.point x.val),fun x y h => Subtype.ext
      (D.dec.drawing.point.injective (hfg.injOn (hV x.val) (hV y.val) h))⟩
  let cell (i : D.dec.cells) : Set s.Space := f '' i.val
  have hCell (i : D.dec.cells) :
      IsClosedDisc (cell i) ∧ discBd (cell i) = f '' discBd i.val :=
    (D.dec.closedDisc i.val i.property).image_injOn (hfc.mono (D.cells_le _ i.property))
      (hfg.injOn.mono (D.cells_le _ i.property))
  have hInterior (i : D.dec.cells) : cell i \ discBd (cell i) = f '' discInt i.val := by
    rw [(hCell i).2]
    apply subset_antisymm
    · rintro y ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,⟨hx,fun hb => hn ⟨x,hb,rfl⟩⟩,rfl⟩
    · rintro y ⟨x,hx,rfl⟩
      refine ⟨⟨x,hx.1,rfl⟩,?_⟩
      rintro ⟨z,hz,he⟩
      exact hx.2 ((hfg.injOn (D.cells_le _ i.property (Surface.discBd_subset _ hz))
        (D.cells_le _ i.property hx.1) he) ▸ hz)
  have hDis : Pairwise fun i j : D.dec.cells =>
      Disjoint (cell i \ discBd (cell i)) (cell j \ discBd (cell j)) := by
    intro i j hn
    rw [hInterior,hInterior]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hEq := hfg.injOn (D.cells_le _ j.property hy.1) (D.cells_le _ i.property hx.1) he
    exact disjoint_left.mp
      (D.dec.disjoint_interiors i.property j.property (fun he => hn (Subtype.ext he))) hx (hEq ▸ hy)
  let nodes (i : D.dec.cells) : Set D.dec.nodes := Subtype.val ⁻¹' D.dec.boundary i.val
  have hNodes (i : D.dec.cells) : (nodes i).ncard ≤ 3 := by
    have hImage : Subtype.val '' nodes i ⊆ D.dec.boundary i.val := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx
    have hCard := (ncard_le_ncard hImage :
      (Subtype.val '' nodes i).ncard ≤ (D.dec.boundary i.val).ncard)
    rw [ncard_image_of_injective _ Subtype.val_injective] at hCard
    exact hCard.trans (Nat.le_of_lt_succ (Nat.lt_of_not_ge (hSmall _ i.property)))
  have hNodeBd (i : D.dec.cells) (v : D.dec.nodes) (hv : v ∈ nodes i) :
      q v ∈ discBd (cell i) :=
    (hCell i).2.symm.subset (mem_image_of_mem f hv)
  have hNodesOff (i : D.dec.cells) (v : D.dec.nodes) : q v ∉ cell i \ discBd (cell i) := by
    rw [hInterior]
    rintro ⟨x,hx,he⟩
    have hEq := hfg.injOn (D.cells_le _ i.property hx.1) (hV v.val) he
    exact v.property i.val i.property (hEq ▸ hx)
  let H := G.induce D.dec.nodes
  have hEnds (e : H.edgeSet) : ∃ x y : D.dec.nodes, e.val = s(x,y) ∧ x ≠ y := by
    obtain ⟨⟨x,y⟩,he⟩ := Sym2.mk_surjective e.val
    have he' : s(x,y) = e.val := he
    have hxy : s(x,y) ∈ H.edgeSet := he'.symm ▸ e.property
    exact ⟨x,y,he'.symm,(H.mem_edgeSet.mp hxy).ne⟩
  choose first last hEndsEq hEndsNe using hEnds
  have hInc (x : D.dec.nodes) (e : H.edgeSet) : x ∈ e.val ↔ x = first e ∨ x = last e := by
    rw [hEndsEq e,Sym2.mem_iff]
  have hOwner (e : H.edgeSet) : ∃ i : D.dec.cells, ∀ x, x ∈ e.val → x ∈ nodes i := by
    have hxy : G.Adj (first e).val (last e).val := by
      have he : s(first e,last e) ∈ H.edgeSet := hEndsEq e ▸ e.property
      exact H.mem_edgeSet.mp he
    obtain ⟨Δ,hΔ,hEdge⟩ := D.dec.exists_cell_edge hxy
    refine ⟨⟨Δ,hΔ⟩,fun x hx => ?_⟩
    have hxΔ : x.val ∈ (D.dec.cellSubgraph Δ).verts := by
      rcases (hInc x e).mp hx with rfl | rfl
      · exact (D.dec.cellSubgraph Δ).edge_vert hEdge
      · exact (D.dec.cellSubgraph Δ).edge_vert ((D.dec.cellSubgraph Δ).symm.symm _ _ hEdge)
    exact (D.dec.cell_nodes_eq_boundary hX hΔ).subset ⟨x.property,hxΔ⟩
  choose owner hOwn using hOwner
  obtain ⟨F,hF,hEdge⟩ := exists_drawing_from_vortex_free_cells q owner nodes cell
    (fun i => (hCell i).1) hDis hNodes hNodeBd hNodesOff first last hEndsNe hInc (fun x e hx => hOwn e x hx)
  have hRimNode (v : D.dec.nodes) :
      D.dec.drawing.point v.val ∈ discBd D.disk ↔ v.val ∈ Ω.bar :=
    D.rim.symm ▸ Iff.rfl
  refine ⟨F,fun v => (hF v).symm ▸ hf (hV v.val),?_,?_,?_⟩
  · intro v
    rw [hF v,← hMapBd]
    refine ⟨?_,fun hv => ⟨D.dec.drawing.point v.val,(hRimNode v).2 hv,rfl⟩⟩
    rintro ⟨x,hx,he⟩
    have hEq := hfg.injOn (Surface.discBd_subset _ hx) (hV v.val) he
    exact (hRimNode v).1 (hEq ▸ hx)
  · intro v hv
    exact (hF v).trans ((hBd ⟨D.dec.drawing.point v.val,(hRimNode v).2 hv⟩).trans (hRim v.val hv))
  · intro e x hx
    have hOpen := (hCell (owner e)).1.isOpen_discInt (fun x => (hS.2.2 x).isManifoldPoint)
    have hSub : cell (owner e) ⊆ B := by
      rintro _ ⟨y,hy,rfl⟩
      exact hf (D.cells_le _ (owner e).property hy)
    have hxInt : x ∈ interior B := interior_maximal (sdiff_subset.trans hSub) hOpen (hEdge e hx)
    refine ⟨interior_subset hxInt,fun h => ?_⟩
    exact ((GM14.IsClosedDisc.frontier_eq_discBd hS hB).symm.subset h).2 hxInt

end Paper2.Surfaces
