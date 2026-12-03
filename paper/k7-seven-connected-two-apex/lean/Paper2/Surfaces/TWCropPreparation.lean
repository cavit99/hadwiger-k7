module

public import Paper2.Surfaces.TWCropTightness
import GraphMinor.Compute.Algorithm99TransportSociety
import GraphMinor.GM14.Section8
import GraphMinor.GM07.CuffLayers
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.List.OfFn

/-! Restrict cylindrical renditions, their vortex societies, and grounded
cycles to a disc whose trace leaves the retained cells on the inside. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Function GM09

private theorem depth_relabel {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (e : G ≃g H) {Ω : CyclicPerm U} {d : ℕ} (h : twDepthAtMost G Ω d) :
    twDepthAtMost H (GraphMinor.Transport.relabelCyclicPerm e.toEquiv.toEmbedding Ω) d := by
  let f := e.toEquiv.toEmbedding
  let Ω' := GraphMinor.Transport.relabelCyclicPerm f Ω
  change twDepthAtMost H Ω' d
  intro A B hA hB hAB m L hL
  have segment {X : Set V} (hX : twSegment Ω' X) : twSegment Ω (e ⁻¹' X) := by
    refine ⟨fun x hx => f.injective.mem_set_image.mp (hX.1 hx),?_⟩
    intro a b c d ha hc hb hd hw
    exact hX.2 ha hc hb hd
      ((GraphMinor.Transport.isClockwiseSeq_relabelCyclicPerm_iff f Ω [a,b,c,d]).mpr hw)
  let M : TWLinkage G (e ⁻¹' A) (e ⁻¹' B) m := {
    first := fun i => e.symm (L.first i)
    last := fun i => e.symm (L.last i)
    path := fun i => (L.path i).map e.symm.toHom
    isPath := fun i => (L.isPath i).map e.symm.injective
    first_mem := fun i => by simpa using L.first_mem i
    last_mem := fun i => by simpa using L.last_mem i
    disjoint := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hi hj
      change x ∈ ((L.path i).map e.symm.toHom).support at hi
      change x ∈ ((L.path j).map e.symm.toHom).support at hj
      rw [Walk.support_map,List.mem_map] at hi hj
      obtain ⟨u,hu,rfl⟩ := hi
      obtain ⟨v,hv,he⟩ := hj
      exact Set.disjoint_left.mp (L.disjoint hij) hu ((e.symm.injective he).symm ▸ hv) }
  apply h (e ⁻¹' A) (e ⁻¹' B) (segment hA) (segment hB) (hAB.preimage e) m M
  rintro i x ⟨hx,hxΩ⟩
  change x ∈ ((L.path i).map e.symm.toHom).support at hx
  rw [Walk.support_map,List.mem_map] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hY : y ∈ Ω'.bar := ⟨e.symm y,hxΩ,e.apply_symm_apply y⟩
  rcases hL i ⟨hy,hY⟩ with hEq | hEq
  · exact Or.inl (congrArg e.symm hEq)
  · exact Or.inr (congrArg e.symm hEq)

namespace TWDecomposition

variable {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}
  (D : TWDecomposition S G) {Γ Δ : Set S}

/-- Every boundary vertex of a retained cell has exactly its old label. -/
theorem crop_boundary_card (hS : IsClosedSurface S) (hΓ : IsClosedDisc Γ)
    (hNoose : ∀ C ∈ D.cells, Disjoint (discInt C) (discBd Γ)) (hΔ : Δ ⊆ Γ) :
    ((D.crop hS hΓ hNoose).boundary Δ).ncard = (D.boundary Δ).ncard := by
  change (Subtype.val ⁻¹' D.boundary Δ : Set (D.cropGraph Γ).verts).ncard = _
  apply ncard_preimage_of_injective_subset_range Subtype.val_injective
  exact fun x hx => ⟨⟨x,hΔ (discBd_subset Δ hx)⟩,rfl⟩

/-- Cropping outside a retained cell changes neither the edges nor the
cyclically ordered society used to measure its depth. -/
theorem crop_vortexDepthAtMost (hS : IsClosedSurface S) (hΓ : IsClosedDisc Γ)
    (hNoose : ∀ C ∈ D.cells, Disjoint (discInt C) (discBd Γ))
    (hΔ : Δ ⊆ Γ) {d : ℕ} (hDepth : D.VortexDepthAtMost Δ d) :
    (D.crop hS hΓ hNoose).VortexDepthAtMost Δ d := by
  let E := D.crop hS hΓ hNoose
  let e : D.cellVertices Δ ≃ E.cellVertices Δ := {
    toFun := fun x => ⟨⟨x.val,hΔ x.property⟩,x.property⟩
    invFun := fun x => ⟨x.val.val,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  obtain ⟨Ω,hBar,hOrder,H,hEdges,hDepth⟩ := hDepth
  let Ω' := GraphMinor.Transport.relabelCyclicPerm e.toEmbedding Ω
  have hBar' : Ω'.bar = Subtype.val ⁻¹' E.boundary Δ := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact e.injective.mem_set_image.trans (hBar ▸ Iff.rfl)
  have hOrder' : GM14.IsNaturalOrderFrom (E.drawing.point ∘ Subtype.val) Ω' (discBd Δ) := by
    obtain ⟨hCircle,φ,hMem,hCW⟩ := hOrder
    refine ⟨hCircle,φ,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact hMem x hx
    · intro a b c h
      obtain ⟨x,y,z,rfl,rfl,rfl,hxyz⟩ :=
        GraphMinor.Transport.exists_of_isClockwise3_relabelCyclicPerm e.toEmbedding Ω h
      exact hCW x y z hxyz
  let K := H.comap e.symm
  let iso : H ≃g K := (SimpleGraph.Iso.comap e.symm H).symm
  refine ⟨Ω',hBar',hOrder',K,?_,depth_relabel iso hDepth⟩
  intro x y
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := (hEdges (e.symm x) (e.symm y)).mp h
    have hAdj : (D.cropGraph Γ).coe.Adj x.val y.val := ⟨f,hf.trans hΔ,he⟩
    let f' : (D.cropGraph Γ).coe.edgeSet := ⟨s(x.val,y.val),hAdj⟩
    refine ⟨f',?_,rfl⟩
    change D.drawing.line (D.cropEdge Γ f') ⊆ Δ
    exact (show f = D.cropEdge Γ f' from Subtype.ext he) ▸ hf
  · rintro ⟨f,hf,he⟩
    exact (hEdges (e.symm x) (e.symm y)).mpr
      ⟨D.cropEdge Γ f,hf,congrArg (Sym2.map Subtype.val) he⟩

end TWDecomposition

namespace TWCylindricalRendition

variable {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}
  {Ω : CyclicPerm V} (R : TWCylindricalRendition (S := S) G Ω)
  {Γ : Set S}

/-- A crop containing the distinguished cell inherits that cell and the
tie-breaker on every retained two-contact cell. -/
def crop (hS : IsClosedSurface S) (hΓ : IsClosedDisc Γ)
    (hNoose : ∀ C ∈ R.rendition.dec.cells, Disjoint (discInt C) (discBd Γ))
    (hVortex : R.vortex ⊆ Γ)
    (Ω' : CyclicPerm (R.rendition.dec.cropGraph Γ).verts)
    (hBar : Ω'.bar = (R.rendition.dec.crop hS hΓ hNoose).boundary Γ)
    (hOrder : GM14.IsNaturalOrderFrom (R.rendition.dec.cropDrawing Γ).point Ω' (discBd Γ)) :
    TWCylindricalRendition (S := S) (R.rendition.dec.cropGraph Γ).coe Ω' where
  rendition := R.rendition.dec.cropRendition hS hΓ hNoose Ω' hBar hOrder
  vortex := R.vortex
  vortex_mem := ⟨R.vortex_mem,hVortex⟩
  isVortex := by
    change 4 ≤ ((R.rendition.dec.crop hS hΓ hNoose).boundary R.vortex).ncard
    rw [R.rendition.dec.crop_boundary_card hS hΓ hNoose hVortex]
    exact R.isVortex
  only_vortex := by
    rintro Δ (⟨hΔ,hSub⟩ : Δ ∈ R.rendition.dec.cells ∧ Δ ⊆ Γ) h
    apply R.only_vortex Δ hΔ
    change 4 ≤ ((R.rendition.dec.crop hS hΓ hNoose).boundary Δ).ncard at h
    rwa [R.rendition.dec.crop_boundary_card hS hΓ hNoose hSub] at h
  tieBreaker := R.tieBreaker
  tieBreaker_component := by
    rintro Δ (⟨hΔ,hSub⟩ : Δ ∈ R.rendition.dec.cells ∧ Δ ⊆ Γ) h
    change ((R.rendition.dec.crop hS hΓ hNoose).boundary Δ).ncard = 2 at h
    rw [R.rendition.dec.crop_boundary_card hS hΓ hNoose hSub] at h
    have hPoints : (R.rendition.dec.cropDrawing Γ).point ''
        (R.rendition.dec.crop hS hΓ hNoose).boundary Δ =
        R.point '' R.rendition.dec.boundary Δ := by
      ext p
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hSub (discBd_subset Δ hx)⟩,hx,rfl⟩
    change ∃ p ∈ discBd Δ \ ((R.rendition.dec.cropDrawing Γ).point ''
        (R.rendition.dec.crop hS hΓ hNoose).boundary Δ),
      R.tieBreaker Δ = connectedComponentIn (discBd Δ \ ((R.rendition.dec.cropDrawing Γ).point ''
        (R.rendition.dec.crop hS hΓ hNoose).boundary Δ)) p
    rw [hPoints]
    exact R.tieBreaker_component Δ hΔ h

variable {R} in
/-- The geometry needed to keep an existing trace in a crop. In
particular a cell carrying a rim edge and the strip to its chosen side
must both fit inside the crop. -/
def GroundedCycle.FitsCrop (C : R.GroundedCycle) (Γ : Set S) : Prop :=
  (∀ i, C.cell i ⊆ Γ) ∧
  ∀ i, ∃ strip : Set S, IsClosedDisc strip ∧ strip ⊆ Γ ∧
    discBd strip = closure (C.side i) ∪ C.arc i ∧
    (∀ Δ ∈ R.rendition.dec.cells, strip ∩ Δ ⊆ closure (C.side i)) ∧
    strip ∩ range R.point ⊆ {R.point (C.junction i), R.point (C.junction (C.next i))}

variable {R} in
/-- Once the used cells are on the inside of an interior crop, their
original trace strips also lie inside it. -/
theorem GroundedCycle.fitsCrop_of_cells (hS : IsClosedSurface S)
    (C : R.GroundedCycle) (hΓ : IsClosedDisc Γ)
    (hInner : Γ ⊆ discInt R.rendition.disk) (hTrace : C.trace ⊆ Γ)
    (hCells : ∀ i, C.cell i ⊆ Γ) : C.FitsCrop Γ := by
  refine ⟨hCells,?_⟩
  intro i
  obtain ⟨T,hT,hSub,hBd,hTC,hPts⟩ := C.shift i
  have hSide : C.side i ⊆ C.cell i := by
    obtain ⟨p,_,hp⟩ := C.side_component i
    rw [hp]
    exact (connectedComponentIn_subset _ _).trans (sdiff_subset.trans (discBd_subset _))
  have hTB : discBd T ⊆ Γ := by
    rw [hBd]
    exact union_subset (closure_minimal (hSide.trans (hCells i)) hΓ.isClosed)
      ((subset_iUnion C.arc i).trans hTrace)
  exact ⟨T,hT,GM07.disc_subset_of_bd_in_disc hS R.rendition.isDisc hΓ hT hInner hSub hTB,
    hBd,hTC,hPts⟩

omit [T2Space S] in
variable {R} in
/-- A cycle edge belongs to a block of the cycle. -/
theorem GroundedCycle.mem_edges_iff (C : R.GroundedCycle) (e : Sym2 V) :
    e ∈ C.cycle.edges ↔ ∃ i, e ∈ (C.path i).edges := by
  rw [Walk.edges_eq_map_darts,List.mem_map,C.cycle_blocks]
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨p,hp,hfp⟩ := List.mem_flatten.mp hf
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hp
    exact ⟨i,(Walk.edges_eq_map_darts _).symm ▸ List.mem_map.mpr ⟨f,hfp,rfl⟩⟩
  · rintro ⟨i,hi⟩
    rw [Walk.edges_eq_map_darts,List.mem_map] at hi
    obtain ⟨f,hf,rfl⟩ := hi
    exact ⟨f,List.mem_flatten.mpr ⟨_,(List.mem_ofFn' _ _).mpr ⟨i,rfl⟩,hf⟩,rfl⟩

omit [T2Space S] in
variable {R} in
/-- In a single-edge cell the corresponding block of a grounded
cycle is one edge. The cycle condition excludes traversing it twice. -/
theorem GroundedCycle.path_length_one_of_single_edges (C : R.GroundedCycle)
    (hOne : ∀ i, (R.rendition.dec.cellEdges (C.cell i)).Subsingleton)
    (i : Fin C.blocks) : (C.path i).length = 1 := by
  let p := C.path i
  have hSub : List.Sublist p.edges C.cycle.edges := by
    have hDarts : List.Sublist p.darts C.cycle.darts := by
      rw [C.cycle_blocks]
      exact List.sublist_flatten_of_mem ((List.mem_ofFn' _ _).mpr ⟨i,rfl⟩)
    exact hDarts.map Dart.edge
  have hInj := List.nodup_iff_injective_get.mp
    (C.isCycle.isCircuit.isTrail.edges_nodup.sublist hSub)
  have hPos : 0 < p.length := C.path_nonempty i
  change p.length = 1
  by_contra h
  have hLen : 1 < p.edges.length := by rw [Walk.length_edges]; omega
  let a : Fin p.edges.length := ⟨0,by omega⟩
  let b : Fin p.edges.length := ⟨1,hLen⟩
  let edge (j : Fin p.edges.length) : G.edgeSet :=
    ⟨p.edges.get j,p.edges_subset_edgeSet (List.get_mem _ _)⟩
  have hEdge (j) : edge j ∈ R.rendition.dec.cellEdges (C.cell i) :=
    C.path_in_cell i (edge j) (List.get_mem _ _)
  exact zero_ne_one (congrArg Fin.val (hInj (congrArg Subtype.val (hOne i (hEdge a) (hEdge b)))))

omit [T2Space S] in
variable {R} in
/-- If the collar represents each edge in its own cell, the rim order
is on the original vertices of the cycle. A trace strip excludes any
vertex except the ends of its block. -/
theorem GroundedCycle.vertices_eq_boundary_of_single_edges (C : R.GroundedCycle)
    (hOne : ∀ i, (C.path i).length = 1) (hTrace : discBd Γ = C.trace) :
    C.vertices = R.rendition.dec.boundary Γ := by
  have hPath (i : Fin C.blocks) : (C.path i).edges = [s(C.junction i,C.junction (C.next i))] := by
    have h := Walk.adj_of_length_eq_one (hOne i)
    have he : C.path i = h.toWalk :=
      Walk.eq_of_length_le_one ((hOne i).le) (by simp)
    rw [he]
    rfl
  ext x
  change x ∈ C.cycle.support ↔ R.point x ∈ discBd Γ
  rw [C.cycle.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,hTrace]
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨i,hi⟩ := (C.mem_edges_iff e).mp he
    rw [hPath,List.mem_singleton] at hi
    rcases Sym2.mem_iff.mp (hi ▸ hx) with rfl | rfl
    · exact mem_iUnion.mpr ⟨i,(C.arc_ends i).left_mem⟩
    · exact mem_iUnion.mpr ⟨i,(C.arc_ends i).right_mem⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨T,_,_,hBd,_,hPoints⟩ := C.shift i
    have hT : R.point x ∈ T := discBd_subset T (hBd.symm ▸ Or.inr hi)
    refine ⟨s(C.junction i,C.junction (C.next i)),(C.mem_edges_iff _).mpr
      ⟨i,(hPath i).symm ▸ List.mem_singleton.mpr rfl⟩,?_⟩
    apply Sym2.mem_iff.mpr
    rcases hPoints ⟨hT,mem_range_self x⟩ with h | h
    · exact Or.inl (R.point.injective h)
    · exact Or.inr (R.point.injective h)

/-- Regard a walk as a walk in a subgraph containing all its vertices and edges. -/
def restrictWalk {J : G.Subgraph} {u v : V}
    (p : G.Walk u v) (h : p.toSubgraph ≤ J) :
    J.coe.Walk ⟨u,h.1 p.start_mem_verts_toSubgraph⟩ ⟨v,h.1 p.end_mem_verts_toSubgraph⟩ :=
  p.mapToSubgraph.map (Subgraph.inclusion h)

/-- Lifting a restricted walk recovers the original walk. -/
theorem restrictWalk_map {J : G.Subgraph} {u v : V}
    (p : G.Walk u v) (h : p.toSubgraph ≤ J) :
    (restrictWalk p h).map J.hom = p := by
  exact (Walk.map_map (Subgraph.inclusion h) J.hom p.mapToSubgraph).trans
    p.map_mapToSubgraph_hom

/-- Keep every block, rim label and trace arc when restricting a grounded
cycle to a crop containing its cells and its trace strips. -/
def cropGroundedCycle (hS : IsClosedSurface S) (hΓ : IsClosedDisc Γ)
    (hNoose : ∀ C ∈ R.rendition.dec.cells, Disjoint (discInt C) (discBd Γ))
    (hVortex : R.vortex ⊆ Γ)
    {Ω' : CyclicPerm (R.rendition.dec.cropGraph Γ).verts}
    (hBar : Ω'.bar = (R.rendition.dec.crop hS hΓ hNoose).boundary Γ)
    (hOrder : GM14.IsNaturalOrderFrom (R.rendition.dec.cropDrawing Γ).point Ω' (discBd Γ))
    (C : R.GroundedCycle) (hFit : C.FitsCrop Γ) :
    (R.crop hS hΓ hNoose hVortex Ω' hBar hOrder).GroundedCycle := by
  let D := R.rendition.dec
  let J := D.cropGraph Γ
  let A := R.crop hS hΓ hNoose hVortex Ω' hBar hOrder
  have hEdge (i : Fin C.blocks) (e : G.edgeSet) (he : e.val ∈ (C.path i).edges) :
      D.drawing.line e ⊆ Γ := (C.path_in_cell i e he).trans (hFit.1 i)
  have hPath (i : Fin C.blocks) : (C.path i).toSubgraph ≤ J := by
    apply (Walk.toSubgraph_le_iff (Walk.not_nil_iff_lt_length.mpr (C.path_nonempty i))).mpr
    rintro ⟨u,v⟩ he
    exact ⟨⟨s(u,v),(C.path i).edges_subset_edgeSet he⟩,hEdge i _ he,rfl⟩
  have hCycle : C.cycle.toSubgraph ≤ J := by
    apply (Walk.toSubgraph_le_iff C.isCycle.not_nil).mpr
    rintro ⟨u,v⟩ he
    change s(u,v) ∈ C.cycle.edges at he
    obtain ⟨i,hi⟩ := (C.mem_edges_iff _).mp he
    exact (hPath i).2 (Walk.adj_toSubgraph_iff_mem_edges.mpr hi)
  let j (i : Fin C.blocks) : J.verts := ⟨C.junction i,(hPath i).1
    (C.path i).start_mem_verts_toSubgraph⟩
  let p (i : Fin C.blocks) : J.coe.Walk (j i) (j (C.next i)) :=
    restrictWalk (C.path i) (hPath i)
  let c := restrictWalk C.cycle hCycle
  have hP (i : Fin C.blocks) : (p i).map J.hom = C.path i := restrictWalk_map _ _
  have hC : c.map J.hom = C.cycle := restrictWalk_map _ _
  have hBoundary (i : Fin C.blocks) :
      A.point '' A.rendition.dec.boundary (C.cell i) =
        R.point '' D.boundary (C.cell i) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.val,hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(⟨v,hFit.1 i (discBd_subset _ hv)⟩ : J.verts),hv,rfl⟩
  have hCard (i : Fin C.blocks) :
      (A.rendition.dec.boundary (C.cell i)).ncard = (D.boundary (C.cell i)).ncard :=
    D.crop_boundary_card hS hΓ hNoose (hFit.1 i)
  have hDart : Injective J.hom.mapDart := by
    intro a b hab
    apply Dart.ext
    exact Prod.ext (Subtype.val_injective (congrArg (fun (d : G.Dart) => d.fst) hab))
      (Subtype.val_injective (congrArg (fun (d : G.Dart) => d.snd) hab))
  refine {
    blocks := C.blocks
    uses_multiple_cells := C.uses_multiple_cells
    junction := j
    next := C.next
    next_eq := C.next_eq
    path := p
    cell := C.cell
    cell_mem := fun i => ⟨C.cell_mem i,hFit.1 i⟩
    cell_small := by
      intro i h
      apply C.cell_small i
      change 4 ≤ (D.boundary (C.cell i)).ncard
      exact (hCard i) ▸ (show 4 ≤ (A.rendition.dec.boundary (C.cell i)).ncard from h)
    junction_nodes := fun i Δ hΔ => C.junction_nodes i Δ hΔ.1
    path_nonempty := ?_
    path_in_cell := ?_
    consecutive_cells := C.consecutive_cells
    start := ⟨C.start,hCycle.1 C.cycle.start_mem_verts_toSubgraph⟩
    cycle := c
    isCycle := Walk.IsCycle.of_map (hC.symm ▸ C.isCycle)
    cycle_blocks := ?_
    side := C.side
    side_component := C.side_component
    side_two := fun i h => C.side_two i (hCard i ▸ h)
    side_three := fun i h => (hBoundary i).symm ▸ C.side_three i (hCard i ▸ h)
    arc := C.arc
    arc_ends := C.arc_ends
    arc_off_cells := fun i Δ hΔ => C.arc_off_cells i Δ hΔ.1
    shift := ?_
    arc_intersections := C.arc_intersections }
  · intro i
    have h := congrArg Walk.length (hP i)
    rw [Walk.length_map] at h
    exact h.symm ▸ C.path_nonempty i
  · intro i e he
    change D.drawing.line (D.cropEdge Γ e) ⊆ C.cell i
    apply C.path_in_cell
    have hEdges := (Walk.edges_map J.hom (p i)).symm.trans (congrArg Walk.edges (hP i))
    exact hEdges ▸ List.mem_map.mpr ⟨e.val,he,rfl⟩
  · apply List.map_injective_iff.mpr hDart
    rw [List.map_flatten,List.map_ofFn,← Walk.darts_map]
    have hd (i) := (Walk.darts_map J.hom (p i)).symm.trans (congrArg Walk.darts (hP i))
    exact (congrArg Walk.darts hC).trans (C.cycle_blocks.trans
      (congrArg (fun f => (List.ofFn f).flatten) (funext hd)).symm)
  · intro i
    obtain ⟨T,hT,hSub,hBd,hCells,hPts⟩ := hFit.2 i
    exact ⟨T,hT,hSub,hBd,fun Δ hΔ => hCells Δ hΔ.1,
      fun _ hp => hPts ⟨hp.1,range_comp_subset_range _ _ hp.2⟩⟩

/-- A nest with fitted cells and trace strips yields a cropped rendition
with the same trace discs, tie-breakers and vortex depth. -/
theorem exists_prepared_crop [Finite V] (hS : IsClosedSurface S)
    {n d : ℕ} (N : R.Nest (n+1))
    (hFits : ∀ i, (N.cycle i).FitsCrop (N.disk (Fin.last n)))
    (hRim : (N.cycle (Fin.last n)).vertices =
      R.rendition.dec.boundary (N.disk (Fin.last n)))
    (hDepth : R.rendition.dec.VortexDepthAtMost R.vortex d) :
    ∃ L : TWCroppedNest hS R.rendition.dec (n+1),
      L.disk = N.disk (Fin.last n) ∧ (∀ i, L.nest.disk i = N.disk i) ∧
      L.cylindrical.vortex = R.vortex ∧ L.cylindrical.tieBreaker = R.tieBreaker ∧
      L.cylindrical.rendition.dec.VortexDepthAtMost L.cylindrical.vortex d := by
  let Γ := N.disk (Fin.last n)
  let D := R.rendition.dec
  let J := D.cropGraph Γ
  have hΓ : IsClosedDisc Γ := N.disk_closed _
  have hNo : ∀ C ∈ D.cells, Disjoint (discInt C) (discBd Γ) := by
    intro C hC
    rw [N.trace]
    exact (N.cycle (Fin.last n)).trace_off_cell_interior hC
  have hV := N.surrounds (Fin.last n)
  let E := D.crop hS hΓ hNo
  obtain ⟨Ω',hBar,hOrder⟩ := GM14.exists_natural_order_injOn hΓ.isOArc_discBd
    (Set.toFinite (E.boundary Γ)) (D.cropDrawing Γ).point.injective.injOn
    (fun _ hx => hx : MapsTo (D.cropDrawing Γ).point (E.boundary Γ) (discBd Γ))
  let A := R.crop hS hΓ hNo hV Ω' hBar hOrder
  let C i := R.cropGroundedCycle hS hΓ hNo hV hBar hOrder (N.cycle i) (hFits i)
  have hVerts (i) : (C i).vertices = Subtype.val ⁻¹' (N.cycle i).vertices := by
    have hMap : ((C i).cycle.map J.hom) = (N.cycle i).cycle := restrictWalk_map _ _
    ext x
    change x ∈ (C i).cycle.support ↔ x.val ∈ (N.cycle i).cycle.support
    have hSupport := (Walk.support_map J.hom (C i).cycle).symm.trans (congrArg Walk.support hMap)
    exact (List.mem_map_of_injective Subtype.val_injective).symm.trans
      (congrArg (fun l : List V => x.val ∈ l) hSupport).to_iff
  let M : A.Nest (n+1) := {
    cycle := C
    disk := N.disk
    disk_closed := N.disk_closed
    disk_le := fun i => N.nested.monotone (Fin.le_last i)
    surrounds := N.surrounds
    trace := N.trace
    disjoint := fun i j h => by
      change Disjoint ((C i).vertices) ((C j).vertices)
      rw [hVerts,hVerts]
      exact (N.disjoint h).preimage Subtype.val
    nested := N.nested }
  have hMRim : M.IsRendition := by
    refine ⟨by omega,?_⟩
    have hLast : ((Fin.last (n+1-1)).cast (by omega) : Fin (n+1)) = Fin.last n := by
      apply Fin.ext
      simp
    rw [hLast]
    change (C (Fin.last n)).vertices = Ω'.bar
    rw [hVerts,hRim,hBar]
    rfl
  exact ⟨⟨Γ,hΓ,hNo,Ω',A,rfl,rfl,M,hMRim⟩,rfl,fun _ => rfl,rfl,rfl,
    D.crop_vortexDepthAtMost hS hΓ hNo hV hDepth⟩


/-- For a nest in a literal collar, fitting its cells suffices for the
crop. The rim, trace strips, and bound on vortex depth then follow. -/
theorem exists_prepared_crop_of_cells [Finite V] (hS : IsClosedSurface S)
    {n d : ℕ} (N : R.Nest (n+1))
    (hInner : N.disk (Fin.last n) ⊆ discInt R.rendition.disk)
    (hCells : ∀ i j, (N.cycle i).cell j ⊆ N.disk (Fin.last n))
    (hOne : ∀ j, ((N.cycle (Fin.last n)).path j).length = 1)
    (hDepth : R.rendition.dec.VortexDepthAtMost R.vortex d) :
    ∃ L : TWCroppedNest hS R.rendition.dec (n+1),
      L.disk = N.disk (Fin.last n) ∧ (∀ i, L.nest.disk i = N.disk i) ∧
      L.cylindrical.vortex = R.vortex ∧ L.cylindrical.tieBreaker = R.tieBreaker ∧
      L.cylindrical.rendition.dec.VortexDepthAtMost L.cylindrical.vortex d := by
  apply R.exists_prepared_crop hS N ?_ ?_ hDepth
  · intro i
    apply (N.cycle i).fitsCrop_of_cells hS (N.disk_closed _) hInner _ (hCells i)
    rw [← N.trace i]
    exact (discBd_subset _).trans (N.nested.monotone (Fin.le_last i))
  · exact (N.cycle _).vertices_eq_boundary_of_single_edges hOne (N.trace _)


end TWCylindricalRendition

/-- To use tight-nest descent in a literal collar, it suffices to fit
the cells inside the selected last trace while keeping the node
positions and the trace discs. The crop and the lift then follow. -/
theorem exists_tight_crop_of_fitted_cells
    {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V}
    (hS : IsClosedSurface S) (h28 : TWLemma28) {Ω : CyclicPerm V} {n θ : ℕ}
    (hθ : 2 ≤ θ) (hSize : n+1 ≤ θ / 2)
    (P : Set ((R : TWCylindricalRendition (S := S) G Ω) × R.Nest (n+1))) (hP : P.Nonempty)
    (hFit : ∀ C ∈ P, ∃ (A : TWCylindricalRendition (S := S) G Ω) (N : A.Nest (n+1)),
      A.rendition.dec.nodes = C.1.rendition.dec.nodes ∧
      A.rendition.dec.drawing.point = C.1.rendition.dec.drawing.point ∧
      (∀ i, N.disk i = C.2.disk i) ∧
      N.disk (Fin.last n) ⊆ discInt A.rendition.disk ∧
      (∀ i j, (N.cycle i).cell j ⊆ N.disk (Fin.last n)) ∧
      (∀ j, ((N.cycle (Fin.last n)).path j).length = 1) ∧
      A.rendition.dec.cells.Finite ∧
      A.rendition.dec.VortexDepthAtMost A.vortex θ ∧
      ∀ M : A.Nest (n+1), ⟨A,M⟩ ∈ P) :
    ∃ C ∈ P, ∃ (A : TWCylindricalRendition (S := S) G Ω)
        (L : TWCroppedNest hS A.rendition.dec (n+1)),
      A.rendition.dec.nodes = C.1.rendition.dec.nodes ∧
      A.rendition.dec.drawing.point = C.1.rendition.dec.drawing.point ∧
      (∀ i, L.nest.disk i = C.2.disk i) ∧
      L.cylindrical.rendition.dec.VortexDepthAtMost L.cylindrical.vortex θ ∧
      L.cylindrical.IsTight θ := by
  apply exists_tight_crop_of_trace_lift hS h28 hθ (by omega) hSize P hP
  intro C hC
  obtain ⟨A,N,hNodes,hPlace,hDiscs,hInner,hCells,hOne,hFinite,hDepth,hFamily⟩ := hFit C hC
  obtain ⟨L,hDisk,hSame,hVortex,hTie,hDepth'⟩ :=
    A.exists_prepared_crop_of_cells hS N hInner hCells hOne hDepth
  refine ⟨A,N.cycle (Fin.last n),L,hNodes,hPlace,fun i => (hSame i).trans (hDiscs i),
    hFinite,hDepth',hDisk.symm ▸ N.disk_le _,hVortex,?_,?_,hFamily⟩
  · intro Δ _ _
    exact congrFun hTie Δ
  · rw [hDisk,N.trace]


end Paper2.Surfaces
