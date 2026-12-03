module

public import Paper2.Surfaces.TWGroundedCollar
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import GraphMinor.Surface.ArcTools
public import GraphMinor.Surface.SurfaceGraph
import GraphMinor.Surface.Triangulate

/-! Refit the edge cells of a literal collar to any chosen collection of
cycle discs, keeping the vertices and the distinguished society fixed. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Surface Set Function GM09

/-- A vortex society positioned inside a disc, with literal edge arcs
for the remainder of its collar. -/
structure TWVortexCollar (S V : Type) [TopologicalSpace S] (G : SimpleGraph V) where
  disk : Set S
  disk_closed : IsClosedDisc disk
  vortex : Set S
  vortex_closed : IsClosedDisc vortex
  vortex_inside : vortex ⊆ disk
  society : G.Subgraph
  point : V ↪ S
  point_inside : ∀ x, point x ∈ disk
  society_vertices : point ⁻¹' vortex = society.verts
  society_drawing : TWCrossingDrawing S society.coe
  society_positions : ∀ x, society_drawing.point x = point x.val
  society_lines : ∀ e, society_drawing.line e ⊆ vortex
  society_open_lines : ∀ e,
    society_drawing.line e \ range society_drawing.point ⊆ discInt vortex
  vortex_size : 4 ≤ (point ⁻¹' discBd vortex).ncard
  first : {e : G.edgeSet // e.val ∉ society.edgeSet} → V
  last : {e : G.edgeSet // e.val ∉ society.edgeSet} → V
  label : ∀ e, e.val.val = s(first e,last e)
  line : {e : G.edgeSet // e.val ∉ society.edgeSet} → Set S
  arc : ∀ e, IsLineWithEnds (line e) (point (first e)) (point (last e))
  line_inside : ∀ e, line e ⊆ disk ∧
    (line e ⊆ discBd disk ∨ line e \ {point (first e),point (last e)} ⊆ discInt disk)
  line_avoid : ∀ e, line e ∩ (vortex ∪ range point) ⊆ {point (first e),point (last e)}
  line_vortex : ∀ e, Disjoint (line e) (discInt vortex)
  line_meet : Pairwise fun e f => line e ∩ line f ⊆
    {point (first e),point (last e)} ∩ {point (first f),point (last f)}

namespace TWVortexCollar

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V} (B : TWVortexCollar S V G)

abbrev Edge := {e : G.edgeSet // e.val ∉ B.society.edgeSet}

/-- The one-edge subgraph with the given host endpoints. -/
def edgeGraph (e : B.Edge) : G.Subgraph :=
  ((G.mem_edgeSet.mp ((B.label e) ▸ e.val.property)).toWalk).toSubgraph

theorem edgeGraph_verts (e : B.Edge) : (B.edgeGraph e).verts = {B.first e,B.last e} := by
  rw [edgeGraph,Walk.verts_toSubgraph,Adj.support_toWalk]
  ext x
  simp

theorem edgeGraph_edges (e : B.Edge) : (B.edgeGraph e).edgeSet = {e.val.val} := by
  rw [edgeGraph,Walk.edgeSet_toSubgraph]
  ext x
  simp [Walk.edgeSet,Adj.toWalk,← B.label]

/-- A literal collar edge has two distinct host vertices. -/
theorem edge_end_ne (e : B.Edge) : B.first e ≠ B.last e :=
  (G.mem_edgeSet.mp ((B.label e) ▸ e.val.property)).ne

/-- Draw a one-edge cell using its assigned line and its two fixed
host positions. -/
def drawEdge (e : B.Edge)
    (E : TWCollarEdge S (B.point (B.first e)) (B.point (B.last e))) :
    TWCrossingDrawing S (B.edgeGraph e).coe := by
  have hEdge (f : (B.edgeGraph e).coe.edgeSet) : Sym2.map Subtype.val f.val = e.val.val := by
    have h : f.val ∈ Sym2.map Subtype.val ⁻¹' (B.edgeGraph e).edgeSet :=
      (Subgraph.edgeSet_coe (G' := B.edgeGraph e)) ▸ f.property
    change Sym2.map Subtype.val f.val ∈ (B.edgeGraph e).edgeSet at h
    rw [edgeGraph_edges] at h
    exact mem_singleton_iff.mp h
  have hUnique : Subsingleton (B.edgeGraph e).coe.edgeSet := by
    refine ⟨fun f g => Subtype.ext (Sym2.map.injective Subtype.val_injective
      ((hEdge f).trans (hEdge g).symm))⟩
  refine {
    point := (⟨Subtype.val,Subtype.val_injective⟩ : (B.edgeGraph e).verts ↪ V).trans B.point
    line := fun _ => E.line
    ends := ?_
    line_vertices := ?_
    finite_crossings := fun _ _ h => (h (Subsingleton.elim _ _)).elim }
  · intro f x y h
    have hxy : s(x.val,y.val) = s(B.first e,B.last e) := by
      rw [← B.label,← hEdge f,h]
      rfl
    change IsLineWithEnds E.line (B.point x.val) (B.point y.val)
    rcases Sym2.eq_iff.mp hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [hx,hy]
      exact E.line_arc
    · rw [hx,hy]
      exact E.line_arc.symm
  · intro f x
    have h : x.val ∈ ({B.first e,B.last e} : Set V) := B.edgeGraph_verts e ▸ x.property
    have hline : B.point x.val ∈ E.line := h.elim
      (fun hx => hx.symm ▸ E.line_arc.left_mem) (fun hx => hx.symm ▸ E.line_arc.right_mem)
    have hedge : x ∈ f.val := by
      have hx : x.val ∈ Sym2.map Subtype.val f.val := by
        rw [hEdge,B.label,Sym2.mem_iff]
        exact h
      obtain ⟨y,hy,hey⟩ := Sym2.mem_map.mp hx
      exact Subtype.val_injective hey ▸ hy
    exact iff_of_true hline hedge

/-- Choose all the edge lenses together. The marked cycles keep their
literal arcs as traces, with each of their edge cells and strips on the
inside. The one vortex cell and all vertex positions stay fixed. -/
theorem exists_refitted_decomposition [T2Space S] [Finite V]
    (hS : IsClosedSurface S) (cycleDisk : B.Edge → Option (Set S))
    (hTrace : ∀ e Δ, cycleDisk e = some Δ →
      IsClosedDisc Δ ∧ Δ ⊆ B.disk ∧ B.line e ⊆ discBd Δ) :
    ∃ (E : ∀ e : B.Edge, TWCollarEdge S (B.point (B.first e)) (B.point (B.last e)))
      (D : TWDecomposition S G),
      D.drawing.point = B.point ∧
      D.cells = insert B.vortex (range fun e => (E e).cell) ∧
      D.cellSubgraph B.vortex = B.society ∧
      (∀ e, D.cellSubgraph (E e).cell = B.edgeGraph e) ∧
      (∀ e, D.drawing.line e.val = (E e).line) ∧
      (∀ e, (E e).region ⊆ B.disk ∧ B.line e ⊆ (E e).region ∧
        (E e).region ∩ (B.vortex ∪ range B.point) ⊆ {B.point (B.first e),B.point (B.last e)}) ∧
      (∀ ⦃e f⦄, e ≠ f → (E e).region ∩ (E f).region ⊆
        {B.point (B.first e),B.point (B.last e)} ∩
        {B.point (B.first f),B.point (B.last f)}) ∧
      ∀ e Δ, cycleDisk e = some Δ → (E e).Traces (B.line e) ∧ (E e).region ⊆ Δ := by
  classical
  obtain ⟨E,hE,hDis,hFit⟩ := exists_tw_collar_cells hS B.disk_closed
    (B.vortex_closed.isClosed.union (finite_range _).isClosed) B.line
    (B.point ∘ B.first) (B.point ∘ B.last) cycleDisk B.arc
    (fun e => B.point.injective.ne (B.edge_end_ne e)) B.line_inside hTrace B.line_avoid B.line_meet
  let F : Option B.Edge → G.Subgraph
    | none => B.society
    | some e => B.edgeGraph e
  let Δ : Option B.Edge → Set S
    | none => B.vortex
    | some e => (E e).cell
  let draw : ∀ i, TWCrossingDrawing S (F i).coe
    | none => B.society_drawing
    | some e => B.drawEdge e (E e)
  have hClosed : ∀ i, IsClosedDisc (Δ i) := by
    rintro (_ | e)
    · exact B.vortex_closed
    · exact (E e).cell_closed
  have hEP (e : B.Edge) : (E e).cell ∩ (B.vortex ∪ range B.point) ⊆
      {B.point (B.first e),B.point (B.last e)} :=
    (inter_subset_inter_left _ (E e).cell_in_region).trans (hE e).2.2
  have hContact : Pairwise fun i j => Δ i ∩ Δ j ⊆ discBd (Δ i) ∩ range B.point := by
    rintro (_ | e) (_ | f) hn p hp
    · exact (hn rfl).elim
    · have hpF := hEP f ⟨hp.2,Or.inl hp.1⟩
      have hpRange : p ∈ range B.point := hpF.elim
        (fun h => ⟨B.first f,h.symm⟩) (fun h => ⟨B.last f,h.symm⟩)
      have hpBd : p ∈ discBd B.vortex := by
        have hLit : p ∈ B.line f := hpF.elim
          (fun he => he.symm ▸ (B.arc f).left_mem) (fun he => he.symm ▸ (B.arc f).right_mem)
        have hCellInt := Set.disjoint_left.mp (B.line_vortex f) hLit
        by_contra h
        exact hCellInt ⟨hp.1,h⟩
      exact ⟨hpBd,hpRange⟩
    · have hpE := hEP e ⟨hp.1,Or.inl hp.2⟩
      exact ⟨(E e).ends_cell_boundary hpE,
        hpE.elim (fun h => ⟨B.first e,h.symm⟩) (fun h => ⟨B.last e,h.symm⟩)⟩
    · have hpE := (hDis (fun h => hn (congrArg some h)) ⟨(E e).cell_in_region hp.1,
        (E f).cell_in_region hp.2⟩).1
      exact ⟨(E e).ends_cell_boundary hpE,
        hpE.elim (fun h => ⟨B.first e,h.symm⟩) (fun h => ⟨B.last e,h.symm⟩)⟩
  have hVerts : ∀ i, B.point ⁻¹' Δ i = (F i).verts := by
    rintro (_ | e)
    · exact B.society_vertices
    · change B.point ⁻¹' (E e).cell = (B.edgeGraph e).verts
      rw [B.edgeGraph_verts]
      ext x
      constructor
      · intro hx
        exact (hEP e ⟨hx,Or.inr (mem_range_self _)⟩).imp
          (fun h => B.point.injective h) (fun h => B.point.injective h)
      · rintro (rfl | rfl)
        · exact (show B.point (B.first e) ∈ (E e).cell from
            discBd_subset _ ((E e).ends_cell_boundary (Or.inl rfl)))
        · exact (show B.point (B.last e) ∈ (E e).cell from
            discBd_subset _ ((E e).ends_cell_boundary (Or.inr rfl)))
  have hOwn (e : G.edgeSet) : ∃! i, e.val ∈ (F i).edgeSet := by
    by_cases h : e.val ∈ B.society.edgeSet
    · refine ⟨none,h,?_⟩
      rintro (_ | f) hf
      · rfl
      · change e.val ∈ (B.edgeGraph f).edgeSet at hf
        rw [B.edgeGraph_edges] at hf
        exact (f.property ((mem_singleton_iff.mp hf) ▸ h)).elim
    · let f : B.Edge := ⟨e,h⟩
      refine ⟨some f,?_ ,?_⟩
      · change e.val ∈ (B.edgeGraph f).edgeSet
        rw [B.edgeGraph_edges]
        rfl
      · rintro (_ | g) hg
        · exact (h hg).elim
        · change e.val ∈ (B.edgeGraph g).edgeSet at hg
          rw [B.edgeGraph_edges] at hg
          exact congrArg some (Subtype.ext (Subtype.ext (mem_singleton_iff.mp hg).symm))
  have hPoint : ∀ i (x : (F i).verts), (draw i).point x = B.point x.val := by
    rintro (_ | e) x
    · exact B.society_positions x
    · rfl
  have hLine : ∀ i e, (draw i).line e ⊆ Δ i := by
    rintro (_ | e) f
    · exact B.society_lines f
    · exact (E e).line_in_cell
  have hOpen : ∀ i e, (draw i).line e \ range (draw i).point ⊆ discInt (Δ i) := by
    rintro (_ | e) f
    · exact B.society_open_lines f
    · change (E e).line \ range ((B.drawEdge e (E e)).point) ⊆ discInt (E e).cell
      rintro p ⟨hp,hOff⟩
      refine ⟨(E e).line_in_cell hp,fun h => ?_⟩
      have hP : p ∈ (E e).line ∩ discBd (E e).cell := ⟨hp,h⟩
      have hPt : p ∈ ({B.point (B.first e),B.point (B.last e)} : Set S) :=
        (E e).line_boundary ▸ hP
      rcases hPt with rfl | he
      · exact hOff ⟨⟨B.first e,(B.edgeGraph_verts e).symm ▸ (Or.inl rfl : B.first e ∈ ({B.first e,B.last e} : Set V))⟩,rfl⟩
      · exact hOff ⟨⟨B.last e,(B.edgeGraph_verts e).symm ▸ (Or.inr rfl : B.last e ∈ ({B.first e,B.last e} : Set V))⟩,he.symm⟩
  obtain ⟨D,hDC,hDP,hDG,hDE⟩ :=
    TWDecomposition.exists_of_cell_drawings F Δ hClosed B.point hContact hVerts hOwn draw hPoint hLine hOpen
  have hCells : D.cells = insert B.vortex (range fun e => (E e).cell) := by
    rw [hDC]
    ext x
    constructor
    · rintro ⟨(_ | e),rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e,rfl⟩
    · rintro (rfl | ⟨e,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some e,rfl⟩
  refine ⟨E,D,hDP,hCells,hDG none,fun e => hDG (some e),?_,hE,hDis,hFit⟩
  intro e
  have hmem : e.val.val ∈ (F (some e)).edgeSet := by
    change e.val.val ∈ (B.edgeGraph e).edgeSet
    rw [B.edgeGraph_edges]
    exact mem_singleton _
  rw [← Subgraph.image_coe_edgeSet_coe] at hmem
  obtain ⟨f,hf,hf'⟩ := hmem
  have hEq : (F (some e)).hom.mapEdgeSet ⟨f,hf⟩ = e.val := Subtype.ext hf'
  exact hEq ▸ hDE (some e) ⟨f,hf⟩

/-- A refitted cylindrical rendition records the chosen edge cells and
the strips that realise all prescribed literal traces. -/
structure Refitted (cycleDisk : B.Edge → Option (Set S)) where
  order : CyclicPerm V
  cylindrical : TWCylindricalRendition (S := S) G order
  edge : ∀ e : B.Edge, TWCollarEdge S (B.point (B.first e)) (B.point (B.last e))
  disk_eq : cylindrical.rendition.disk = B.disk
  vortex_eq : cylindrical.vortex = B.vortex
  point_eq : cylindrical.rendition.dec.drawing.point = B.point
  cells_eq : cylindrical.rendition.dec.cells = insert B.vortex (range fun e => (edge e).cell)
  society_eq : cylindrical.rendition.dec.cellSubgraph B.vortex = B.society
  edge_cell_eq : ∀ e, cylindrical.rendition.dec.cellSubgraph (edge e).cell = B.edgeGraph e
  edge_boundary_eq : ∀ e, cylindrical.rendition.dec.boundary (edge e).cell = {B.first e,B.last e}
  edge_line_eq : ∀ e, cylindrical.rendition.dec.drawing.line e.val = (edge e).line
  edge_cell_inj : Injective fun e => (edge e).cell
  nodes_eq : cylindrical.rendition.dec.nodes = {x | B.point x ∉ discInt B.vortex}
  regions : ∀ e, (edge e).region ⊆ B.disk ∧ B.line e ⊆ (edge e).region ∧
    (edge e).region ∩ (B.vortex ∪ range B.point) ⊆ {B.point (B.first e),B.point (B.last e)}
  region_meet : Pairwise fun e f => (edge e).region ∩ (edge f).region ⊆
    {B.point (B.first e),B.point (B.last e)} ∩ {B.point (B.first f),B.point (B.last f)}
  chosen : ∀ e Δ, cycleDisk e = some Δ →
    (edge e).Traces (B.line e) ∧ (edge e).region ⊆ Δ ∧
      ∃ p ∈ discBd (edge e).cell \ {B.point (B.first e),B.point (B.last e)}, ∃ T : Set S,
        IsClosedDisc T ∧ T ⊆ (edge e).region ∧
        let A := connectedComponentIn
          (discBd (edge e).cell \ {B.point (B.first e),B.point (B.last e)}) p
        (edge e).cell ∩ T = closure A ∧ discBd T = closure A ∪ B.line e ∧
          cylindrical.tieBreaker (edge e).cell = A

/-- Refit a literal collar and select all its prescribed tie-breakers
simultaneously. Every newly fitted edge cell has two boundary nodes. -/
theorem exists_refitted [T2Space S] [Finite V] (hS : IsClosedSurface S)
    (cycleDisk : B.Edge → Option (Set S))
    (hTrace : ∀ e Δ, cycleDisk e = some Δ →
      IsClosedDisc Δ ∧ Δ ⊆ B.disk ∧ B.line e ⊆ discBd Δ) :
    Nonempty (B.Refitted cycleDisk) := by
  classical
  obtain ⟨E,D,hPoint,hCells,hVortex,hGraph,hLine,hRegion,hMeet,hFit⟩ :=
    B.exists_refitted_decomposition hS cycleDisk hTrace
  have hRegionMeet (e : B.Edge) : (E e).region ∩ range B.point ⊆
      {B.point (B.first e),B.point (B.last e)} :=
    (inter_subset_inter_right _ subset_union_right).trans (hRegion e).2.2
  have hInteriorNo (e : B.Edge) :
      Disjoint (discInt (E e).cell) (range B.point) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hr
    exact hp.2 ((E e).ends_cell_boundary (hRegionMeet e ⟨(E e).cell_in_region hp.1,hr⟩))
  have hInj : Injective (fun e => (E e).cell) := by
    intro e f h
    by_contra hne
    change (E e).cell = (E f).cell at h
    obtain ⟨p,hp⟩ := (E e).cell_closed.nonempty_discInt
    have hEnds := (hMeet hne ⟨(E e).cell_in_region hp.1,(E f).cell_in_region (h ▸ hp.1)⟩).1
    exact hp.2 ((E e).ends_cell_boundary hEnds)
  have hBoundary (e : B.Edge) : D.boundary (E e).cell = {B.first e,B.last e} := by
    ext x
    change D.drawing.point x ∈ discBd (E e).cell ↔ _
    rw [hPoint]
    constructor
    · intro hx
      exact (hRegionMeet e ⟨(E e).cell_in_region (discBd_subset _ hx),mem_range_self _⟩).imp
        (fun h => B.point.injective h) (fun h => B.point.injective h)
    · rintro (rfl | rfl)
      · exact (E e).ends_cell_boundary (Or.inl rfl)
      · exact (E e).ends_cell_boundary (Or.inr rfl)
  have hContactImage (e : B.Edge) : D.drawing.point '' D.boundary (E e).cell =
      {B.point (B.first e),B.point (B.last e)} := by
    rw [hBoundary,hPoint,image_insert_eq,image_singleton]
  have hNodes : D.nodes = {x | B.point x ∉ discInt B.vortex} := by
    ext x
    constructor
    · intro hx
      exact hPoint ▸ hx B.vortex (hCells.symm ▸ Or.inl rfl)
    · intro hx C hC hInt
      rcases hCells ▸ hC with rfl | ⟨e,rfl⟩
      · exact hx (hPoint ▸ hInt)
      · exact Set.disjoint_left.mp (hInteriorNo e) (hPoint ▸ hInt) (mem_range_self _)
  have hCellsLe (C : Set S) (hC : C ∈ D.cells) : C ⊆ B.disk := by
    rcases hCells ▸ hC with rfl | ⟨e,rfl⟩
    · exact B.vortex_inside
    · exact (E e).cell_in_region.trans (hRegion e).1
  have hDraw : D.drawing.support ⊆ B.disk := by
    rintro p (⟨x,rfl⟩ | hp)
    · exact hPoint.symm ▸ B.point_inside x
    · obtain ⟨e,he⟩ := mem_iUnion.mp hp
      by_cases h : e.val ∈ B.society.edgeSet
      · obtain ⟨⟨x,y⟩,hEdge⟩ := e
        have hA : (D.cellSubgraph B.vortex).Adj x y := by rw [hVortex]; exact h
        obtain ⟨f,hf,hf'⟩ := hA
        have hEq : f = (⟨s(x,y),hEdge⟩ : G.edgeSet) := Subtype.ext hf'
        exact B.vortex_inside ((hEq ▸ hf) he)
      · let f : B.Edge := ⟨e,h⟩
        have hf : D.drawing.line e ⊆ B.disk := (hLine f).symm ▸
          ((E f).line_in_cell.trans ((E f).cell_in_region.trans (hRegion f).1))
        exact hf he
  obtain ⟨Ω,R,hD,hDisk⟩ := D.exists_disc_rendition hS B.disk_closed hDraw hCellsLe
  subst D
  let preferred (C : Set S) := ∃ e Δ, C = (E e).cell ∧ cycleDisk e = some Δ
  have hChoose (C : Set S) (hC : C ∈ R.dec.cells) :
      ∃ p ∈ discBd C \ (R.dec.drawing.point '' R.dec.boundary C),
        ∀ e Δ, C = (E e).cell → cycleDisk e = some Δ → ∃ T : Set S,
          IsClosedDisc T ∧ T ⊆ (E e).region ∧
            let X := connectedComponentIn
              (discBd (E e).cell \ {B.point (B.first e),B.point (B.last e)}) p
            (E e).cell ∩ T = closure X ∧ discBd T = closure X ∪ B.line e := by
    by_cases hPref : preferred C
    · obtain ⟨e,Δ,rfl,he⟩ := hPref
      obtain ⟨p,hp,T,hT,hSub,hInt,hBd⟩ := (hFit e Δ he).1.2.2
      refine ⟨p,(hContactImage e).symm ▸ hp,?_⟩
      intro f Γ hf _
      obtain rfl := hInj hf
      exact ⟨T,hT,hSub,hInt,hBd⟩
    · have hInf := isOArc_infinite (R.dec.closedDisc C hC).isOArc_discBd
      obtain ⟨p,hp,hn⟩ := hInf.exists_notMem_finite ((Set.toFinite (R.dec.boundary C)).image R.dec.drawing.point)
      exact ⟨p,⟨hp,hn⟩,fun e Δ he h => (hPref ⟨e,Δ,he,h⟩).elim⟩
  let tie (C : Set S) : Set S := if hC : C ∈ R.dec.cells then
    connectedComponentIn (discBd C \ (R.dec.drawing.point '' R.dec.boundary C))
      ((hChoose C hC).choose) else ∅
  let cyl : TWCylindricalRendition (S := S) G Ω := {
    rendition := R
    vortex := B.vortex
    vortex_mem := hCells.symm ▸ Or.inl rfl
    isVortex := by
      change 4 ≤ (R.dec.boundary B.vortex).ncard
      unfold TWDecomposition.boundary TWDecomposition.discVertices
      rw [hPoint]
      exact B.vortex_size
    only_vortex := by
      intro C hC hv
      rcases hCells ▸ hC with h | ⟨e,rfl⟩
      · exact h
      · change 4 ≤ (R.dec.boundary (E e).cell).ncard at hv
        rw [hBoundary,ncard_pair (B.edge_end_ne e)] at hv
        omega
    tieBreaker := tie
    tieBreaker_component := fun C hC _ =>
      ⟨(hChoose C hC).choose,(hChoose C hC).choose_spec.1,dite_eq_left hC⟩ }
  refine ⟨⟨Ω,cyl,E,hDisk,rfl,hPoint,hCells,hVortex,hGraph,hBoundary,hLine,hInj,hNodes,hRegion,hMeet,?_⟩⟩
  intro e Δ he
  let C := (E e).cell
  have hC : C ∈ R.dec.cells := hCells.symm ▸ Or.inr (mem_range_self e)
  let p := (hChoose C hC).choose
  have hP : p ∈ discBd C \ {B.point (B.first e),B.point (B.last e)} :=
    hContactImage e ▸ (hChoose C hC).choose_spec.1
  obtain ⟨T,hT,hSub,hInt,hBd⟩ := (hChoose C hC).choose_spec.2 e Δ rfl he
  refine ⟨(hFit e Δ he).1,(hFit e Δ he).2,p,hP,T,hT,hSub,hInt,hBd,?_⟩
  change tie C = _
  have hTie : tie C = connectedComponentIn
      (discBd C \ (R.dec.drawing.point '' R.dec.boundary C)) p := dite_eq_left hC
  rw [hTie,hContactImage]

/-- Depth of the original society with the cyclic order of its labelled
vortex boundary. -/
def DepthAtMost (d : ℕ) : Prop :=
  ∃ Ω : CyclicPerm B.society.verts,
    Ω.bar = (B.point ∘ Subtype.val) ⁻¹' discBd B.vortex ∧
    GM14.IsNaturalOrderFrom (B.point ∘ Subtype.val) Ω (discBd B.vortex) ∧
    twDepthAtMost B.society.coe Ω d

/-- Refitting the collar cells leaves the vortex graph and its depth
exactly as before. -/
theorem Refitted.depthAtMost {cycleDisk : B.Edge → Option (Set S)}
    (F : B.Refitted cycleDisk) {d : ℕ} (h : B.DepthAtMost d) :
    F.cylindrical.rendition.dec.VortexDepthAtMost F.cylindrical.vortex d := by
  let D := F.cylindrical.rendition.dec
  have transport (H : G.Subgraph) (hH : D.cellSubgraph B.vortex = H)
      (hDepth : ∃ Ω : CyclicPerm H.verts,
        Ω.bar = (B.point ∘ Subtype.val) ⁻¹' discBd B.vortex ∧
        GM14.IsNaturalOrderFrom (B.point ∘ Subtype.val) Ω (discBd B.vortex) ∧
        twDepthAtMost H.coe Ω d) : D.VortexDepthAtMost B.vortex d := by
    subst H
    obtain ⟨Ω,hBar,hOrder,hDepth⟩ := hDepth
    refine ⟨Ω,?_,?_,(D.cellSubgraph B.vortex).coe,fun _ _ => Iff.rfl,hDepth⟩
    · change Ω.bar = (D.drawing.point ∘ Subtype.val) ⁻¹' discBd B.vortex
      rw [show D.drawing.point = B.point from F.point_eq]
      exact hBar
    · rw [show D.drawing.point = B.point from F.point_eq]
      exact hOrder
  rw [F.vortex_eq]
  exact transport B.society F.society_eq h

end TWVortexCollar

end Paper2.Surfaces
