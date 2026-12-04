module

public import Paper2.Surfaces.TWLiteralNest
public import Paper2.ExtTW2022.CleanCells
import Mathlib.Data.DFinsupp.WellFounded

/-! Fit the cells of each literal cycle on its own inside, then crop
along the final cycle of the nest. -/

@[expose] public section

namespace Paper2.Surfaces.TWVortexCollar

open GraphMinor Surface SimpleGraph Set Function Paper2.ExtTW2022
open TWCylindricalRendition

variable {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}
  {B : TWVortexCollar S V G}

/-- The host edge of a dart of a literal cycle. -/
def LiteralCycle.edgeAt (C : B.LiteralCycle) (i : Fin C.walk.length) : B.Edge :=
  let d := dartAt C.walk i
  let e : G.edgeSet := ⟨d.edge,d.edge_mem⟩
  ⟨e,C.outside e (by
    rw [Walk.edges_eq_map_darts]
    exact List.mem_map.mpr ⟨d,List.getElem_mem _,rfl⟩)⟩

omit [T2Space S] in
theorem LiteralCycle.edgeAt_mem (C : B.LiteralCycle) (i : Fin C.walk.length) :
    (C.edgeAt i).val.val ∈ C.walk.edges := by
  rw [Walk.edges_eq_map_darts]
  exact List.mem_map.mpr ⟨dartAt C.walk i,List.getElem_mem _,rfl⟩

omit [T2Space S] in
theorem LiteralCycle.edgeAt_injective (C : B.LiteralCycle) : Injective C.edgeAt := by
  intro i j h
  let f : Fin C.walk.length ↪ Fin C.walk.edges.length :=
    ⟨Fin.cast C.walk.length_edges.symm,Fin.cast_injective _⟩
  have hEdge (k) : (C.edgeAt k).val.val = C.walk.edges.get (f k) := by
    exact Walk.edge_getElem_darts _
  apply f.injective
  apply List.nodup_iff_injective_get.mp C.isCycle.isCircuit.isTrail.edges_nodup
  exact (hEdge i).symm.trans ((congrArg (fun e : B.Edge => e.val.val) h).trans (hEdge j))

omit [T2Space S] in
theorem LiteralCycle.rim_eq_iUnion (C : B.LiteralCycle) :
    discBd C.disk = ⋃ i, B.line (C.edgeAt i) := by
  rw [C.rim_eq]
  ext p
  constructor
  · intro hp
    obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hp
    rw [Walk.edges_eq_map_darts] at he
    obtain ⟨d,hd,hde⟩ := List.mem_map.mp he
    obtain ⟨j,hj,hd'⟩ := List.mem_iff_getElem.mp hd
    let i : Fin C.walk.length := ⟨j,C.walk.length_darts ▸ hj⟩
    have hEq : C.edgeAt i = e := Subtype.ext (Subtype.ext
      ((show (dartAt C.walk i).edge = d.edge from congrArg Dart.edge hd').trans hde))
    exact mem_iUnion.mpr ⟨i,hEq.symm ▸ hp⟩
  · intro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion₂.mpr ⟨C.edgeAt i,C.edgeAt_mem i,hi⟩

/-- The two orientations of an edge cell have the same territory and
the same two endpoints as a set. -/
def _root_.Paper2.Surfaces.TWCollarEdge.withEnds {a b u v : S}
    (E : TWCollarEdge S a b) (h : ({a,b} : Set S) = {u,v})
    (hLine : IsLineWithEnds E.line u v) : TWCollarEdge S u v :=
  ⟨E.cell,E.region,E.line,E.region_closed,E.cell_closed,E.cell_in_region,
    h ▸ E.ends_cell_boundary,hLine,E.line_in_cell,E.line_boundary.trans h⟩

omit [T2Space S] in
private theorem TWCollarEdge.traces_withEnds {a b u v : S} (E : TWCollarEdge S a b)
    (h : ({a,b} : Set S) = {u,v}) (hLine : IsLineWithEnds E.line u v) (L : Set S) :
    E.Traces L → (E.withEnds h hLine).Traces L := by
  unfold TWCollarEdge.Traces
  simp only [TWCollarEdge.withEnds,← h]
  exact id

/-- A refit of the cells of a literal cycle gives a grounded cycle
using that exact rim, with all its strips inside the literal disc. -/
theorem Refitted.exists_grounded_cycle {cycleDisk : B.Edge → Option (Set S)}
    (F : B.Refitted cycleDisk) (C : B.LiteralCycle)
    (hChoice : ∀ i, cycleDisk (C.edgeAt i) = some C.disk) :
    ∃ M : F.cylindrical.GroundedCycle, M.trace = discBd C.disk ∧
      M.vertices = twWalkVertices C.walk ∧ (∀ i, (M.path i).length = 1) ∧ M.FitsCrop C.disk := by
  let R := F.cylindrical
  let e := C.edgeAt
  let d := dartAt C.walk
  have hPoint (x : V) : R.point x = B.point x := congrFun (congrArg DFunLike.coe F.point_eq) x
  have hLabel (i) : s(B.first (e i),B.last (e i)) = s((d i).fst,(d i).snd) :=
    (B.label (e i)).symm
  have hPair (i) : ({B.point (B.first (e i)),B.point (B.last (e i))} : Set S) =
      {R.point (d i).fst,R.point (d i).snd} := by
    rw [hPoint,hPoint]
    rcases Sym2.eq_iff.mp (hLabel i) with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · rw [hu,hv]
    · rw [hu,hv,pair_comm]
  have hLine (i) : IsLineWithEnds (F.edge (e i)).line (R.point (d i).fst) (R.point (d i).snd) := by
    rw [hPoint,hPoint]
    rcases Sym2.eq_iff.mp (hLabel i) with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact hu ▸ hv ▸ (F.edge (e i)).line_arc
    · exact hu ▸ hv ▸ (F.edge (e i)).line_arc.symm
  let E (i : Fin C.walk.length) := (F.edge (e i)).withEnds (hPair i) (hLine i)
  have hTrace (i) : (E i).Traces (B.line (e i)) :=
    TWCollarEdge.traces_withEnds (F.edge (e i)) (hPair i) (hLine i) _
      (F.chosen (e i) C.disk (hChoice i)).1
  have hCell (i) : (E i).cell ∈ R.rendition.dec.cells := by
    rw [F.cells_eq]
    exact Or.inr ⟨e i,rfl⟩
  have hTwo (i) : (R.rendition.dec.boundary (E i).cell).ncard = 2 := by
    change (F.cylindrical.rendition.dec.boundary (F.edge (e i)).cell).ncard = 2
    rw [F.edge_boundary_eq,ncard_pair (B.edge_end_ne (e i))]
  have hNode (i) : (d i).fst ∈ R.rendition.dec.nodes := by
    rw [F.nodes_eq]
    have hp : B.point (d i).fst ∈ ({B.point (B.first (e i)),B.point (B.last (e i))} : Set S) := by
      rw [hPair,hPoint]
      exact Or.inl rfl
    intro h
    apply Set.disjoint_left.mp (B.line_vortex (e i)) _ h
    exact hp.elim (fun h => h.symm ▸ (B.arc (e i)).left_mem)
      (fun h => h.symm ▸ (B.arc (e i)).right_mem)
  have hEdge (i) : R.rendition.dec.drawing.line ⟨(d i).edge,(d i).edge_mem⟩ ⊆ (E i).cell :=
    (F.edge_line_eq (e i)).symm ▸ (E i).line_in_cell
  have hOther (i) (Δ) (hΔ : Δ ∈ R.rendition.dec.cells) (hNe : Δ ≠ (E i).cell) :
      (E i).region ∩ Δ ⊆ {R.point (d i).fst,R.point (d i).snd} := by
    rw [← hPair]
    rw [F.cells_eq] at hΔ
    rcases hΔ with rfl | ⟨f,rfl⟩
    · exact (inter_subset_inter_right _ subset_union_left).trans (F.regions (e i)).2.2
    · have h : e i ≠ f := fun h => hNe (congrArg (fun g => (F.edge g).cell) h.symm)
      exact (inter_subset_inter_right _ (F.edge f).cell_in_region).trans
        ((F.region_meet h).trans inter_subset_left)
  have hPoints (i) :
      (E i).region ∩ range R.point ⊆ {R.point (d i).fst,R.point (d i).snd} := by
    change (F.edge (e i)).region ∩ range R.point ⊆ _
    rw [← hPair,show R.point = B.point from F.point_eq]
    exact (inter_subset_inter_right _ subset_union_right).trans (F.regions (e i)).2.2
  have hMeet : Pairwise fun i j => (E i).region ∩ (E j).region ⊆
      {R.point (d i).fst,R.point (d i).snd} ∩ {R.point (d j).fst,R.point (d j).snd} := by
    intro i j h
    rw [← hPair,← hPair]
    exact F.region_meet (C.edgeAt_injective.ne h)
  have hEnds (i) : IsLineWithEnds (B.line (e i)) (R.point (d i).fst) (R.point (d i).snd) := by
    rw [hPoint,hPoint]
    rcases Sym2.eq_iff.mp (hLabel i) with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact hu ▸ hv ▸ B.arc (e i)
    · exact hu ▸ hv ▸ (B.arc (e i)).symm
  obtain ⟨M,hM,hV,hOne,hFits⟩ := R.exists_groundedCycle_of_edge_traces C.walk C.isCycle
    E (fun i => B.line (e i)) hTrace hCell hTwo hNode hEdge
    ((F.edge_cell_inj.comp C.edgeAt_injective) : Injective fun i => (E i).cell)
    (fun i => F.disk_eq.symm ▸ (F.regions (e i)).1) hOther hPoints hMeet hEnds (by
      intro i
      rw [← hPair]
      exact (F.chosen (e i) C.disk (hChoice i)).2.2)
  exact ⟨M,hM.trans C.rim_eq_iUnion.symm,hV,hOne,
    hFits C.disk (fun i => (F.chosen (e i) C.disk (hChoice i)).2.1)⟩

/-- Assign each edge of a literal nest to its own cycle disc. -/
noncomputable def LiteralNest.cycleDisk {n : ℕ} (N : B.LiteralNest n) (e : B.Edge) :
    Option (Set S) :=
  open Classical in
  if h : ∃ i, e.val.val ∈ (N.cycle i).walk.edges then some (N.cycle h.choose).disk else none

omit [T2Space S] in
theorem LiteralNest.cycleDisk_eq {n : ℕ} (N : B.LiteralNest n) (i : Fin n) (e : B.Edge)
    (he : e.val.val ∈ (N.cycle i).walk.edges) : N.cycleDisk e = some (N.cycle i).disk := by
  classical
  have h : ∃ j, e.val.val ∈ (N.cycle j).walk.edges := ⟨i,he⟩
  have hMeet (j : Fin n) (hj : e.val.val ∈ (N.cycle j).walk.edges) :
      B.first e ∈ twWalkVertices (N.cycle j).walk :=
    ((N.cycle j).walk.mem_support_iff_exists_mem_edges_of_not_nil
      (N.cycle j).isCycle.not_nil).mpr ⟨e.val.val,hj, (B.label e).symm ▸ Sym2.mem_mk_left _ _⟩
  have hi : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (N.disjoint hne) (hMeet h.choose h.choose_spec) (hMeet i he)
  unfold cycleDisk
  rw [dite_eq_left h,hi]

/-- Every literal nest has a refit whose last disc gives an edge-owned
crop. Its trace discs, rim vertices and vortex depth are inherited. -/
theorem LiteralNest.exists_prepared [Finite V] (hS : IsClosedSurface S)
    {n θ : ℕ} (N : B.LiteralNest (n+1)) (hDepth : B.DepthAtMost θ) :
    ∃ (F : B.Refitted N.cycleDisk) (M : F.cylindrical.Nest (n+1))
      (L : TWCroppedNest hS F.cylindrical.rendition.dec (n+1)),
      (∀ i, M.disk i = (N.cycle i).disk ∧ L.nest.disk i = (N.cycle i).disk) ∧
      L.disk = (N.cycle (Fin.last n)).disk ∧
      L.cylindrical.vortex = F.cylindrical.vortex ∧
      L.cylindrical.tieBreaker = F.cylindrical.tieBreaker ∧
      L.cylindrical.rendition.dec.VortexDepthAtMost L.cylindrical.vortex θ := by
  have hTrace (e : B.Edge) (Δ : Set S) (he : N.cycleDisk e = some Δ) :
      IsClosedDisc Δ ∧ Δ ⊆ B.disk ∧ B.line e ⊆ discBd Δ := by
    classical
    unfold cycleDisk at he
    split at he
    next h =>
      obtain rfl := Option.some.inj he
      exact ⟨(N.cycle _).disk_closed,(N.cycle _).disk_le,by
        rw [(N.cycle h.choose).rim_eq]
        exact le_iSup₂ (f := fun e (_ : e.val.val ∈ (N.cycle h.choose).walk.edges) =>
          B.line e) e h.choose_spec⟩
    next _ => cases he
  obtain ⟨F⟩ := B.exists_refitted hS N.cycleDisk hTrace
  have hCycle (i : Fin (n+1)) :
      ∃ M : F.cylindrical.GroundedCycle, M.trace = discBd (N.cycle i).disk ∧
        M.vertices = twWalkVertices (N.cycle i).walk ∧ (∀ j, (M.path j).length = 1) ∧
        M.FitsCrop (N.cycle i).disk :=
    F.exists_grounded_cycle (N.cycle i)
      (fun j => N.cycleDisk_eq i _ ((N.cycle i).edgeAt_mem j))
  choose cycle hRim hVertices hOne hFits using hCycle
  let M : F.cylindrical.Nest (n+1) := {
    cycle := cycle
    disk := fun i => (N.cycle i).disk
    disk_closed := fun i => (N.cycle i).disk_closed
    disk_le := fun i => F.disk_eq.symm ▸ (N.cycle i).disk_le
    surrounds := fun i => F.vortex_eq.symm ▸ (N.cycle i).surrounds
    trace := fun i => (hRim i).symm
    disjoint := by
      intro i j h
      rw [hVertices,hVertices]
      exact N.disjoint h
    nested := N.nested }
  have hFitted (i) : (M.cycle i).FitsCrop (M.disk (Fin.last n)) := by
    have hSub : (N.cycle i).disk ⊆ (N.cycle (Fin.last n)).disk :=
      N.nested.monotone (Fin.le_last i)
    refine ⟨fun j => ((hFits i).1 j).trans hSub,?_⟩
    intro j
    obtain ⟨T,hT,hIn,hB,hC,hP⟩ := (hFits i).2 j
    exact ⟨T,hT,hIn.trans hSub,hB,hC,hP⟩
  have hOuterRim := (M.cycle (Fin.last n)).vertices_eq_boundary_of_single_edges
    (hOne (Fin.last n)) (M.trace (Fin.last n))
  obtain ⟨L,hDisk,hDiscs,hVortex,hTie,hDepth'⟩ :=
    F.cylindrical.exists_prepared_crop hS M hFitted hOuterRim (Refitted.depthAtMost B F hDepth)
  exact ⟨F,M,L,fun i => ⟨rfl,hDiscs i⟩,hDisk,hVortex,hTie,hDepth'⟩

omit [T2Space S] in
/-- Every cell of the refitted collar outside its vortex carries a single edge. -/
private theorem Refitted.hasCleanCells {cycleDisk : B.Edge → Option (Set S)}
    (F : B.Refitted cycleDisk) : HasCleanCells F.cylindrical := by
  intro C hC hV
  rw [F.cells_eq] at hC
  rcases hC with (rfl | ⟨e,rfl⟩)
  · exact (hV F.vortex_eq.symm).elim
  apply isCleanCell_of_subsingleton_edges
  have hEdge (f : G.edgeSet)
      (hf : f ∈ F.cylindrical.rendition.dec.cellEdges (F.edge e).cell) : f = e.val := by
    apply Subtype.ext
    have h : f.val ∈ (F.cylindrical.rendition.dec.cellSubgraph (F.edge e).cell).edgeSet := by
      obtain ⟨⟨x,y⟩,hxy⟩ := f
      exact Subgraph.mem_edgeSet.mpr ⟨⟨s(x,y),hxy⟩,hf,rfl⟩
    rw [F.edge_cell_eq,B.edgeGraph_edges] at h
    exact h
  exact fun f hf g hg => (hEdge f hf).trans (hEdge g hg).symm

/-- A least literal nest gives a clean crop with a minimal grounded nest.
A smaller grounded nest would lift and normalise to a smaller literal
nest in the fixed collar with the same closed-node counts. -/
theorem exists_minimal_crop [Finite V] (hS : IsClosedSurface S)
    {n θ : ℕ} (hDepth : B.DepthAtMost θ)
    (hNest : Nonempty (B.LiteralNest (n+1))) :
    ∃ (N : B.LiteralNest (n+1)) (F : B.Refitted N.cycleDisk)
      (L : TWCroppedNest hS F.cylindrical.rendition.dec (n+1)),
      L.disk = (N.cycle (Fin.last n)).disk ∧
      HasCleanCells L.cylindrical ∧ L.cylindrical.rendition.dec.cells.Finite ∧
      L.cylindrical.rendition.dec.VortexDepthAtMost L.cylindrical.vortex θ ∧
      ∀ Y : L.cylindrical.Nest (n+1), ¬ Y.Smaller L.nest := by
  let count (N : B.LiteralNest (n+1)) (i : Fin (n+1)) :=
    ({x | B.point x ∉ discInt B.vortex} ∩ B.point ⁻¹' (N.cycle i).disk).ncard
  have hWF : WellFounded (InvImage (· < ·) (fun N => toLex (count N))) :=
    InvImage.wf _ wellFounded_lt
  obtain ⟨N,_,hMin⟩ := hWF.has_min univ ⟨hNest.some,mem_univ _⟩
  obtain ⟨F,M,L,hDiscs,hDisk,hVortex,hTie,hDepth'⟩ := N.exists_prepared hS hDepth
  have hFinite : F.cylindrical.rendition.dec.cells.Finite := by
    rw [F.cells_eq]
    exact (Set.finite_range _).insert _
  refine ⟨N,F,L,hDisk,?_,L.finite_cells hFinite,hDepth',?_⟩
  · intro C hC hNe
    rw [L.decomposition] at hC ⊢
    exact isCleanCell_crop hS L.closed L.noose
      (F.hasCleanCells C hC.1 (hVortex ▸ hNe))
  intro Y hLess
  have hLe : L.disk ⊆ F.cylindrical.rendition.disk :=
    hDisk.symm ▸ F.disk_eq.symm ▸ (N.cycle (Fin.last n)).disk_le
  have hTrace : discBd L.disk = (M.cycle (Fin.last n)).trace := by
    rw [hDisk,← (hDiscs (Fin.last n)).1,M.trace]
  obtain ⟨Z,hZ⟩ :=
    L.exists_nest_lift F.cylindrical Y hLe hVortex (fun Δ _ _ => congrFun hTie Δ) _ hTrace
  obtain ⟨N',hN'⟩ := Refitted.exists_literal_nest B hS F Z
  have hCount (i) : L.nest.nodeCount i = count N i := by
    rw [L.nodeCount_of_crop,F.nodes_eq,(hDiscs i).2]
    unfold count TWDecomposition.discVertices
    rw [F.point_eq]
  have hCount' (i) : Y.nodeCount i = count N' i := by
    rw [L.nodeCount_of_crop,← (hZ i).1,F.nodes_eq]
    unfold count
    rw [hN' i]
  obtain ⟨i,hi,heq⟩ := hLess
  apply hMin N' (mem_univ _)
  change toLex (count N') < toLex (count N)
  exact ⟨i,fun j hj => (hCount' j).symm.trans ((heq j hj).trans (hCount j)),
    (hCount' i).symm.trans_lt (hi.trans_eq (hCount i))⟩

end Paper2.Surfaces.TWVortexCollar
