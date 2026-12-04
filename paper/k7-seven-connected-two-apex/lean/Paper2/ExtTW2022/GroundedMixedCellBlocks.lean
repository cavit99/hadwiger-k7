module

public import Paper2.ExtTW2022.GroundedCircuitExpansion
public import Paper2.ExtTW2022.CyclicCellBlocks
import Paper2.ExtTW2022.CellPathSections
import Paper2.Surfaces.TWCrop
import GraphMinor.GM11.CircuitRegions
import GraphMinor.GM11.Ties
import GraphMinor.GM14.Section6c
import GraphMinor.Surface.DiscArcs

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

/-- Every drawn edge has an interior point outside the set of vertex images. -/
theorem edge_has_nondrawn_point {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} (D : TWCrossingDrawing S G) (e : G.edgeSet) :
    ∃ p ∈ D.line e, p ∉ range D.point := by
  obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective e.val
  obtain ⟨p, hp, hEnds⟩ := GM14.IsLineWithEnds.nonempty_sdiff_pair (D.ends e he.symm)
  refine ⟨p, hp, ?_⟩
  rintro ⟨x, rfl⟩
  have hx := (D.line_vertices e x).mp hp
  rw [← he] at hx
  exact hEnds ((Sym2.mem_iff.mp hx).imp (congrArg D.point) (congrArg D.point))

/-- Group the lift of an enclosing mixed circuit into its original cells.
The rotation preserves both directions of the correspondence with the
mixed edges, including the full old paths for exterior virtual edges. -/
theorem exists_cell_blocks_of_mixed_circuit {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) {D L : Set S} (hD : IsClosedDisc D) (hC : discBd D = C.trace)
    (B : Drawing S) (hB : B.IsCircuit) (hL : IsClosedDisc L) (hLD : L ⊆ D)
    (hLB : discBd L = B.U) (hVL : R.vortex ⊆ L) (hBV : B.V ⊆ range R.point)
    (hBE : ∀ A ∈ B.E, (∃ i, ¬ C.cell i ⊆ D ∧ closure A = C.arc i) ∨
      ∃ e : G.edgeSet, closure A = R.rendition.dec.drawing.line e) :
    ∃ (cell : G.edgeSet → Set S) (u : V) (W : G.Walk u u), W.IsCycle ∧
      Nonempty (CycleCellBlocks R.rendition.dec cell W) ∧
      (∀ e, cell e ∈ R.rendition.dec.cells ∧ e ∈ R.rendition.dec.cellEdges (cell e)) ∧
      (∀ e E, E ∈ R.rendition.dec.cells → e ∈ R.rendition.dec.cellEdges E → cell e = E) ∧
      (∀ e, R.rendition.dec.drawing.line e ⊆ D → cell e ⊆ D) ∧
      (∀ e ∈ W.edges, (∃ A ∈ B.E, ∃ f : G.edgeSet, f.val = e ∧
          closure A = R.rendition.dec.drawing.line f) ∨
        ∃ A ∈ B.E, ∃ i, ¬ C.cell i ⊆ D ∧ closure A = C.arc i ∧ e ∈ (C.path i).edges) ∧
      ∀ A ∈ B.E, (∃ i, ¬ C.cell i ⊆ D ∧ closure A = C.arc i ∧
        (C.path i).edgeSet ⊆ W.edgeSet) ∨
        ∃ e : G.edgeSet, closure A = R.rendition.dec.drawing.line e ∧ e.val ∈ W.edgeSet := by
  classical
  let dec := R.rendition.dec
  let drawing := dec.drawing
  have hBIn : B.U ⊆ D := hLB ▸ (discBd_subset L).trans hLD
  obtain ⟨x, q, hq, hForward, hBackward⟩ := exists_graph_cycle_of_mixed_circuit
    hS C hD hC B hB hBIn hBV hBE
  choose cell hCellMem hCellEdge using exists_cell_of_edge dec
  have hUnique (e : G.edgeSet) (E : Set S) (hE : E ∈ dec.cells) (he : e ∈ dec.cellEdges E) :
      cell e = E := by
    by_contra hne
    obtain ⟨p, hp, hpNot⟩ := edge_has_nondrawn_point drawing e
    exact hpNot (dec.meet_vertices (hCellMem e) hE hne ⟨hCellEdge e hp, he hp⟩)
  have hCellIn (e : G.edgeSet) (he : drawing.line e ⊆ D) : cell e ⊆ D := by
    apply (dec.cell_in_crop_or_int_disjoint hS hD (hCellMem e)
      (hC ▸ C.trace_off_cell_interior (hCellMem e))).resolve_right
    intro hDis
    obtain ⟨p, hp, hpNot⟩ := edge_has_nondrawn_point drawing e
    have hpS : p ∈ R.support := Or.inr (mem_iUnion.mpr ⟨e, hp⟩)
    have hpBd : p ∉ discBd (cell e) := fun h => hpNot (dec.boundary_vertices _ (hCellMem e) ⟨h, hpS⟩)
    exact Set.disjoint_left.mp hDis ⟨hCellEdge e hp, hpBd⟩ (he hp)
  have hRawIn (A : Set S) (hA : A ∈ B.E) (e : G.edgeSet) (he : closure A = drawing.line e) :
      cell e ⊆ D := hCellIn e (he ▸ (B.closure_subset_U hA).trans hBIn)
  have hRawSmall (A : Set S) (hA : A ∈ B.E) (e : G.edgeSet) (he : closure A = drawing.line e) :
      ¬ dec.IsVortex (cell e) := by
    intro hLarge
    have hEq : cell e = R.vortex := R.only_vortex _ (hCellMem e) hLarge
    obtain ⟨p, hp, hpNot⟩ := edge_has_nondrawn_point drawing e
    have hpS : p ∈ R.support := Or.inr (mem_iUnion.mpr ⟨e, hp⟩)
    have hpV : p ∈ discInt R.vortex := ⟨hEq ▸ hCellEdge e hp, fun h =>
      hpNot (dec.boundary_vertices _ R.vortex_mem ⟨h, hpS⟩)⟩
    have hpL := discInt_mono (fun s => (hS.2.2 s).isManifoldPoint)
      (dec.closedDisc _ R.vortex_mem) hVL hpV
    exact hpL.2 (hLB.symm ▸ B.closure_subset_U hA (he.symm ▸ hp))
  have hFit (e : G.edgeSet) (he : e.val ∈ q.edges) :
      cell e ∈ dec.cells ∧ e ∈ dec.cellEdges (cell e) ∧ ¬ dec.IsVortex (cell e) := by
    refine ⟨hCellMem e, hCellEdge e, ?_⟩
    rcases hForward e.val he with ⟨A, hA, f, hf, hArc⟩ | ⟨A, hA, i, hi, hArc, hEdge⟩
    · have hEq : f = e := Subtype.ext hf
      exact hEq ▸ hRawSmall A hA f hArc
    · rw [hUnique e _ (C.cell_mem i) (C.path_in_cell i e hEdge)]
      exact C.cell_small i
  have hCover {p : S} (hp : p ∈ B.U) : ∃ A ∈ B.E, p ∈ closure A := by
    rw [Drawing.U_eq] at hp
    rcases hp with h | h
    · exact GM11.exists_edge_at_vertex hB h
    · obtain ⟨A, hA, hpA⟩ := mem_iUnion₂.mp h
      exact ⟨A, hA, hpA⟩
  have hArc := GM14.isOArc_of_isCircuit hB
  have hTwo : ∃ e f : G.edgeSet, e.val ∈ q.edges ∧ f.val ∈ q.edges ∧ cell e ≠ cell f := by
    by_contra hOnly
    have hSame (e f : G.edgeSet) (he : e.val ∈ q.edges) (hf : f.val ∈ q.edges) : cell e = cell f :=
      Classical.byContradiction fun h => hOnly ⟨e, f, he, hf, h⟩
    obtain ⟨s, hs⟩ := q.edges.exists_mem_of_ne_nil (Walk.edges_eq_nil.not.mpr hq.not_nil)
    let f : G.edgeSet := ⟨s, q.edges_subset_edgeSet hs⟩
    let K := cell f
    have hVirtual (i : Fin C.blocks) (he : (C.path i).edgeSet ⊆ q.edgeSet) : C.cell i = K := by
      have hNot : ¬ (C.path i).Nil := fun h => (C.path_nonempty i).ne' h.length_eq_zero
      obtain ⟨a, ha⟩ := (C.path i).edges.exists_mem_of_ne_nil (Walk.edges_eq_nil.not.mpr hNot)
      let e : G.edgeSet := ⟨a, (C.path i).edges_subset_edgeSet ha⟩
      exact (hUnique e _ (C.cell_mem i) (C.path_in_cell i e ha)).symm.trans (hSame e f (he ha) hs)
    by_cases hKin : K ⊆ D
    · have hBK : B.U ⊆ K := by
        intro p hp
        obtain ⟨A, hA, hpA⟩ := hCover hp
        rcases hBackward A hA with ⟨i, hi, _, he⟩ | ⟨e, hAe, he⟩
        · exact (hi ((hVirtual i he).symm ▸ hKin)).elim
        · change p ∈ cell f
          rw [← hSame e f he hs]
          exact hCellEdge e (hAe ▸ hpA)
      obtain ⟨J, hJ, _⟩ := disc_oArc K B.U (dec.closedDisc K (hCellMem f)) hBK hArc
      obtain ⟨J', _, hJ'⟩ := disc_oArc D B.U hD hBIn hArc
      have hLJ : L = J := (hJ' L hLD hL hLB).trans (hJ' J (hJ.1.trans hKin) hJ.2.1 hJ.2.2.1).symm
      obtain ⟨p, hp⟩ := (dec.closedDisc _ R.vortex_mem).nonempty_discInt
      have hVNe : R.vortex ≠ K := by
        intro h
        have h' : R.vortex = cell f := h
        exact (hFit f hs).2.2 (h' ▸ R.isVortex)
      have hpK : p ∈ K := hJ.1 (hLJ ▸ hVL hp.1)
      obtain ⟨v, rfl⟩ := dec.meet_vertices R.vortex_mem (hCellMem f) hVNe ⟨hp.1, hpK⟩
      exact dec.shared_cell_vertices hS R.vortex_mem (hCellMem f) hVNe
        ⟨hp.1, hpK⟩ _ R.vortex_mem hp
    · obtain ⟨i, hi, hKi⟩ : ∃ i, ¬ C.cell i ⊆ D ∧ C.cell i = K := by
        rcases hForward f.val hs with ⟨A, hA, e, he, hAe⟩ | ⟨A, hA, i, hi, hAi, he⟩
        · have hEq : e = f := Subtype.ext he
          exfalso
          apply hKin
          change cell f ⊆ D
          rw [← hEq]
          exact hRawIn A hA e hAe
        · exact ⟨i, hi, (hUnique f _ (C.cell_mem i) (C.path_in_cell i f he)).symm⟩
      have hSub : B.U ⊆ C.arc i := by
        intro p hp
        obtain ⟨A, hA, hpA⟩ := hCover hp
        rcases hBackward A hA with ⟨j, _, hAj, he⟩ | ⟨e, hAe, he⟩
        · have hj : j = i := grounded_block_cells_injective C ((hVirtual j he).trans hKi.symm)
          exact hj ▸ hAj ▸ hpA
        · exfalso
          apply hKin
          change cell f ⊆ D
          rw [← hSame e f he hs]
          exact hRawIn A hA e hAe
      exact GM11.not_isOArc_of_subset_line ⟨(C.arc_ends i).choose⟩ hArc hSub
  obtain ⟨u, W, hW, _, hWE, hBlocks⟩ := exists_cell_blocks_of_cycle hS dec q hq cell hFit hTwo
  refine ⟨cell, u, W, hW, hBlocks, fun e => ⟨hCellMem e, hCellEdge e⟩, hUnique, hCellIn, ?_, ?_⟩
  · intro e he
    exact hForward e (show e ∈ q.edgeSet from hWE ▸ he)
  · intro A hA
    rcases hBackward A hA with ⟨i, hi, hAi, he⟩ | ⟨e, hAe, he⟩
    · exact Or.inl ⟨i, hi, hAi, hWE.symm ▸ he⟩
    · exact Or.inr ⟨e, hAe, hWE.symm ▸ he⟩

end Paper2.ExtTW2022
