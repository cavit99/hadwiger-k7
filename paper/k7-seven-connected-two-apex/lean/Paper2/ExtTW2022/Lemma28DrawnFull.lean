module

public import Paper2.ExtTW2022.TransactionDisc
import Paper2.ExtTW2022.GroundedMixedDrawing
import Paper2.ExtTW2022.GroundedMixedCellBlocks
import Paper2.ExtTW2022.MixedBlockAssignment
import Paper2.ExtTW2022.GroundedRegroup
import Paper2.ExtTW2022.GroundedNestReplacement
import Paper2.Surfaces.TWCrop

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

private theorem grounded_cycle_edge_not_in_vortex {S V : Type}
    [TopologicalSpace S] [T2Space S] {G : SimpleGraph V} {Ω : CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle)
    (e : G.edgeSet) (he : e.val ∈ C.cycle.edges) :
    e ∉ R.rendition.dec.cellEdges R.vortex := by
  intro hV
  obtain ⟨i, hi⟩ := (C.mem_edges_iff _).mp he
  obtain ⟨p, hp, hpNot⟩ := edge_has_nondrawn_point R.rendition.dec.drawing e
  have hNe : C.cell i ≠ R.vortex := fun h => C.cell_small i (h.symm ▸ R.isVortex)
  exact hpNot (R.rendition.dec.meet_vertices (C.cell_mem i) R.vortex_mem hNe
    ⟨C.path_in_cell i e hi hp, hV hp⟩)

private theorem protected_inner_cell {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (hS : IsClosedSurface S) {n : ℕ} (N : R.Nest n) {inner L C : Set S}
    (hInner : inner = R.vortex ∨ ∃ l, inner = N.disk l)
    (hIL : inner ⊆ L)
    (hCell : C ∈ R.rendition.dec.cells) (hSmall : ¬ R.rendition.dec.IsVortex C)
    {p : S} (hp : p ∈ C) (hpBd : p ∈ discBd L) (hpNot : p ∉ range R.point) :
    Disjoint C (discInt inner) ∧ C ∩ inner ⊆ range R.point := by
  let dec := R.rendition.dec
  have hMan (x : S) := (hS.2.2 x).isManifoldPoint
  rcases hInner with rfl | ⟨l, rfl⟩
  · have hNe : C ≠ R.vortex := fun h => hSmall (h.symm ▸ R.isVortex)
    refine ⟨Set.disjoint_left.mpr ?_, dec.meet_vertices hCell R.vortex_mem hNe⟩
    intro x hx hxV
    obtain ⟨v, rfl⟩ := dec.meet_vertices hCell R.vortex_mem hNe ⟨hx, hxV.1⟩
    exact (dec.shared_cell_vertices hS hCell R.vortex_mem hNe ⟨hx, hxV.1⟩) _
      R.vortex_mem hxV
  · have hBdNodes : C ∩ discBd (N.disk l) ⊆ range R.point := by
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp (N.trace l ▸ hx.2)
      rcases (N.cycle l).arc_off_cells j C hCell ⟨hj, hx.1⟩ with h | h
      · exact ⟨_, h.symm⟩
      · exact ⟨_, h.symm⟩
    have hPInt : p ∉ N.disk l := by
      intro h
      by_cases hB : p ∈ discBd (N.disk l)
      · exact hpNot (hBdNodes ⟨hp, hB⟩)
      · exact (discInt_mono hMan (N.disk_closed l) hIL ⟨h, hB⟩).2 hpBd
    have hDis := (dec.cell_in_crop_or_int_disjoint hS (N.disk_closed l) hCell
      (N.trace l ▸ (N.cycle l).trace_off_cell_interior hCell)).resolve_left
      (fun h => hPInt (h hp))
    have hAway : Disjoint C (discInt (N.disk l)) := by
      have hSub : discInt C ⊆ (discInt (N.disk l))ᶜ := fun x hx hxl =>
        Set.disjoint_left.mp hDis hx hxl.1
      have hClosed := ((N.disk_closed l).isOpen_discInt hMan).isClosed_compl
      exact Set.disjoint_left.mpr fun x hx hxl =>
        (closure_minimal hSub hClosed ((dec.closedDisc _ hCell).subset_closure_discInt hx)) hxl
    exact ⟨hAway, fun _ hx => hBdNodes ⟨hx.1, by
      by_contra hc
      exact Set.disjoint_left.mp hAway hx.1 ⟨hx.2, hc⟩⟩⟩

/-- Drawn tightness or a lexicographically smaller grounded nest in a
clean finite-cell rendition. -/
theorem twLemma28_drawn {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) (R : TWCylindricalRendition (S := S) G Ω)
    (hClean : HasCleanCells R) (hFinite : R.rendition.dec.cells.Finite)
    {n θ : ℕ} (N : R.Nest n) (hN : N.IsRendition) (hn : 2 ≤ n) (hθ : 2 ≤ θ)
    (hSize : n ≤ θ / 2) (hDepth : R.rendition.dec.VortexDepthAtMost R.vortex θ) :
    R.IsTightDrawn θ ∨ ∃ N' : R.Nest n, N'.Smaller N := by
  classical
  rcases isTightDrawn_or_strict_inward_disc hS R hClean N hN hn hθ hSize hDepth with h | h
  · exact Or.inl h
  right
  obtain ⟨k, F, X, z, hF, hFD, hVF, hPrior, hFBd, _, hz, hzD, hzF, hEarlier,
    ⟨a,b,P,_,rfl,hPOff⟩, _⟩ := h
  let dec := R.rendition.dec
  let C := N.cycle k
  let D := N.disk k
  have hCD : discBd D = C.trace := N.trace k
  have hD := N.disk_closed k
  have hDE := N.disk_le k
  have hCore : ∃ inner : Set S, IsClosedDisc inner ∧ R.vortex ⊆ inner ∧ inner ⊆ F ∧
      (inner = R.vortex ∨ ∃ l, inner = N.disk l) ∧
      (∀ l < k, N.disk l ⊆ inner) ∧
      ∀ e : G.edgeSet, e.val ∈ C.cycle.edges → Disjoint (dec.drawing.line e) (discInt inner) := by
    by_cases h : k.val = 0
    · refine ⟨R.vortex,dec.closedDisc _ R.vortex_mem,subset_rfl,hVF,Or.inl rfl,?_,?_⟩
      · intro l hl
        change l.val < k.val at hl
        omega
      · exact fun e he => edge_avoids_vortex_interior hS R (grounded_cycle_edge_not_in_vortex C e he)
    · let j : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hj : j < k := by change k.val - 1 < k.val; omega
      refine ⟨N.disk j,N.disk_closed j,N.surrounds j,hPrior j hj,Or.inr ⟨j,rfl⟩,?_,?_⟩
      · intro l hl
        apply N.nested.monotone
        change l.val < k.val at hl
        change l.val ≤ k.val - 1
        omega
      · exact fun e he => ((nest_cycle_edge_between_nooses hS N hj).2 e he).mono_right (discInt_subset _)
  obtain ⟨inner,hInner,hVI,hIF,hKind,hPriorI,hOldAway⟩ := hCore
  obtain ⟨B,L,hB,hL,hLD,hIL,hzL,hLB,hBV,hBE⟩ :=
    exists_essential_mixed_circuit_of_clipped_disc hS hClean C hD hDE hCD hF hFD
      hInner hIF hVI hOldAway P hPOff (by rw [← hCD]; exact hFBd) hzD hzF
  have hBD : B.U ⊆ D := hLB ▸ (discBd_subset L).trans hLD
  have hLabels : ∀ A ∈ B.E, (∃ i, ¬ C.cell i ⊆ D ∧ closure A = C.arc i) ∨
      ∃ e : G.edgeSet, closure A = dec.drawing.line e := by
    intro A hA
    rcases hBE A hA with ⟨i,_,hi,ha⟩ | ⟨e,he,_⟩
    · exact Or.inl ⟨i,hi,ha⟩
    · exact Or.inr ⟨e,he⟩
  obtain ⟨cell,u,W,hW,⟨K⟩,_,hOwn,hOwnerIn,hFrom,hTo⟩ :=
    exists_cell_blocks_of_mixed_circuit hS C hD hCD B hB hL hLD hLB (hVI.trans hIL) hBV hLabels
  obtain ⟨keep,hKeep,hInside,hLbd⟩ :=
    exists_mixed_block_assignment hS C hD hCD B hB hBD hLB K hOwn hOwnerIn hFrom hTo
  have hProtected (i) (hi : keep i = none) :
      Disjoint (K.cells i) (discInt inner) ∧ K.cells i ∩ inner ⊆ range R.point := by
    have hN : ¬ (K.path i).Nil := fun h => (K.path_nonempty i).ne' h.length_eq_zero
    obtain ⟨s,hs,_⟩ := ((K.path i).mem_support_iff_exists_mem_edges_of_not_nil hN).mp
      (K.path i).start_mem_support
    let e : G.edgeSet := ⟨s,(K.path i).edges_subset_edgeSet hs⟩
    obtain ⟨p,hp,hpNot⟩ := edge_has_nondrawn_point dec.drawing e
    have hpP : p ∈ walkDrawing dec.drawing (K.path i) :=
      (mem_walkDrawing_iff_mem_edge_arc dec.drawing _ hN).mpr ⟨e,hs,hp⟩
    have hpL : p ∈ discBd L := by
      rw [hLbd]
      exact mem_iUnion.mpr ⟨i,by simpa only [hi] using hpP⟩
    exact protected_inner_cell hS N hKind hIL (K.cell_mem i) (K.cell_small i)
      ((K.path_cell i e hs).2 hp) hpL hpNot
  obtain ⟨C',D',hCV,hD',hD'D,hID',hzD',hD'bd⟩ := exists_regrounded_cycle_of_mixed_blocks
    hS R hClean hFinite C hD hDE hCD hL hLD hInner hIL hzD hzL hW K keep hKeep hInside
    (fun i hi => (hProtected i hi).1) (fun i hi => (hProtected i hi).2) hLbd
  have hDis (l : Fin n) (hl : l ≠ k) : Disjoint C'.vertices (N.cycle l).vertices := by
    refine Set.disjoint_left.mpr fun v hv hvL => ?_
    have hvOld : v ∉ C.vertices := fun h => Set.disjoint_left.mp (N.disjoint hl.symm) h hvL
    have hvW : v ∈ twWalkVertices W := hCV ▸ hv
    obtain ⟨s,hs,hvs⟩ := (W.mem_support_iff_exists_mem_edges_of_not_nil hW.not_nil).mp hvW
    rcases hFrom s hs with ⟨A,hA,e,he,hAe⟩ | ⟨_,_,i,_,_,hi⟩
    · have hp : R.point v ∈ dec.drawing.line e := (dec.drawing.line_vertices e v).mpr (he.symm ▸ hvs)
      rcases lt_or_gt_of_ne hl with hlk | hkl
      · rcases hBE A hA with ⟨i,_,_,hArc⟩ | ⟨f,hAf,hf⟩
        · have hTrace : R.point v ∈ C.trace := mem_iUnion.mpr ⟨i,hArc ▸ (hAe.symm ▸ hp)⟩
          obtain ⟨j,hj⟩ := (grounded_trace_vertex_mem_iff C v).mp hTrace
          exact hvOld (hj ▸ junction_mem_cycle C j)
        · have hpf : R.point v ∈ dec.drawing.line f := hAf ▸ (hAe.symm ▸ hp)
          rcases hf with hf | ⟨i,_,hi⟩
          · have hvP : v ∈ P.support := Walk.mem_support_of_mem_edges hf
              ((dec.drawing.line_vertices f v).mp hpf)
            have hpP : R.point v ∈ walkDrawing dec.drawing P :=
              point_mem_walkDrawing_of_mem_support dec.drawing P hvP
            have hpL : R.point v ∈ walkDrawing dec.drawing (N.cycle l).cycle :=
              point_mem_walkDrawing_of_mem_support dec.drawing _ hvL
            exact Set.disjoint_left.mp (hEarlier l hlk).2 hpP hpL
          · exact hvOld (Walk.mem_support_of_mem_edges ((C.mem_edges_iff _).mpr ⟨i,hi⟩)
              ((dec.drawing.line_vertices f v).mp hpf))
      · obtain ⟨t,ht,hvt⟩ := ((N.cycle l).cycle.mem_support_iff_exists_mem_edges_of_not_nil
          (N.cycle l).isCycle.not_nil).mp hvL
        let f : G.edgeSet := ⟨t,(N.cycle l).cycle.edges_subset_edgeSet ht⟩
        exact Set.disjoint_left.mp ((nest_cycle_edge_between_nooses hS N hkl).2 f ht)
          ((dec.drawing.line_vertices f v).mpr hvt) (hBD (B.closure_subset_U hA (hAe.symm ▸ hp)))
    · exact hvOld (Walk.mem_support_of_mem_edges ((C.mem_edges_iff _).mpr ⟨i,hi⟩) hvs)
  have hCount : (dec.nodes ∩ dec.discVertices D').ncard < N.nodeCount k := by
    rw [TWCylindricalRendition.Nest.nodeCount]
    refine ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_inter_right _ (preimage_mono hD'D),?_⟩) (Set.toFinite _)
    intro he
    have hzOld : z ∈ dec.nodes ∩ dec.discVertices D := ⟨hz,show R.point z ∈ D from discBd_subset D hzD⟩
    have hzNew : z ∈ dec.nodes ∩ dec.discVertices D' := he.symm ▸ hzOld
    exact hzD' hzNew.2
  exact exists_smallerNest_of_grounded_inward_disc N k C' hD' hD'D
    (hVI.trans hID') hD'bd (fun l hl => (hPriorI l hl).trans hID') hDis hCount

end Paper2.ExtTW2022
