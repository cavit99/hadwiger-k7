module

public import Paper2.ExtTW2022.GroundedRerouting
public import Paper2.ExtTW2022.CyclicCellBlocks
import Paper2.ExtTW2022.AnnularGrid
import GraphMinor.GM14.Section6c
import GraphMinor.Surface.DiscMerge

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

private theorem walkDrawing_subset_block_cell {S V : Type} [TopologicalSpace S]
    [T2Space S] {G : SimpleGraph V} (D : TWDecomposition S G)
    {u v : V} (w : G.Walk u v) (hn : ¬ w.Nil) {C : Set S}
    (hCell : ∀ e : G.edgeSet, e.val ∈ w.edges → e ∈ D.cellEdges C) :
    walkDrawing D.drawing w ⊆ C := by
  intro x hx
  obtain ⟨e, he, hx⟩ := (mem_walkDrawing_iff_mem_edge_arc D.drawing w hn).mp hx
  exact hCell e he hx

private theorem exists_disc_between_cell_walk_and_strip {S : Type} [TopologicalSpace S]
    [T2Space S] {B T A L M : Set S} {a b : S}
    (hB : IsClosedDisc B) (hT : IsClosedDisc T)
    (hA : IsLineWithEnds A a b) (hABd : A ⊆ discBd B)
    (hBT : B ∩ T = A) (hTbd : discBd T = A ∪ M)
    (hL : IsLineWithEnds L a b) (hM : IsLineWithEnds M a b)
    (hLB : L ⊆ B) (hLM : L ∩ M ⊆ {a,b}) :
    ∃ F : Set S, IsClosedDisc F ∧ F ⊆ B ∪ T ∧ discBd F = L ∪ M := by
  obtain ⟨hBTdisc,_⟩ := disc_union B T A a b hB hT hA hBT hABd
    (hTbd.symm ▸ subset_union_left)
  have hMT : M ⊆ T := subset_union_right.trans (hTbd ▸ discBd_subset T)
  obtain ⟨F,⟨hF,hFD,hBd,_⟩,_⟩ := disc_oArc (B ∪ T) (L ∪ M) hBTdisc
    (union_subset (hLB.trans subset_union_left) (hMT.trans subset_union_right))
    (GM14.isOArc_union hL hM hLM)
  exact ⟨F,hFD,hF,hBd⟩

set_option maxHeartbeats 900000 in
/-- Regrouped blocks in inside cells receive new strips. Exterior
blocks keep their old arcs. The replacements retain the protected
inner disc and omit the old boundary node lost in the cut. -/
theorem exists_regrounded_cycle_of_mixed_blocks {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) (R : TWCylindricalRendition (S := S) G Ω)
    (hClean : HasCleanCells R) (hFinite : R.rendition.dec.cells.Finite)
    (C : R.GroundedCycle) {D L inner : Set S} (hD : IsClosedDisc D)
    (hDE : D ⊆ R.rendition.disk) (hDbd : discBd D = C.trace)
    (hL : IsClosedDisc L) (hLD : L ⊆ D) (hInner : IsClosedDisc inner) (hIL : inner ⊆ L)
    {z : V} (hzD : R.point z ∈ discBd D) (hzL : R.point z ∉ L)
    {u : V} {W : G.Walk u u} (hW : W.IsCycle) {color : G.edgeSet → Set S}
    (K : CycleCellBlocks R.rendition.dec color W)
    (keep : Fin K.blocks → Option (Fin C.blocks))
    (hKeep : ∀ i j, keep i = some j → K.cells i = C.cell j ∧
      ((K.junction i = C.junction j ∧ K.junction (K.next i) = C.junction (C.next j)) ∨
        (K.junction i = C.junction (C.next j) ∧ K.junction (K.next i) = C.junction j)))
    (hInside : ∀ i, keep i = none → K.cells i ⊆ D)
    (hInnerOut : ∀ i, keep i = none → Disjoint (K.cells i) (discInt inner))
    (hInnerNodes : ∀ i, keep i = none → K.cells i ∩ inner ⊆ range R.point)
    (hLbd : discBd L = ⋃ i, match keep i with
      | none => walkDrawing R.rendition.dec.drawing (K.path i)
      | some j => C.arc j) :
    ∃ (C' : R.GroundedCycle) (D' : Set S), C'.vertices = twWalkVertices W ∧ IsClosedDisc D' ∧
      D' ⊆ D ∧ inner ⊆ D' ∧ R.point z ∉ D' ∧ discBd D' = C'.trace := by
  classical
  let dec := R.rendition.dec
  let j := K.junction
  let n := K.next
  let a (i : Fin K.blocks) := R.point (j i)
  let b (i : Fin K.blocks) := R.point (j (n i))
  let ends (i : Fin K.blocks) : Set S := {a i,b i}
  let M (i : Fin K.blocks) := match keep i with
    | none => walkDrawing dec.drawing (K.path i)
    | some t => C.arc t
  let J := {i : Fin K.blocks // keep i = none}
  let Z := inner ∪ {R.point z} ∪ discBd D
  have hZ : IsClosed Z := (hInner.isClosed.union isClosed_singleton).union hD.isOArc_discBd.isCompact.isClosed
  have hPathNil (i) : ¬ (K.path i).Nil := fun h => (K.path_nonempty i).ne' h.length_eq_zero
  have hPathCell (i) : walkDrawing dec.drawing (K.path i) ⊆ K.cells i :=
    walkDrawing_subset_block_cell dec _ (hPathNil i) (fun e he => (K.path_cell i e he).2)
  have hPathOff (i) : ∀ e ∈ dec.cellEdges R.vortex, e.val ∉ (K.path i).edges := by
    rintro ⟨⟨x,y⟩,hxy⟩ hv hE
    let e : G.edgeSet := ⟨s(x,y),hxy⟩
    have hNe : K.cells i ≠ R.vortex := fun h => K.cell_small i (h.symm ▸ R.isVortex)
    obtain ⟨p,hp,hpOff⟩ := GM14.IsLineWithEnds.nonempty_sdiff_pair (dec.drawing.ends e rfl)
    obtain ⟨v,rfl⟩ := dec.meet_vertices (K.cell_mem i) R.vortex_mem hNe
      ⟨(K.path_cell i e hE).2 hp, hv hp⟩
    exact hpOff ((Sym2.mem_iff.mp ((dec.drawing.line_vertices e v).mp hp)).imp
      (congrArg R.point) (congrArg R.point))
  have hWalkLine (i) : IsLineWithEnds (walkDrawing dec.drawing (K.path i)) (a i) (b i) :=
    isLineWithEnds_of_exterior_path hClean _ (K.path_isPath i) (hPathNil i) (hPathOff i)
  have hMLine (i) : IsLineWithEnds (M i) (a i) (b i) := by
    cases h : keep i with
    | none => simpa only [M,h] using hWalkLine i
    | some t =>
      rcases (hKeep i t h).2 with he | he
      · simpa only [M,h,a,b,j,n,he.1,he.2] using C.arc_ends t
      · simpa only [M,h,a,b,j,n,he.1,he.2] using (C.arc_ends t).symm
  have hMSub (i) : M i ⊆ discBd L :=
    (subset_iUnion M i).trans (show (⋃ i,M i) ⊆ discBd L from hLbd.ge)
  have hNotZ (i) : R.point z ∉ ends i := by
    rintro (h | h)
    · exact hzL (h.symm ▸ discBd_subset _ (hMSub i (hMLine i).left_mem))
    · exact hzL (h.symm ▸ discBd_subset _ (hMSub i (hMLine i).right_mem))
  have hCanonical (i : J) := exists_grounded_side_of_contacts R
    (K.cell_mem i.val) (K.cell_small i.val) (K.junction_boundary i.val).1
    (K.junction_boundary i.val).2 ((fun h => (hMLine i.val).ne' (congrArg R.point h)))
  choose side hSide hTie hOff hSideLine hPts using hCanonical
  have hSideBd (i : J) : closure (side i) ⊆ discBd (K.cells i.val) := by
    obtain ⟨p,_,hp⟩ := hSide i
    exact ((dec.closedDisc _ (K.cell_mem i.val)).isOArc_discBd.isCompact.isClosed).closure_subset_iff.mpr
      (hp ▸ (connectedComponentIn_subset _ _).trans sdiff_subset)
  have hOnOld {i : J} {p : S} (hpSide : p ∈ closure (side i)) (hpD : p ∈ discBd D) :
      p ∈ ends i.val := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hDbd ▸ hpD)
    rcases C.arc_off_cells k (K.cells i.val) (K.cell_mem i.val)
      ⟨hk,discBd_subset _ (hSideBd i hpSide)⟩ with h | h
    · exact hPts i ⟨hpSide,⟨_,h.symm⟩⟩
    · exact hPts i ⟨hpSide,⟨_,h.symm⟩⟩
  have hSideIn (i : J) : closure (side i) ⊆ D ∧ (closure (side i) \ ends i.val) ⊆ discInt D := by
    have h := (hSideBd i).trans ((discBd_subset _).trans (hInside i.val i.property))
    exact ⟨h, fun _ hp => ⟨h hp.1,fun hb => hp.2 (hOnOld hp.1 hb)⟩⟩
  have hAvoid (i : J) : closure (side i) ∩ Z ⊆ ends i.val := by
    rintro p ⟨hp, (hpZ | hpZ) | hpZ⟩
    · exact hPts i ⟨hp,hInnerNodes i.val i.property ⟨discBd_subset _ (hSideBd i hp),hpZ⟩⟩
    · exact hPts i ⟨hp,⟨_,hpZ.symm⟩⟩
    · exact hOnOld hp hpZ
  obtain ⟨strip,arc,hStrip,hStripDis⟩ := exists_grounded_strips_of_cell_sides hS dec hFinite hD hZ
    (fun i : J => K.cells i.val) (fun i => closure (side i)) (fun i => j i.val)
    (fun i => j (n i.val)) (fun i => K.cell_mem i.val)
    (fun i j h => Subtype.ext (K.cells_injective h)) hSideLine hSideBd hSideIn hPts hAvoid
  let kept (i : Fin K.blocks) (h : keep i ≠ none) := Classical.choose
    (show ∃ t, keep i = some t by cases e : keep i with
      | none => exact (h e).elim
      | some t => exact ⟨t,rfl⟩)
  have hKept (i : Fin K.blocks) (h : keep i ≠ none) : keep i = some (kept i h) :=
    Classical.choose_spec (show ∃ t, keep i = some t by cases e : keep i with
      | none => exact (h e).elim
      | some t => exact ⟨t,rfl⟩)
  let A' (i : Fin K.blocks) := if h : keep i = none then side ⟨i,h⟩ else C.side (kept i h)
  let U' (i : Fin K.blocks) := if h : keep i = none then arc ⟨i,h⟩ else C.arc (kept i h)
  have hOldEnds (i) (hi : keep i ≠ none) :
      ends i = {R.point (C.junction (kept i hi)),R.point (C.junction (C.next (kept i hi)))} := by
    rcases (hKeep i _ (hKept i hi)).2 with h | h
    · simp only [ends,a,b,j,n,h.1,h.2]
    · change {R.point (K.junction i),R.point (K.junction (K.next i))} = _
      rw [h.1,h.2,pair_comm]
  have hUNew (i) (h : keep i = none) : U' i = arc ⟨i,h⟩ := dite_eq_left h
  have hUOld (i) (h : keep i ≠ none) : U' i = C.arc (kept i h) := dite_eq_right h
  have hANew (i) (h : keep i = none) : A' i = side ⟨i,h⟩ := dite_eq_left h
  have hAOld (i) (h : keep i ≠ none) : A' i = C.side (kept i h) := dite_eq_right h
  have hMNew (i) (h : keep i = none) : M i = walkDrawing dec.drawing (K.path i) :=
    show (match keep i with | none => walkDrawing dec.drawing (K.path i) | some t => C.arc t) = _ from
      by rw [h]
  have hUnchanged (i) (hi : keep i ≠ none) : M i = U' i := by
    simp only [M,U',dite_eq_right hi,hKept i hi]
  have hArcLine (i) : IsLineWithEnds (U' i) (a i) (b i) := by
    by_cases h : keep i = none
    · rw [hUNew i h]
      exact (hStrip ⟨i,h⟩).2.2.1
    · rw [← hUnchanged i h]
      exact hMLine i
  have hArcD (i) : U' i ⊆ D := by
    by_cases h : keep i = none
    · have hS := hStrip ⟨i,h⟩
      have hArcT : arc ⟨i,h⟩ ⊆ strip ⟨i,h⟩ :=
        subset_union_right.trans (hS.2.2.2.1 ▸ discBd_subset _)
      simpa only [U',dite_eq_left h] using hArcT.trans hS.2.1
    · rw [← hUnchanged i h]
      exact (hMSub i).trans ((discBd_subset L).trans hLD)
  have hOffCells (i) (F) (hF : F ∈ dec.cells) : U' i ∩ F ⊆ ends i := by
    by_cases h : keep i = none
    · rw [hUNew i h]
      exact (hStrip ⟨i,h⟩).2.2.2.2.1 F hF
    · rw [hUOld i h,hOldEnds i h]
      exact C.arc_off_cells _ F hF
  have hArcCap (i j : Fin K.blocks) (hn : i ≠ j) : U' i ∩ U' j ⊆ ends i ∩ ends j := by
    have hMem (i) (h : keep i = none) : U' i ⊆ strip ⟨i,h⟩ := by
      rw [hUNew i h]
      exact subset_union_right.trans ((hStrip ⟨i,h⟩).2.2.2.1 ▸ discBd_subset _)
    have hMix (i j) (hi : keep i = none) (hj : keep j ≠ none) : U' i ∩ U' j ⊆ ends i ∩ ends j := by
      intro p hp
      have hOld : p ∈ discBd D := by
        rw [hDbd]
        exact mem_iUnion.mpr ⟨kept j hj,(hUOld j hj) ▸ hp.2⟩
      have hEnd := (hStrip ⟨i,hi⟩).2.2.2.2.2.2
        ⟨hMem i hi hp.1,Or.inr (Or.inr hOld)⟩
      have hPoint : p ∈ range R.point := hEnd.elim
        (fun h => ⟨K.junction i,h.symm⟩) (fun h => ⟨K.junction (n i),h.symm⟩)
      obtain ⟨T,_,_,hT,_,hPoints⟩ := C.shift (kept j hj)
      have hpT : p ∈ T := discBd_subset _ (hT.symm ▸ Or.inr (hUOld j hj ▸ hp.2))
      exact ⟨hEnd,hOldEnds j hj ▸ hPoints ⟨hpT,hPoint⟩⟩
    by_cases hi : keep i = none <;> by_cases hj : keep j = none
    · exact (inter_subset_inter (hMem i hi) (hMem j hj)).trans
        (hStripDis (show (⟨i,hi⟩ : J) ≠ ⟨j,hj⟩ from fun h => hn (congrArg Subtype.val h)))
    · exact hMix i j hi hj
    · rw [inter_comm (U' i), inter_comm (ends i)]
      exact hMix j i hj hi
    · rw [hUOld i hi,hUOld j hj,hOldEnds i hi,hOldEnds j hj]
      apply C.arc_intersections
      intro h
      exact hn (K.cells_injective (((hKeep i _ (hKept i hi)).1).trans
        ((congrArg C.cell h).trans ((hKeep j _ (hKept j hj)).1).symm)))
  have hSideData (i : Fin K.blocks) :
      (∃ p ∈ discBd (K.cells i) \ ends i,
        A' i = connectedComponentIn (discBd (K.cells i) \ ends i) p) ∧
      ((dec.boundary (K.cells i)).ncard = 2 → A' i = R.tieBreaker (K.cells i)) ∧
      ((dec.boundary (K.cells i)).ncard = 3 → Disjoint (A' i) (R.point '' dec.boundary (K.cells i))) := by
    by_cases h : keep i = none
    · refine ⟨?_,?_,?_⟩
      · simpa only [A',dite_eq_left h] using hSide ⟨i,h⟩
      · simpa only [A',dite_eq_left h] using hTie ⟨i,h⟩
      · intro _
        simpa only [A',dite_eq_left h] using hOff ⟨i,h⟩
    · rw [hAOld i h,(hKeep i _ (hKept i h)).1,hOldEnds i h]
      exact ⟨C.side_component _,C.side_two _,C.side_three _⟩
  have hShifts (i : Fin K.blocks) :
      ∃ T : Set S, IsClosedDisc T ∧ T ⊆ R.rendition.disk ∧
        discBd T = closure (A' i) ∪ U' i ∧
        (∀ F ∈ dec.cells, T ∩ F ⊆ closure (A' i)) ∧
        T ∩ range R.point ⊆ ends i := by
    by_cases h : keep i = none
    · have hT := hStrip ⟨i,h⟩
      rw [hANew i h,hUNew i h]
      exact ⟨strip ⟨i,h⟩,hT.1,hT.2.1.trans hDE,hT.2.2.2.1,hT.2.2.2.2.2.1,
        fun p hp => hT.2.2.2.2.2.2 ⟨hp.1,Or.inl hp.2⟩⟩
    · rw [hAOld i h,hUOld i h,hOldEnds i h]
      exact C.shift _
  let C' : R.GroundedCycle :=
    { blocks := K.blocks
      uses_multiple_cells := K.two
      junction := K.junction
      next := K.next
      next_eq := K.next_eq
      path := K.path
      cell := K.cells
      cell_mem := K.cell_mem
      cell_small := K.cell_small
      junction_nodes := K.junction_nodes
      path_nonempty := K.path_nonempty
      path_in_cell := fun i e h => (K.path_cell i e h).2
      consecutive_cells := fun i h => by
        have he := congrArg Fin.val (K.cells_injective h)
        rw [K.next_eq] at he
        by_cases hi : i.val + 1 < K.blocks
        · rw [Nat.mod_eq_of_lt hi] at he
          omega
        · rw [show i.val + 1 = K.blocks from by omega,Nat.mod_self] at he
          have := K.two
          omega
      start := u
      cycle := W
      isCycle := hW
      cycle_blocks := K.cycle_blocks
      side := A'
      side_component := fun i => (hSideData i).1
      side_two := fun i => (hSideData i).2.1
      side_three := fun i => (hSideData i).2.2
      arc := U'
      arc_ends := hArcLine
      arc_off_cells := hOffCells
      shift := hShifts
      arc_intersections := fun i j h => hArcCap i j h }
  obtain ⟨_,hJunc,hBlocks⟩ := grounded_block_path_properties C'
  have hMULineMeet {i j : Fin K.blocks} (hne : i ≠ j) :
      (M i ∪ U' i) ∩ (M j ∪ U' j) ⊆ ends i := by
    have hRealArc (i j : Fin K.blocks) : walkDrawing dec.drawing (K.path i) ∩ U' j ⊆ ends i ∩ ends j := by
      intro x hx
      have he := hOffCells j _ (K.cell_mem i) ⟨hx.2,hPathCell i hx.1⟩
      refine ⟨?_,he⟩
      have hVert (v : V) (hv : R.point v ∈ walkDrawing dec.drawing (K.path i)) :
          v ∈ (K.path i).support := by
        rcases mem_walkDrawing dec.drawing (K.path i) hv with ⟨w,hw,heq⟩ | ⟨e,he,heq⟩
        · exact R.point.injective heq ▸ hw
        · exact Walk.mem_support_of_mem_edges he ((dec.drawing.line_vertices e v).mp heq)
      rcases he with rfl | rfl
      · exact hJunc i j (hVert _ hx.1)
      · exact hJunc i (n j) (hVert _ hx.1)
    have hRealReal : walkDrawing dec.drawing (K.path i) ∩ walkDrawing dec.drawing (K.path j) ⊆ ends i := by
      intro p hp
      obtain ⟨e,he,hpe⟩ := (mem_walkDrawing_iff_mem_edge_arc dec.drawing _ (hPathNil i)).mp hp.1
      obtain ⟨f,hf,hpf⟩ := (mem_walkDrawing_iff_mem_edge_arc dec.drawing _ (hPathNil j)).mp hp.2
      by_cases h : p ∈ range R.point
      · obtain ⟨v,rfl⟩ := h
        exact hBlocks hne (Walk.mem_support_of_mem_edges he ((dec.drawing.line_vertices _ _).mp hpe))
          (Walk.mem_support_of_mem_edges hf ((dec.drawing.line_vertices _ _).mp hpf))
      · have hef : e ≠ f := by
          rintro rfl
          have heq := ((K.path_cell i e he).1).symm.trans (K.path_cell j e hf).1
          exact hne (K.cells_injective heq)
        exact (hPathOff i e (crossing_edges_mem_vortex hClean hef hpe hpf h).1 he).elim
    have hChoice (i) : M i ⊆ walkDrawing dec.drawing (K.path i) ∪ U' i := by
      by_cases h : keep i = none
      · rw [hMNew i h]
        exact subset_union_left
      · rw [hUnchanged i h]
        exact subset_union_right
    rintro p ⟨h₁ | h₁,h₂ | h₂⟩
    · rcases hChoice i h₁ with h₁ | h₁ <;> rcases hChoice j h₂ with h₂ | h₂
      · exact hRealReal ⟨h₁,h₂⟩
      · exact (hRealArc i j ⟨h₁,h₂⟩).1
      · exact (hRealArc j i ⟨h₂,h₁⟩).2
      · exact (hArcCap i j hne ⟨h₁,h₂⟩).1
    · rcases hChoice i h₁ with h₁ | h₁
      · exact (hRealArc i j ⟨h₁,h₂⟩).1
      · exact (hArcCap i j hne ⟨h₁,h₂⟩).1
    · rcases hChoice j h₂ with h₂ | h₂
      · exact (hRealArc j i ⟨h₂,h₁⟩).2
      · exact (hArcCap i j hne ⟨h₁,h₂⟩).1
    · exact (hArcCap i j hne ⟨h₁,h₂⟩).1
  have hPatch (i : Fin K.blocks) : ∃ F : Set S,
      (M i = U' i ∨ M i ∩ U' i = ends i ∧ IsClosedDisc F ∧ F ⊆ D ∧ discBd F = M i ∪ U' i) ∧
      Disjoint F (discInt inner) := by
    by_cases h : keep i = none
    swap
    · exact ⟨∅,Or.inl (hUnchanged i h),empty_disjoint _⟩
    let k : J := ⟨i,h⟩
    let T := strip k
    have hT := hStrip k
    have hMT : M i ⊆ K.cells i := by rw [hMNew i h]; exact hPathCell i
    have hMU : M i ∩ U' i = ends i := by
      refine Subset.antisymm ?_ ?_
      · intro p hp
        exact hOffCells i _ (K.cell_mem i) ⟨hp.2,hMT hp.1⟩
      · rintro p (rfl | rfl)
        · exact ⟨(hMLine i).left_mem,(hArcLine i).left_mem⟩
        · exact ⟨(hMLine i).right_mem,(hArcLine i).right_mem⟩
    have hBT : K.cells i ∩ T = closure (side k) := by
      refine Subset.antisymm ?_ ?_
      · rw [inter_comm]
        exact hT.2.2.2.2.2.1 _ (K.cell_mem i)
      · exact subset_inter ((hSideBd k).trans (discBd_subset _))
          (subset_union_left.trans (hT.2.2.2.1 ▸ discBd_subset _))
    have hTbd : discBd T = closure (side k) ∪ U' i := by
      simpa only [U',dite_eq_left h] using hT.2.2.2.1
    obtain ⟨F,hF,hFSub,hFBd⟩ := exists_disc_between_cell_walk_and_strip
      (dec.closedDisc _ (K.cell_mem i)) hT.1 (hSideLine k) (hSideBd k) hBT hTbd
      (hMLine i) (hArcLine i) hMT hMU.subset
    refine ⟨F,Or.inr ⟨hMU,hF,hFSub.trans (union_subset (hInside i h) hT.2.1),hFBd⟩,
      ((hInnerOut i h).union_left ?_).mono_left hFSub⟩
    refine Set.disjoint_left.mpr fun p hpT hpI => ?_
    have he := hT.2.2.2.2.2.2 ⟨hpT,Or.inr (Or.inl (Or.inl hpI.1))⟩
    have hpBd : p ∈ discBd L := hMSub i (he.elim
      (fun h => h.symm ▸ (hMLine i).left_mem) (fun h => h.symm ▸ (hMLine i).right_mem))
    exact (discInt_mono (fun q => (hS.2.2 q).isManifoldPoint) hInner hIL hpI).2 hpBd
  choose F hPatch hFOff using hPatch
  obtain ⟨D',hD',hD'D,hD'bd,hAgree⟩ := exists_closed_disc_of_selective_arc_replacements
    hS hD hL hLD M U' F a b (fun i => (hMLine i).ne') hMLine hArcLine
    (fun _ _ h => hMULineMeet h) hPatch (show discBd L = ⋃ i,M i from hLbd)
  have hInner' : inner ⊆ D' := by
    refine hInner.subset_closure_discInt.trans (closure_minimal ?_ hD'.isClosed)
    intro p hp
    apply (hAgree p ?_).mpr (hIL hp.1)
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hFOff i) hi hp
  have hzD' : R.point z ∉ D' := by
    intro h
    apply (discInt_mono (fun q => (hS.2.2 q).isManifoldPoint) hD' hD'D ⟨h,?_⟩).2 hzD
    intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hD'bd ▸ hz)
    by_cases h : keep i = none
    · have hiT := (hStrip ⟨i,h⟩).2.2.2.1 ▸ (show arc ⟨i,h⟩ ⊆ closure (side ⟨i,h⟩) ∪ arc ⟨i,h⟩ from subset_union_right)
      have hpT : R.point z ∈ strip ⟨i,h⟩ :=
        discBd_subset _ (hiT (hUNew i h ▸ hi))
      exact hNotZ i ((hStrip ⟨i,h⟩).2.2.2.2.2.2 ⟨hpT,Or.inl (mem_range_self _)⟩)
    · exact hzL (discBd_subset _ (hMSub i ((hUnchanged i h).symm ▸ hi)))
  exact ⟨C',D',rfl,hD',hD'D,hInner',hzD',hD'bd⟩

end Paper2.ExtTW2022
