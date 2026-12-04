module

public import Paper2.ExtTW2022.GroundedBlockPaths
import Mathlib.Data.List.Chain
import Mathlib.Data.List.SplitBy

public section

namespace Paper2.ExtTW2022

open GraphMinor Paper2.Surfaces Set SimpleGraph Surface

private theorem colors_eq_of_chain {A B : Type} (color : A → B) {l : List A}
    (h : l.IsChain (fun a b => color a = color b)) :
    ∀ a ∈ l, ∀ b ∈ l, color a = color b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hToHead : ∀ a ∈ x :: l, color a = color x := by
      intro a ha
      rcases List.mem_cons.mp ha with he | ha
      · exact congrArg color he
      · cases l with
        | nil => simp at ha
        | cons y ys => exact (ih h.of_cons a ha y List.mem_cons_self).trans h.rel.symm
    intro a ha b hb
    exact (hToHead a ha).trans (hToHead b hb).symm

private theorem exists_rotation_with_color_change {V A : Type} {G : SimpleGraph V} {x : V}
    (q : G.Walk x x) (hq : q.IsCycle) (color : G.Dart → A)
    (hTwo : ∃ d ∈ q.darts, ∃ e ∈ q.darts, color d ≠ color e) :
    ∃ (u : V) (W : G.Walk u u) (hW : W.IsCycle),
      twWalkVertices W = twWalkVertices q ∧ W.edgeSet = q.edgeSet ∧
      color (W.firstDart hW.not_nil) ≠ color (W.lastDart hW.not_nil) := by
  classical
  have hNo : ¬ q.darts.IsChain (fun d e => color d = color e) := by
    intro h
    obtain ⟨d, hd, e, he, hne⟩ := hTwo
    exact hne (colors_eq_of_chain color h d hd e he)
  obtain ⟨i, hi, hChange⟩ := List.exists_not_getElem_of_not_isChain hNo
  let k := i + 1
  have hk : k < q.length := q.length_darts ▸ hi
  have hv := q.getVert_mem_support k
  have hTakeLe : (q.takeUntil (q.getVert k) hv).length ≤ k :=
    Nat.le_of_not_gt fun h => q.getVert_lt_length_takeUntil_ne hv h rfl
  have hTake : (q.takeUntil (q.getVert k) hv).length = k := hq.getVert_injOn'
    (by change (q.takeUntil (q.getVert k) hv).length ≤ q.length - 1; omega)
    (by change k ≤ q.length - 1; omega) (q.getVert_length_takeUntil hv)
  have hIdx : q.support.idxOf (q.getVert k) = k := (q.length_takeUntil hv).symm.trans hTake
  let W := q.rotate (q.getVert k) hv
  have hW := hq.rotate hv
  have hDarts : W.darts = q.darts.drop k ++ q.darts.take k := by
    simp only [W, Walk.rotate, Walk.darts_append, q.takeUntil_eq_take hv, q.dropUntil_eq_drop hv,
      Walk.darts_copy, Walk.darts_take, Walk.darts_drop, hIdx]
  have hTakeNot : q.darts.take k ≠ [] := by
    intro h
    have hLen := congrArg List.length h
    simp only [List.length_take, List.length_nil] at hLen
    change k < q.darts.length at hi
    rw [min_eq_left hi.le] at hLen
    omega
  have hDropNot : q.darts.drop k ≠ [] := by
    intro h
    have hLen := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at hLen
    change k < q.darts.length at hi
    omega
  have hFirst : W.firstDart hW.not_nil = q.darts[k]'hi := by
    rw [Walk.firstDart_eq_head_darts, List.head_eq_iff_head?_eq_some, hDarts,
      List.head?_append_of_ne_nil _ hDropNot, List.head?_drop, List.getElem?_eq_getElem hi]
  have hLast : W.lastDart hW.not_nil = q.darts[i]'(by omega) := by
    rw [Walk.lastDart_eq_getLast_darts, List.getLast_eq_iff_getLast?_eq_some, hDarts,
      List.getLast?_append_of_ne_nil _ hTakeNot, List.getLast?_take, ite_eq_right (by simp [k])]
    have he : k - 1 = i := by simp [k]
    rw [he, List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨q.getVert k, W, hW, ?_, ?_, ?_⟩
  · ext v
    exact q.mem_support_rotate_iff _ _
  · ext e
    exact (q.rotate_edges _ _).perm.mem_iff
  · rw [hFirst, hLast]
    exact fun h => hChange h.symm

/-- The maximal consecutive pieces of a rotated cycle in its assigned
cells. The data preserve the graph edges, junctions and cell labels. -/
structure CycleCellBlocks {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    (D : TWDecomposition S G) (cell : G.edgeSet → Set S) {u : V} (W : G.Walk u u) where
  blocks : ℕ
  two : 2 ≤ blocks
  junction : Fin blocks → V
  next : Fin blocks → Fin blocks
  next_eq : ∀ i, (next i).val = (i.val + 1) % blocks
  next_surjective : Function.Surjective next
  next_ne : ∀ i, next i ≠ i
  path : ∀ i, G.Walk (junction i) (junction (next i))
  cells : Fin blocks → Set S
  cells_injective : Function.Injective cells
  cell_mem : ∀ i, cells i ∈ D.cells
  cell_small : ∀ i, ¬ D.IsVortex (cells i)
  junction_nodes : ∀ i, junction i ∈ D.nodes
  junction_injective : Function.Injective junction
  junction_boundary : ∀ i, junction i ∈ D.boundary (cells i) ∧
    junction (next i) ∈ D.boundary (cells i)
  path_nonempty : ∀ i, 0 < (path i).length
  path_isPath : ∀ i, (path i).IsPath
  path_cell : ∀ i (e : G.edgeSet), e.val ∈ (path i).edges → cell e = cells i ∧ e ∈ D.cellEdges (cells i)
  junction_on_path_ends : ∀ i l, junction l ∈ (path i).support →
    junction l ∈ ({junction i, junction (next i)} : Set V)
  path_intersection_ends : ∀ ⦃i l⦄, i ≠ l → ∀ ⦃v : V⦄,
    v ∈ (path i).support → v ∈ (path l).support → v ∈ ({junction i, junction (next i)} : Set V)
  cycle_blocks : W.darts = (List.ofFn fun i => (path i).darts).flatten

/-- A simple graph cycle using more than one small cell has a cyclic
decomposition into its maximal same-cell blocks. -/
theorem exists_cell_blocks_of_cycle {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
    {G : SimpleGraph V} (hS : IsClosedSurface S) (D : TWDecomposition S G)
    {x : V} (q : G.Walk x x) (hq : q.IsCycle) (cell : G.edgeSet → Set S)
    (hFit : ∀ e : G.edgeSet, e.val ∈ q.edges →
      cell e ∈ D.cells ∧ e ∈ D.cellEdges (cell e) ∧ ¬ D.IsVortex (cell e))
    (hTwo : ∃ e f : G.edgeSet, e.val ∈ q.edges ∧ f.val ∈ q.edges ∧ cell e ≠ cell f) :
    ∃ (u : V) (W : G.Walk u u), W.IsCycle ∧ twWalkVertices W = twWalkVertices q ∧
      W.edgeSet = q.edgeSet ∧ Nonempty (CycleCellBlocks D cell W) := by
  classical
  let color (d : G.Dart) := cell ⟨d.edge, d.edge_mem⟩
  have hUsed : ∃ d ∈ q.darts, ∃ e ∈ q.darts, color d ≠ color e := by
    obtain ⟨a, b, ha, hb, hDiff⟩ := hTwo
    rw [Walk.edges_eq_map_darts] at ha hb
    obtain ⟨d, hd, hdEq⟩ := List.mem_map.mp ha
    obtain ⟨e, he, heEq⟩ := List.mem_map.mp hb
    exact ⟨d, hd, e, he, fun h => hDiff ((congrArg cell (Subtype.ext hdEq)).symm.trans
      (h.trans (congrArg cell (Subtype.ext heEq))))⟩
  obtain ⟨u, W, hW, hWV, hWE, hCut⟩ := exists_rotation_with_color_change q hq color hUsed
  let same (d e : G.Dart) := decide (color d = color e)
  let runs := W.darts.splitBy same
  let m := runs.length
  have hWNot : W.darts ≠ [] := Walk.darts_eq_nil.not.mpr hW.not_nil
  have hRuns : runs ≠ [] := List.splitBy_ne_nil.mpr hWNot
  have hm : 0 < m := List.length_pos_iff.mpr hRuns
  let run (i : Fin m) := runs.get i
  have hMem (i : Fin m) : run i ∈ runs := List.get_mem _ _
  have hNE (i : Fin m) : run i ≠ [] := List.ne_nil_of_mem_splitBy (hMem i)
  have hFlat : runs.flatten = W.darts := List.flatten_splitBy _ _
  have hOfFn : List.ofFn run = runs := List.ofFn_get runs
  have hRunIn (i : Fin m) : run i <:+: W.darts := by
    have h := ((List.singleton_infix_iff (run i) runs).mpr (hMem i)).flatten
    simpa only [List.flatten_singleton, hFlat] using h
  let hd (i : Fin m) := (run i).head (hNE i)
  let tl (i : Fin m) := (run i).getLast (hNE i)
  let j (i : Fin m) := (hd i).fst
  let next (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  let C (i : Fin m) := color (hd i)
  have hColors (i : Fin m) {d : G.Dart} (hd' : d ∈ run i) : color d = C i := by
    have h := List.isChain_of_mem_splitBy (hMem i)
    have h' : (run i).IsChain (fun a b => color a = color b) := by
      simpa only [same, decide_eq_true_eq] using h
    exact colors_eq_of_chain color h' d hd' _ (List.head_mem _)
  have hFirst (i : Fin m) (hi : i.val = 0) : hd i = W.firstDart hW.not_nil := by
    have he : (run i) = runs.head hRuns := by
      simp only [run, List.get_eq_getElem, List.head_eq_getElem_zero]
      exact getElem_congr_idx hi
    have hh := List.head_head_splitBy same hWNot
    rw [Walk.firstDart_eq_head_darts]
    exact (by simpa only [hd, he, runs] using hh)
  have hLast (i : Fin m) (hi : i.val + 1 = m) : tl i = W.lastDart hW.not_nil := by
    have he : run i = runs.getLast hRuns := by
      simp only [run, List.get_eq_getElem, List.getLast_eq_getElem]
      exact getElem_congr_idx (by change i.val = m - 1; omega)
    have hh := List.getLast_getLast_splitBy same hWNot
    rw [Walk.lastDart_eq_getLast_darts]
    exact (by simpa only [tl, he, runs] using hh)
  have hNone : ([] : List G.Dart) ∉ runs := fun h => List.ne_nil_of_mem_splitBy h rfl
  have hAdj := ((List.isChain_flatten hNone).mp (hFlat.symm ▸ W.isChain_dartAdj_darts)).2
  have hAlt := List.isChain_getLast_head_splitBy same W.darts
  have hSucc (i : Fin m) : (tl i).snd = j (next i) ∧ C i ≠ C (next i) := by
    by_cases hi : i.val + 1 = m
    · have hNext0 : (next i).val = 0 := by simp [next, hi]
      have hH := hFirst (next i) hNext0
      have hT := hLast i hi
      refine ⟨by simp [j, hT, hH], ?_⟩
      intro h
      apply hCut
      have hCol : color (tl i) = C i := hColors i (List.getLast_mem (hNE i))
      rw [hT] at hCol
      exact (congrArg color hH).symm.trans (h.symm.trans hCol.symm)
    · have hi' : i.val + 1 < m := lt_of_le_of_ne i.isLt hi
      have hNext : (next i).val = i.val + 1 := Nat.mod_eq_of_lt hi'
      let i' : Fin m := ⟨i.val + 1, hi'⟩
      have he : next i = i' := Fin.ext hNext
      rw [he]
      have hA := (List.isChain_iff_getElem.mp hAdj) i.val hi'
      have hs : G.DartAdj (tl i) (hd i') := by
        apply hA
        · change tl i ∈ (run i).getLast?
          rw [List.getLast?_eq_some_getLast (hNE i)]
          rfl
        · change hd i' ∈ (run i').head?
          rw [List.head?_eq_some_head (hNE i')]
          rfl
      obtain ⟨_, _, hDiff⟩ := (List.isChain_iff_getElem.mp hAlt) i.val hi'
      refine ⟨hs, fun h => ?_⟩
      have hEq : color (tl i) = color (hd i') := (hColors i (List.getLast_mem (hNE i))).trans h
      have hFalse : decide (color (tl i) = color (hd i')) = false := hDiff
      simp [hEq] at hFalse
  have hm2 : 2 ≤ m := by
    by_contra! h
    let i : Fin m := ⟨0, hm⟩
    have he : next i = i := Fin.ext (by have := (next i).isLt; change (next i).val = 0; omega)
    exact (hSucc i).2 (congrArg C he).symm
  let P (i : Fin m) : G.Walk (j i) (j (next i)) :=
    (Walk.ofDarts (run i) (hNE i) (W.isChain_dartAdj_darts.infix (hRunIn i))).copy rfl (hSucc i).1
  have hPDarts (i : Fin m) : (P i).darts = run i := by
    simp only [P, Walk.darts_copy, Walk.darts_ofDarts]
  have hNonempty (i : Fin m) : 0 < (P i).length := by
    rw [← (P i).length_darts, hPDarts]
    exact List.length_pos_iff.mpr (hNE i)
  have hFitDart (d : G.Dart) (hd' : d ∈ W.darts) :
      color d ∈ D.cells ∧ (⟨d.edge, d.edge_mem⟩ : G.edgeSet) ∈ D.cellEdges (color d) ∧
        ¬ D.IsVortex (color d) := by
    apply hFit
    change d.edge ∈ q.edgeSet
    rw [← hWE]
    exact List.mem_map.mpr ⟨d, hd', rfl⟩
  have hFitBlock (i : Fin m) {d : G.Dart} (hd' : d ∈ run i) :
      C i ∈ D.cells ∧ (⟨d.edge, d.edge_mem⟩ : G.edgeSet) ∈ D.cellEdges (C i) ∧ ¬ D.IsVortex (C i) :=
    hColors i hd' ▸ hFitDart d ((hRunIn i).subset hd')
  have hCellMem (i : Fin m) : C i ∈ D.cells := (hFitBlock i (List.head_mem (hNE i))).1
  have hCellSmall (i : Fin m) : ¬ D.IsVortex (C i) := (hFitBlock i (List.head_mem (hNE i))).2.2
  have hEdge (i : Fin m) (e : G.edgeSet) (he : e.val ∈ (P i).edges) :
      cell e = C i ∧ e ∈ D.cellEdges (C i) := by
    rw [Walk.edges_eq_map_darts, hPDarts] at he
    obtain ⟨d, hd', heq⟩ := List.mem_map.mp he
    have hEq : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e := Subtype.ext heq
    exact ⟨(congrArg cell hEq).symm.trans (hColors i hd'), hEq ▸ (hFitBlock i hd').2.1⟩
  have hJIn (i : Fin m) : D.drawing.point (j i) ∈ C i :=
    (hFitBlock i (List.head_mem (hNE i))).2.1 ((D.drawing.line_vertices _ _).mpr
      (Sym2.mem_iff.mpr (Or.inl rfl)))
  have hNextIn (i : Fin m) : D.drawing.point (j (next i)) ∈ C i := by
    rw [← (hSucc i).1]
    exact (hFitBlock i (List.getLast_mem (hNE i))).2.1 ((D.drawing.line_vertices _ _).mpr
      (Sym2.mem_iff.mpr (Or.inr rfl)))
  have hNextSurj : Function.Surjective next := by
    intro i
    by_cases hi : i.val = 0
    · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
      change (m - 1 + 1) % m = i.val
      rw [show m - 1 + 1 = m by omega, Nat.mod_self, hi]
    · refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, Fin.ext ?_⟩
      change (i.val - 1 + 1) % m = i.val
      rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have hNextInj : Function.Injective next := Finite.injective_iff_surjective.mpr hNextSurj
  have hNode (i : Fin m) : j i ∈ D.nodes := by
    obtain ⟨i', rfl⟩ := hNextSurj i
    exact D.shared_cell_vertices hS (hCellMem i') (hCellMem (next i')) (hSucc i').2
      ⟨hNextIn i', hJIn (next i')⟩
  let L (i : Fin m) := (run i).map (·.fst)
  have hLf : (List.ofFn L).flatten = W.darts.map (·.fst) := by
    rw [show List.ofFn L = (List.ofFn run).map (List.map (·.fst)) from List.map_ofFn.symm,
      hOfFn, ← List.map_flatten, hFlat]
  have hN := List.nodup_flatten.mp (hLf.symm ▸ (W.map_fst_darts.symm ▸ hW.nodup_dropLast_support))
  have hDisL : Pairwise fun i l => (L i).Disjoint (L l) := by
    have hPair := List.pairwise_ofFn.mp hN.2
    intro i l hne
    exact (lt_or_gt_of_ne hne).elim (fun h => hPair h) (fun h => (hPair h).symm)
  have hJM (i : Fin m) : j i ∈ L i := List.mem_map.mpr ⟨hd i, List.head_mem _, rfl⟩
  have hJI : Function.Injective j := by
    intro i l he
    by_contra hne
    exact List.disjoint_left.mp (hDisL hne) (hJM i) (he.symm ▸ hJM l)
  have hSupport (i : Fin m) (v : V) : v ∈ (P i).support ↔ v ∈ L i ∨ v = j (next i) := by
    rw [← (P i).map_fst_darts_append, hPDarts, List.mem_append, List.mem_singleton]
  have hPath (i : Fin m) : (P i).IsPath := by
    have hNe : i ≠ next i := fun he => (hSucc i).2 (congrArg C he)
    have hL : (L i).Nodup := hN.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [Walk.isPath_def, ← (P i).map_fst_darts_append, hPDarts]
    exact hL.append (List.nodup_singleton _) (List.disjoint_left.mpr fun v hv hEnd =>
      List.disjoint_left.mp (hDisL hNe) hv ((List.mem_singleton.mp hEnd).symm ▸ hJM (next i)))
  have hJEnds (i l : Fin m) (h : j l ∈ (P i).support) : j l ∈ ({j i, j (next i)} : Set V) := by
    rcases (hSupport i _).mp h with hh | hh
    · by_cases he : i = l
      · exact Or.inl (congrArg j he.symm)
      · exact (List.disjoint_left.mp (hDisL he) hh (hJM l)).elim
    · exact Or.inr hh
  have hMeet {i l : Fin m} (hne : i ≠ l) {v : V}
      (hi : v ∈ (P i).support) (hl : v ∈ (P l).support) : v ∈ ({j i, j (next i)} : Set V) := by
    rcases (hSupport l _).mp hl with hh | rfl
    · rcases (hSupport i _).mp hi with hi' | hi'
      · exact (List.disjoint_left.mp (hDisL hne) hi' hh).elim
      · exact Or.inr hi'
    · exact hJEnds i (next l) hi
  have hEnds (i : Fin m) : ({j i, j (next i)} : Set V) ⊆ D.boundary (C i) := by
    rintro _ (rfl | rfl)
    · by_contra h
      exact hNode i _ (hCellMem i) ⟨hJIn i, h⟩
    · by_contra h
      exact hNode (next i) _ (hCellMem i) ⟨hNextIn i, h⟩
  have hEndNe (i : Fin m) : j i ≠ j (next i) := fun he => (hSucc i).2 (congrArg C (hJI he))
  have hCI : Function.Injective C := by
    intro i l he
    by_contra hne
    have hDis : Disjoint ({j i, j (next i)} : Set V) {j l, j (next l)} := by
      refine Set.disjoint_left.mpr ?_
      rintro _ (h | h) (h' | h')
      · exact hne (hJI (h.symm.trans h'))
      · exact (hSucc l).2 (he.symm.trans (congrArg C (hJI (h.symm.trans h'))))
      · exact (hSucc i).2 (he.trans (congrArg C (hJI (h.symm.trans h'))).symm)
      · exact hne (hNextInj (hJI (h.symm.trans h')))
    have hCard := ncard_le_ncard (union_subset (hEnds i) (he.symm ▸ hEnds l))
    rw [ncard_union_eq hDis, ncard_pair (hEndNe i), ncard_pair (hEndNe l)] at hCard
    exact hCellSmall i hCard
  refine ⟨u, W, hW, hWV, hWE, ⟨{
    blocks := m
    two := hm2
    junction := j
    next := next
    next_eq := fun _ => rfl
    next_surjective := hNextSurj
    next_ne := fun i h => (hSucc i).2 (congrArg C h).symm
    path := P
    cells := C
    cells_injective := hCI
    cell_mem := hCellMem
    cell_small := hCellSmall
    junction_nodes := hNode
    junction_injective := hJI
    junction_boundary := fun i => ⟨hEnds i (Or.inl rfl),hEnds i (Or.inr rfl)⟩
    path_nonempty := hNonempty
    path_isPath := hPath
    path_cell := hEdge
    junction_on_path_ends := hJEnds
    path_intersection_ends := fun {_ _} h {_} hi hj => hMeet h hi hj
    cycle_blocks := ?_ }⟩⟩
  have hEq : (List.ofFn fun i => (P i).darts) = List.ofFn run := congrArg List.ofFn (funext hPDarts)
  rw [hEq, hOfFn, hFlat]

end Paper2.ExtTW2022
