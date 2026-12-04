module

public import Paper2.ExtTW2022.RimCycleDrawing
import GraphMinor.GM14.Section6c
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

public section

namespace Paper2.ExtTW2022

open GraphMinor Paper2.Surfaces Set SimpleGraph Surface

/-- Distinct labels on the darts of a grounded cycle restrict to
distinct labels within and across blocks. -/
theorem grounded_block_lists {S V α : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (f : G.Dart → α) (hN : (C.cycle.darts.map f).Nodup) :
    (∀ i, ((C.path i).darts.map f).Nodup) ∧
      Pairwise fun i j => ((C.path i).darts.map f).Disjoint ((C.path j).darts.map f) := by
  let P (i : Fin C.blocks) := (C.path i).darts.map f
  have he : List.ofFn P = (List.ofFn fun i => (C.path i).darts).map (List.map f) :=
    List.map_ofFn.symm
  rw [C.cycle_blocks, List.map_flatten, ← he, List.nodup_flatten] at hN
  have hPair := List.pairwise_ofFn.mp hN.2
  exact ⟨fun i => hN.1 (P i) (List.mem_ofFn.mpr ⟨i, rfl⟩), fun i j hij =>
    (lt_or_gt_of_ne hij).elim (fun h => hPair h) (fun h => (hPair h).symm)⟩

/-- A block of a grounded cycle is a path. It can meet junctions and
other blocks only at its ends. -/
theorem grounded_block_path_properties {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) :
    (∀ i, (C.path i).IsPath) ∧
    (∀ i j, C.junction j ∈ (C.path i).support →
      R.point (C.junction j) ∈ ({R.point (C.junction i), R.point (C.junction (C.next i))} : Set S)) ∧
    ∀ ⦃i j⦄, i ≠ j → ∀ ⦃v : V⦄, v ∈ (C.path i).support → v ∈ (C.path j).support →
      R.point v ∈ ({R.point (C.junction i), R.point (C.junction (C.next i))} : Set S) := by
  let start (i : Fin C.blocks) := (C.path i).darts.map (·.fst)
  have hNot (i : Fin C.blocks) : ¬ (C.path i).Nil := fun h => (C.path_nonempty i).ne' h.length_eq_zero
  have hN : (C.cycle.darts.map (·.fst)).Nodup :=
    (C.cycle.map_fst_darts).symm ▸ C.isCycle.nodup_dropLast_support
  obtain ⟨hStartN, hStartDis⟩ := grounded_block_lists C (·.fst) hN
  have hStart (i : Fin C.blocks) : C.junction i ∈ start i := by
    change C.junction i ∈ (C.path i).darts.map (·.fst)
    rw [← (C.path i).cons_tail_eq (hNot i)]
    exact List.mem_cons_self
  have hSupport (i : Fin C.blocks) (v : V) : v ∈ (C.path i).support ↔
      v ∈ start i ∨ v = C.junction (C.next i) := by
    rw [← (C.path i).map_fst_darts_append, List.mem_append, List.mem_singleton]
  have hNext (i : Fin C.blocks) : C.next i ≠ i := by
    intro he
    have hn := C.next_eq i
    rw [he] at hn
    by_cases hi : i.val + 1 < C.blocks
    · rw [Nat.mod_eq_of_lt hi] at hn
      omega
    · have hi' : i.val + 1 = C.blocks := by omega
      rw [hi', Nat.mod_self] at hn
      have hlen := C.uses_multiple_cells
      omega
  have hPath (i : Fin C.blocks) : (C.path i).IsPath := by
    rw [Walk.isPath_def, ← (C.path i).map_fst_darts_append]
    refine (hStartN i).append (List.nodup_singleton _) (List.disjoint_left.mpr fun v hv hEnd => ?_)
    have hv' : v ∈ start (C.next i) := (List.mem_singleton.mp hEnd).symm ▸ hStart (C.next i)
    exact List.disjoint_left.mp (hStartDis (hNext i).symm) hv hv'
  have hJ (i j : Fin C.blocks) (hv : C.junction j ∈ (C.path i).support) :
      R.point (C.junction j) ∈ ({R.point (C.junction i), R.point (C.junction (C.next i))} : Set S) := by
    rcases (hSupport i _).mp hv with hs | he
    · by_cases hij : i = j
      · exact Or.inl (congrArg (R.point ∘ C.junction) hij.symm)
      · exact (List.disjoint_left.mp (hStartDis hij) hs (hStart j)).elim
    · exact Or.inr (congrArg R.point he)
  have hVtx {i j : Fin C.blocks} (hij : i ≠ j) {v : V} (hi : v ∈ (C.path i).support)
      (hj : v ∈ (C.path j).support) :
      R.point v ∈ ({R.point (C.junction i), R.point (C.junction (C.next i))} : Set S) := by
    rcases (hSupport j _).mp hj with hsj | rfl
    · rcases (hSupport i _).mp hi with hsi | hi'
      · exact (List.disjoint_left.mp (hStartDis hij) hsi hsj).elim
      · exact Or.inr (congrArg R.point hi')
    · exact hJ i (C.next j) hi
  exact ⟨hPath, hJ, fun {_ _} h {_} hx hy => hVtx h hx hy⟩

/-- The junctions are distinct vertices of the underlying cycle. -/
theorem grounded_junction_injective {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    {Ω : GM09.CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) :
    Function.Injective C.junction := by
  have hn : (C.cycle.darts.map (·.fst)).Nodup :=
    C.cycle.map_fst_darts ▸ C.isCycle.nodup_dropLast_support
  have hMem (i : Fin C.blocks) : C.junction i ∈ (C.path i).darts.map (·.fst) := by
    rw [← (C.path i).cons_tail_eq (fun h => (C.path_nonempty i).ne' h.length_eq_zero)]
    exact List.mem_cons_self
  intro i j he
  by_contra h
  exact List.disjoint_left.mp ((grounded_block_lists C (·.fst) hn).2 h) (hMem i) (he.symm ▸ hMem j)

private theorem grounded_block_support_in_cell {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    {Ω : GM09.CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle)
    (i : Fin C.blocks) {v : V} (hv : v ∈ (C.path i).support) : R.point v ∈ C.cell i := by
  obtain ⟨e, he, hvE⟩ := ((C.path i).mem_support_iff_exists_mem_edges_of_not_nil
    (fun h => (C.path_nonempty i).ne' h.length_eq_zero)).mp hv
  let f : G.edgeSet := ⟨e, (C.path i).edges_subset_edgeSet he⟩
  exact C.path_in_cell i f he ((R.rendition.dec.drawing.line_vertices f v).mpr hvE)

/-- The two junctions of a block are contacts of its cell. -/
theorem grounded_block_ends_in_cell_boundary {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    {Ω : GM09.CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle)
    (i : Fin C.blocks) : {C.junction i, C.junction (C.next i)} ⊆ R.rendition.dec.boundary (C.cell i) := by
  rintro _ (rfl | rfl)
  · by_contra h
    exact C.junction_nodes i _ (C.cell_mem i) ⟨grounded_block_support_in_cell C i (C.path i).start_mem_support, h⟩
  · by_contra h
    exact C.junction_nodes (C.next i) _ (C.cell_mem i)
      ⟨grounded_block_support_in_cell C i (C.path i).end_mem_support, h⟩

private theorem grounded_block_ends_ne {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    {Ω : GM09.CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle)
    (i : Fin C.blocks) : C.junction i ≠ C.junction (C.next i) := by
  intro h
  have hPath := (grounded_block_path_properties C).1 i
  have he := hPath.getVert_injOn (show 0 ≤ (C.path i).length from Nat.zero_le _)
    (show (C.path i).length ≤ (C.path i).length from le_rfl)
    ((C.path i).getVert_zero.trans (h.trans (C.path i).getVert_length.symm))
  exact (C.path_nonempty i).ne he

/-- Distinct maximal blocks of a grounded cycle lie in distinct cells.
Each uses two contacts, so a repeated small cell would force a repeated
junction between nonconsecutive blocks. -/
theorem grounded_block_cells_injective {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) : Function.Injective C.cell := by
  have hNext : Function.Injective C.next := by
    intro i j h
    have he := (C.next_eq i).symm.trans ((congrArg Fin.val h).trans (C.next_eq j))
    have hMod (i : Fin C.blocks) : (i.val + 1) % C.blocks = i.val + 1 ∨
        (i.val + 1) % C.blocks = 0 ∧ i.val + 1 = C.blocks := by
      by_cases hi : i.val + 1 < C.blocks
      · exact Or.inl (Nat.mod_eq_of_lt hi)
      · have hEq : i.val + 1 = C.blocks := by omega
        exact Or.inr ⟨by rw [hEq, Nat.mod_self], hEq⟩
    apply Fin.ext
    rcases hMod i with hi | ⟨hi, hi'⟩ <;> rcases hMod j with hj | ⟨hj, hj'⟩ <;> omega
  intro i j hCell
  by_contra hNe
  have hJ := grounded_junction_injective C
  have hDis : Disjoint ({C.junction i, C.junction (C.next i)} : Set V)
      {C.junction j, C.junction (C.next j)} := by
    refine Set.disjoint_left.mpr ?_
    rintro _ (h | h) (h' | h')
    · exact hNe (hJ (h.symm.trans h'))
    · exact C.consecutive_cells j (hCell.symm.trans (congrArg C.cell (hJ (h.symm.trans h'))))
    · exact C.consecutive_cells i (hCell.trans (congrArg C.cell (hJ (h.symm.trans h'))).symm)
    · exact hNe (hNext (hJ (h.symm.trans h')))
  have hCard := ncard_le_ncard (union_subset (grounded_block_ends_in_cell_boundary C i)
    (hCell.symm ▸ grounded_block_ends_in_cell_boundary C j))
  rw [ncard_union_eq hDis, ncard_pair (grounded_block_ends_ne C i),
    ncard_pair (grounded_block_ends_ne C j)] at hCard
  exact C.cell_small i hCard

private theorem grounded_cycle_vertices_eq_iUnion_blocks {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) : C.vertices = ⋃ j, twWalkVertices (C.path j) := by
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, hvE⟩ := (C.cycle.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil).mp hv
    obtain ⟨i, hi⟩ := (C.mem_edges_iff e).mp he
    exact mem_iUnion.mpr ⟨i, Walk.mem_support_of_mem_edges hi hvE⟩
  · intro hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    obtain ⟨e, he, hvE⟩ := ((C.path i).mem_support_iff_exists_mem_edges_of_not_nil
      (fun h => (C.path_nonempty i).ne' h.length_eq_zero)).mp hi
    exact Walk.mem_support_of_mem_edges ((C.mem_edges_iff e).mpr ⟨i, he⟩) hvE

private theorem exists_walk_of_consecutive_blocks {V : Type} {G : SimpleGraph V} {m : ℕ}
    (v : Fin (m + 1) → V) (P : ∀ i : Fin m, G.Walk (v i.castSucc) (v i.succ)) :
    ∃ w : G.Walk (v 0) (v (Fin.last m)), w.darts = (List.ofFn fun i => (P i).darts).flatten := by
  induction m with
  | zero =>
    refine ⟨.nil, ?_⟩
    simp
  | succ m ih =>
    let u : Fin (m + 1) → V := v ∘ Fin.succ
    let Q (i : Fin m) : G.Walk (u i.castSucc) (u i.succ) := P i.succ
    obtain ⟨q, hq⟩ := ih u Q
    let first : G.Walk (v 0) (u 0) := (P 0).copy (congrArg v (Fin.ext rfl)) rfl
    let tail : G.Walk (u 0) (v (Fin.last (m + 1))) := q.copy rfl (congrArg v (Fin.ext rfl))
    refine ⟨first.append tail, ?_⟩
    simp only [first, tail, Walk.darts_append, Walk.darts_copy, hq, List.ofFn_succ, List.flatten_cons, Q]

private theorem exists_walk_of_cyclic_blocks {V : Type} {G : SimpleGraph V}
    {m : ℕ} (hm : 0 < m) (v : Fin m → V) (next : Fin m → Fin m)
    (hNext : ∀ i, (next i).val = (i.val + 1) % m)
    (P : ∀ i, G.Walk (v i) (v (next i))) :
    ∃ a, ∃ w : G.Walk a a, w.darts = (List.ofFn fun i => (P i).darts).flatten := by
  let u (i : Fin (m + 1)) := v ⟨i.val % m, Nat.mod_lt _ hm⟩
  have hs (i : Fin m) : u i.castSucc = v i :=
    congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have ht (i : Fin m) : u i.succ = v (next i) := congrArg v (Fin.ext (hNext i).symm)
  let Q (i : Fin m) := (P i).copy (hs i).symm (ht i).symm
  obtain ⟨q, hq⟩ := exists_walk_of_consecutive_blocks u Q
  have he : u (Fin.last m) = u 0 := congrArg v (Fin.ext (by simp))
  refine ⟨u 0, q.copy rfl he, ?_⟩
  simpa only [Walk.darts_copy, Q] using hq

/-- Replace one block of a grounded cycle by a path in its cell. The
trace and all other blocks are kept, provided the new interior is
disjoint from the other blocks. -/
theorem exists_groundedCycle_of_replace_block {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) (k : Fin C.blocks)
    (p : G.Walk (C.junction k) (C.junction (C.next k))) (hp : p.IsPath) (hpLen : 0 < p.length)
    (hCell : ∀ e, e.val ∈ p.edges → e ∈ R.rendition.dec.cellEdges (C.cell k))
    (hOff : ∀ j, j ≠ k → twWalkVertices p ∩ twWalkVertices (C.path j) ⊆
      {C.junction k, C.junction (C.next k)})
    (hOffE : ∀ j, j ≠ k → Disjoint p.edgeSet (C.path j).edgeSet) :
    ∃ E : R.GroundedCycle, E.trace = C.trace ∧
      E.vertices = twWalkVertices p ∪ ⋃ j ∈ ({k} : Set (Fin C.blocks))ᶜ, twWalkVertices (C.path j) := by
  classical
  let P := Function.update C.path k p
  have hP : ∀ j, 0 < (P j).length := by
    intro j
    by_cases h : j = k
    · subst j
      simpa [P] using hpLen
    · simpa only [P, Function.update_of_ne h] using C.path_nonempty j
  obtain ⟨a, W, hW⟩ := exists_walk_of_cyclic_blocks (by have := C.uses_multiple_cells; omega)
    C.junction C.next C.next_eq P
  have hMapped {A : Type} (f : G.Dart → A) (hN : (C.cycle.darts.map f).Nodup)
      (hpN : (p.darts.map f).Nodup)
      (hDis : ∀ j, j ≠ k → (p.darts.map f).Disjoint ((C.path j).darts.map f)) :
      (W.darts.map f).Nodup := by
    obtain ⟨hOldN, hOldDis⟩ := grounded_block_lists C f hN
    let L (j : Fin C.blocks) := (P j).darts.map f
    have hEq : List.ofFn L = (List.ofFn fun j => (P j).darts).map (List.map f) := List.map_ofFn.symm
    rw [hW, List.map_flatten, ← hEq, List.nodup_flatten]
    refine ⟨?_, List.pairwise_ofFn.mpr ?_⟩
    · intro l hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      by_cases h : j = k
      · subst j
        simpa [L, P] using hpN
      · simpa only [L, P, Function.update_of_ne h] using hOldN j
    · intro i j hij
      by_cases hi : i = k
      · subst i
        simpa only [L, P, Function.update_self, Function.update_of_ne hij.ne'] using hDis j hij.ne'
      · by_cases hj : j = k
        · subst j
          simpa only [L, P, Function.update_self, Function.update_of_ne hi] using (hDis i hi).symm
        · simpa only [L, P, Function.update_of_ne hi, Function.update_of_ne hj] using hOldDis hij.ne
  have hOldV : (C.cycle.darts.map (·.fst)).Nodup :=
    C.cycle.map_fst_darts ▸ C.isCycle.nodup_dropLast_support
  have hpV : (p.darts.map (·.fst)).Nodup :=
    p.map_fst_darts ▸ (List.dropLast_sublist _).nodup hp.support_nodup
  have hLast : C.junction (C.next k) ∉ p.darts.map (·.fst) := by
    have hN := hp.support_nodup
    rw [← p.map_fst_darts_append] at hN
    exact fun h => List.disjoint_left.mp (List.disjoint_of_nodup_append hN) h (by simp)
  have hV : (W.darts.map (·.fst)).Nodup := by
    apply hMapped (·.fst) hOldV hpV
    intro j hj
    refine List.disjoint_left.mpr fun v hv h' => ?_
    have hIn (u v : V) (q : G.Walk u v) : q.darts.map (·.fst) ⊆ q.support := by
      rw [q.map_fst_darts]
      exact List.dropLast_subset _
    rcases hOff j hj ⟨hIn _ _ p hv, hIn _ _ (C.path j) h'⟩ with hv' | hv'
    · have hStart : C.junction k ∈ (C.path k).darts.map (·.fst) := by
        rw [← (C.path k).cons_tail_eq (fun h => (C.path_nonempty k).ne' h.length_eq_zero)]
        exact List.mem_cons_self
      exact List.disjoint_left.mp ((grounded_block_lists C (·.fst) hOldV).2 hj.symm) hStart (hv' ▸ h')
    · exact hLast (hv' ▸ hv)
  have hE : (W.darts.map Dart.edge).Nodup := hMapped Dart.edge
    (C.cycle.edges_eq_map_darts ▸ C.isCycle.isTrail.edges_nodup)
    (p.edges_eq_map_darts ▸ hp.isTrail.edges_nodup) fun j hj => by
      rw [← p.edges_eq_map_darts, ← (C.path j).edges_eq_map_darts]
      exact List.disjoint_left.mpr fun e he hf => Set.disjoint_left.mp (hOffE j hj) he hf
  have hNot : W ≠ .nil := by
    intro he
    have hNon : (P k).darts ≠ [] := fun h => (hP k).ne' (Walk.darts_eq_nil.mp h).length_eq_zero
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hNon
    have hIn : d ∈ W.darts := hW.symm ▸ List.mem_flatten.mpr
      ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, hd⟩
    simp [he] at hIn
  have hCycle : W.IsCycle := (Walk.isCycle_def W).mpr ⟨(Walk.isTrail_def W).mpr hE, hNot,
    W.tail_support_perm_dropLast_support.nodup_iff.mpr (W.map_fst_darts ▸ hV)⟩
  let E : R.GroundedCycle := { C with
    path := P
    path_nonempty := hP
    path_in_cell := by
      intro j e he
      by_cases h : j = k
      · subst j
        exact hCell e (by simpa [P] using he)
      · exact C.path_in_cell j e (by simpa only [P, Function.update_of_ne h] using he)
    start := a
    cycle := W
    isCycle := hCycle
    cycle_blocks := hW }
  refine ⟨E, rfl, (grounded_cycle_vertices_eq_iUnion_blocks E).trans ?_⟩
  ext v
  change (v ∈ ⋃ j, twWalkVertices (P j)) ↔
    v ∈ twWalkVertices p ∪ ⋃ j ∈ ({k} : Set (Fin C.blocks))ᶜ, twWalkVertices (C.path j)
  constructor
  · intro hv
    obtain ⟨j, hj⟩ := mem_iUnion.mp hv
    by_cases h : j = k
    · subst j
      exact Or.inl (by simpa [P] using hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, h, by simpa only [P, Function.update_of_ne h] using hj⟩)
  · rintro (hp' | hv)
    · exact mem_iUnion.mpr ⟨k, by simpa [P] using hp'⟩
    · obtain ⟨j, hj, hjv⟩ := mem_iUnion₂.mp hv
      exact mem_iUnion.mpr ⟨j, by simpa only [P, Function.update_of_ne hj] using hjv⟩

/-- Replacing a block through a third contact by a path avoiding that
contact changes exactly one node of the cycle and keeps its trace. -/
theorem exists_groundedCycle_of_avoid_third_contact {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : GM09.CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (k : Fin C.blocks) {w : V}
    (hw : w ∈ (C.path k).support) (hwNe : w ∉ ({C.junction k, C.junction (C.next k)} : Set V))
    (hwNode : w ∈ R.rendition.dec.nodes)
    (p : G.Walk (C.junction k) (C.junction (C.next k))) (hp : p.IsPath) (hpLen : 0 < p.length)
    (hpOff : w ∉ p.support)
    (hCell : ∀ e, e.val ∈ p.edges → e ∈ R.rendition.dec.cellEdges (C.cell k)) :
    ∃ E : R.GroundedCycle, E.trace = C.trace ∧
      E.vertices ∩ R.rendition.dec.nodes = (C.vertices ∩ R.rendition.dec.nodes) \ {w} ∧
      E.vertices ⊆ C.vertices ∪ twWalkVertices p := by
  let d := R.rendition.dec
  let A : Set V := {C.junction k, C.junction (C.next k)}
  have hwBd : w ∈ d.boundary (C.cell k) := by
    by_contra h
    exact hwNode _ (C.cell_mem k) ⟨grounded_block_support_in_cell C k hw, h⟩
  have hBd : d.boundary (C.cell k) = insert w A := by
    have hSub : insert w A ⊆ d.boundary (C.cell k) := insert_subset hwBd
      (grounded_block_ends_in_cell_boundary C k)
    have hCard : (insert w A).ncard = 3 := by
      rw [ncard_insert_of_notMem hwNe, show A.ncard = 2 from ncard_pair (grounded_block_ends_ne C k)]
    have hSmall := C.cell_small k
    change ¬ 4 ≤ (d.boundary (C.cell k)).ncard at hSmall
    exact (Set.eq_of_subset_of_ncard_le hSub (by omega)).symm
  have hpIn {v : V} (hv : v ∈ p.support) : R.point v ∈ C.cell k := by
    obtain ⟨e, he, hvE⟩ := (p.mem_support_iff_exists_mem_edges_of_not_nil
      (fun h => hpLen.ne' h.length_eq_zero)).mp hv
    let f : G.edgeSet := ⟨e, p.edges_subset_edgeSet he⟩
    exact hCell f he ((d.drawing.line_vertices f v).mpr hvE)
  have hpNodes {v : V} (hv : v ∈ p.support) (hNode : v ∈ d.nodes) : v ∈ A := by
    have h : v ∈ d.boundary (C.cell k) := by
      by_contra h
      exact hNode _ (C.cell_mem k) ⟨hpIn hv, h⟩
    rw [hBd] at h
    exact h.resolve_left (fun he => hpOff (he ▸ hv))
  have hNew (j) (hj : j ≠ k) : twWalkVertices p ∩ twWalkVertices (C.path j) ⊆ A := by
    rintro v ⟨hv, hv'⟩
    have hNode := d.shared_cell_vertices hS (C.cell_mem k) (C.cell_mem j)
      ((grounded_block_cells_injective C).ne hj.symm) ⟨hpIn hv, grounded_block_support_in_cell C j hv'⟩
    exact hpNodes hv hNode
  have hNewE (j) (hj : j ≠ k) : Disjoint p.edgeSet (C.path j).edgeSet := by
    refine Set.disjoint_left.mpr fun f hf hf' => ?_
    obtain ⟨⟨a, b⟩, hfEq⟩ := Sym2.mk_surjective f
    let e : G.edgeSet := ⟨f, p.edges_subset_edgeSet hf⟩
    obtain ⟨z, hz, hzOff⟩ := GM14.IsLineWithEnds.nonempty_sdiff_pair
      (d.drawing.ends e (x := a) (y := b) hfEq.symm)
    obtain ⟨v, rfl⟩ := d.meet_vertices (C.cell_mem k) (C.cell_mem j)
      ((grounded_block_cells_injective C).ne hj.symm) ⟨hCell e hf hz, C.path_in_cell j e hf' hz⟩
    have hv := (d.drawing.line_vertices e v).mp hz
    change v ∈ f at hv
    rw [← hfEq] at hv
    exact hzOff ((Sym2.mem_iff.mp hv).imp (congrArg R.point) (congrArg R.point))
  obtain ⟨E, hTrace, hE⟩ := exists_groundedCycle_of_replace_block C k p hp hpLen hCell hNew hNewE
  have hA : A ⊆ twWalkVertices (C.path k) ∩ twWalkVertices p := by
    rintro _ (rfl | rfl)
    · exact ⟨(C.path k).start_mem_support, p.start_mem_support⟩
    · exact ⟨(C.path k).end_mem_support, p.end_mem_support⟩
  have hOther (j) (hj : j ≠ k) : w ∉ (C.path j).support := by
    intro hw'
    rcases (grounded_block_path_properties C).2.2 hj.symm hw hw' with he | he
    · exact hwNe (Or.inl (R.point.injective he))
    · exact hwNe (Or.inr (R.point.injective he))
  refine ⟨E, hTrace, ?_, ?_⟩
  · ext v
    rw [hE, grounded_cycle_vertices_eq_iUnion_blocks C]
    constructor
    · rintro ⟨hv | hv, hvNode⟩
      · exact ⟨⟨mem_iUnion.mpr ⟨k, (hA (hpNodes hv hvNode)).1⟩, hvNode⟩,
          fun h => hpOff ((mem_singleton_iff.mp h) ▸ hv)⟩
      · obtain ⟨j, hj, hv⟩ := mem_iUnion₂.mp hv
        exact ⟨⟨mem_iUnion.mpr ⟨j, hv⟩, hvNode⟩, fun h => hOther j hj ((mem_singleton_iff.mp h) ▸ hv)⟩
    · rintro ⟨⟨hv, hvNode⟩, hvOff⟩
      obtain ⟨j, hv⟩ := mem_iUnion.mp hv
      by_cases h : j = k
      · subst j
        have hvBd : v ∈ d.boundary (C.cell k) := by
          by_contra h
          exact hvNode _ (C.cell_mem k) ⟨grounded_block_support_in_cell C k hv, h⟩
        rw [hBd] at hvBd
        exact ⟨Or.inl (hA (hvBd.resolve_left hvOff)).2, hvNode⟩
      · exact ⟨Or.inr (mem_iUnion₂.mpr ⟨j, h, hv⟩), hvNode⟩
  · rw [hE, grounded_cycle_vertices_eq_iUnion_blocks C]
    rintro v (hv | hv)
    · exact Or.inr hv
    · obtain ⟨j, _, hv⟩ := mem_iUnion₂.mp hv
      exact Or.inl (mem_iUnion.mpr ⟨j, hv⟩)

/-- The same-trace deletion of a third contact is compatible with all
other cycles of a nest. Their disks and walks are preserved. -/
theorem exists_nest_of_avoid_third_contact {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : GM09.CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω} {n : ℕ}
    (C : R.Nest n) (i : Fin n) (k : Fin (C.cycle i).blocks) {w : V}
    (hw : w ∈ ((C.cycle i).path k).support)
    (hwNe : w ∉ ({(C.cycle i).junction k, (C.cycle i).junction ((C.cycle i).next k)} : Set V))
    (hwNode : w ∈ R.rendition.dec.nodes)
    (p : G.Walk ((C.cycle i).junction k) ((C.cycle i).junction ((C.cycle i).next k)))
    (hp : p.IsPath) (hpLen : 0 < p.length) (hpOff : w ∉ p.support)
    (hCell : ∀ e, e.val ∈ p.edges → e ∈ R.rendition.dec.cellEdges ((C.cycle i).cell k)) :
    ∃ E : R.Nest n, E.disk = C.disk ∧ (∀ j, j ≠ i → E.cycle j = C.cycle j) ∧
      (E.cycle i).vertices ∩ R.rendition.dec.nodes = ((C.cycle i).vertices ∩ R.rendition.dec.nodes) \ {w} := by
  classical
  let d := R.rendition.dec
  obtain ⟨F, hTrace, hNodes, hSupport⟩ := exists_groundedCycle_of_avoid_third_contact hS
    (C.cycle i) k hw hwNe hwNode p hp hpLen hpOff hCell
  have hN (j : Fin n) (q : Fin (C.cycle j).blocks) :
      ({(C.cycle j).junction q, (C.cycle j).junction ((C.cycle j).next q)} : Set V) ⊆ (C.cycle j).vertices := by
    rw [grounded_cycle_vertices_eq_iUnion_blocks]
    rintro _ (rfl | rfl)
    · exact mem_iUnion.mpr ⟨q, ((C.cycle j).path q).start_mem_support⟩
    · exact mem_iUnion.mpr ⟨q, ((C.cycle j).path q).end_mem_support⟩
  have hDiff (j : Fin n) (hj : i ≠ j) (q : Fin (C.cycle j).blocks) :
      (C.cycle i).cell k ≠ (C.cycle j).cell q := by
    intro h
    have hDis := (C.disjoint hj).mono (hN i k) (hN j q)
    have hCount := ncard_le_ncard (union_subset (grounded_block_ends_in_cell_boundary (C.cycle i) k)
      (h.symm ▸ grounded_block_ends_in_cell_boundary (C.cycle j) q))
    rw [ncard_union_eq hDis, ncard_pair (grounded_block_ends_ne (C.cycle i) k),
      ncard_pair (grounded_block_ends_ne (C.cycle j) q)] at hCount
    exact (C.cycle i).cell_small k hCount
  have hFDis (j : Fin n) (hj : i ≠ j) : Disjoint F.vertices (C.cycle j).vertices := by
    refine Set.disjoint_left.mpr fun v hv hv' => ?_
    rcases hSupport hv with h | h
    · exact Set.disjoint_left.mp (C.disjoint hj) h hv'
    · obtain ⟨e, he, hve⟩ := (p.mem_support_iff_exists_mem_edges_of_not_nil
        (fun h => hpLen.ne' h.length_eq_zero)).mp h
      let f : G.edgeSet := ⟨e, p.edges_subset_edgeSet he⟩
      have hvIn := hCell f he ((d.drawing.line_vertices f v).mpr hve)
      obtain ⟨q, hq⟩ := mem_iUnion.mp (grounded_cycle_vertices_eq_iUnion_blocks (C.cycle j) ▸ hv')
      have hvNode := d.shared_cell_vertices hS ((C.cycle i).cell_mem k) ((C.cycle j).cell_mem q)
        (hDiff j hj q) ⟨hvIn, grounded_block_support_in_cell (C.cycle j) q hq⟩
      have hvC : v ∈ ((C.cycle i).vertices ∩ d.nodes) \ {w} := hNodes ▸ ⟨hv, hvNode⟩
      exact Set.disjoint_left.mp (C.disjoint hj) hvC.1.1 hv'
  let D : R.Nest n := { C with
    cycle := Function.update C.cycle i F
    trace := by
      intro j
      by_cases h : j = i
      · subst j
        simpa only [Function.update_self, hTrace] using C.trace i
      · simpa only [Function.update_of_ne h] using C.trace j
    disjoint := by
      intro j l hjl
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self, Function.update_of_ne hjl.symm] using hFDis l hjl
      · by_cases hl : l = i
        · subst l
          have hij : i ≠ j := fun h => hj h.symm
          simpa only [Function.update_of_ne hj, Function.update_self] using (hFDis j hij).symm
        · simpa only [Function.update_of_ne hj, Function.update_of_ne hl] using C.disjoint hjl }
  exact ⟨D, rfl, fun j hj => by simp only [D, Function.update_of_ne hj],
    by simpa only [D, Function.update_self] using hNodes⟩

end Paper2.ExtTW2022
