module

public import Paper2.ExtNT2016.LadderFaces
public import Paper2.ExtNT2016.CellAssignment

/-! Cyclic boundary lists obtained by following the replacement paths
of the ladder in face order. Each listed vertex occurs once. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

abbrev DirectedSegment := LadderEdge × Bool

def DirectedSegment.start (d : DirectedSegment) : LadderVertex :=
  if d.2 then d.1.finish else d.1.start

def DirectedSegment.finish (d : DirectedSegment) : LadderVertex :=
  if d.2 then d.1.start else d.1.finish

/-- The flag reverses the replacement path. -/
def LadderFace.steps : LadderFace → List DirectedSegment
  | .rim s => List.ofFn fun i : Fin 104 => (.rim s i, false)
  | .cell i => [(.rim 0 i, false), (.rung (i + 1), false),
      (.rim 1 i, true), (.rung i, true)]

theorem uses_iff_step (F : LadderFace) (e : LadderEdge) :
    F.uses e ↔ ∃ d ∈ F.steps, d.1 = e := by
  cases F with
  | rim s =>
    cases e with
    | rim t j =>
      constructor
      · intro he
        change s = t at he
        subst t
        exact ⟨(.rim s j, false), List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
      · rintro ⟨d, hd, he⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
        exact (LadderEdge.rim.inj he).1
    | rung j =>
      constructor
      · exact False.elim
      · rintro ⟨d, hd, he⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
        exact LadderEdge.noConfusion he
  | cell i =>
    cases e with
    | rung j => simp [LadderFace.uses, LadderFace.steps, eq_comm, or_comm]
    | rim s j =>
      fin_cases s <;> simp [LadderFace.uses, LadderFace.steps, eq_comm, or_comm]

private theorem steps_edges_nodup (F : LadderFace) : (F.steps.map Prod.fst).Nodup := by
  cases F with
  | rim s =>
    rw [LadderFace.steps, List.map_ofFn, List.nodup_ofFn]
    exact fun _ _ h => LadderEdge.rim.inj h |>.2
  | cell i =>
    have hi : i ≠ i + 1 := fun h => LadderEdge.ends_ne (.rim 0 i) (congrArg (Prod.mk 0) h)
    simp [LadderFace.steps, hi.symm]

private theorem steps_starts_nodup (F : LadderFace) :
    (F.steps.map DirectedSegment.start).Nodup := by
  cases F with
  | rim s =>
    rw [LadderFace.steps, List.map_ofFn, List.nodup_ofFn]
    exact fun _ _ h => congrArg Prod.snd h
  | cell i =>
    have hi : i ≠ i + 1 := fun h => LadderEdge.ends_ne (.rim 0 i) (congrArg (Prod.mk 0) h)
    simp [LadderFace.steps, DirectedSegment.start, OrdinaryPinwheel.LadderEdge.start,
      OrdinaryPinwheel.LadderEdge.finish, hi, hi.symm]

private theorem finish_is_start {F : LadderFace} {d : DirectedSegment} (hd : d ∈ F.steps) :
    ∃ c ∈ F.steps, DirectedSegment.start c = DirectedSegment.finish d := by
  cases F with
  | rim s =>
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact ⟨(.rim s (i + 1), false), List.mem_ofFn.mpr ⟨i + 1, rfl⟩, rfl⟩
  | cell i =>
    simp only [LadderFace.steps, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨(.rung (i + 1), false), by simp [LadderFace.steps], rfl⟩
    · exact ⟨(.rim 1 i, true), by simp [LadderFace.steps], rfl⟩
    · exact ⟨(.rung i, true), by simp [LadderFace.steps], rfl⟩
    · exact ⟨(.rim 0 i, false), by simp [LadderFace.steps], rfl⟩

variable {V : Type} {G : SimpleGraph V}

def directedPath (S : LadderSubdivision G) (d : DirectedSegment) :
    G.Walk (S.vertex (DirectedSegment.start d)) (S.vertex (DirectedSegment.finish d)) :=
  match d with
  | (e, false) => S.path e
  | (e, true) => (S.path e).reverse

private theorem directedPath_path (S : LadderSubdivision G) (d : DirectedSegment) :
    (directedPath S d).IsPath := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact S.isPath e
  · exact (S.isPath e).reverse

theorem directedPath_nonnil (S : LadderSubdivision G) (d : DirectedSegment) :
    ¬ (directedPath S d).Nil := by
  obtain ⟨e, b⟩ := d
  intro hn
  have he := S.vertex.injective hn.eq
  cases b
  · exact LadderEdge.ends_ne e he
  · exact LadderEdge.ends_ne e he.symm

private theorem directedPath_support (S : LadderSubdivision G) (d : DirectedSegment) {x : V} :
    x ∈ (directedPath S d).support ↔ x ∈ (S.path d.1).support := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · change x ∈ (S.path e).reverse.support ↔ x ∈ (S.path e).support
    rw [Walk.support_reverse, List.mem_reverse]

def stepPrefix (S : LadderSubdivision G) (d : DirectedSegment) : List V :=
  (directedPath S d).dropLast.support

private theorem mem_stepPrefix (S : LadderSubdivision G) (d : DirectedSegment) {x : V} :
    x ∈ stepPrefix S d ↔
      x ∈ (S.path d.1).support ∧ x ≠ S.vertex (DirectedSegment.finish d) := by
  let p := directedPath S d
  have h := p.support_dropLast_concat (directedPath_nonnil S d)
  have hn := (directedPath_path S d).support_nodup
  rw [← h] at hn
  have hlast : S.vertex (DirectedSegment.finish d) ∉ p.dropLast.support :=
    fun hm => List.disjoint_of_nodup_append hn hm (by simp)
  rw [← directedPath_support S d]
  change x ∈ p.dropLast.support ↔ x ∈ p.support ∧ x ≠ S.vertex (DirectedSegment.finish d)
  rw [← h, List.mem_append, List.mem_singleton]
  exact ⟨fun hx => ⟨Or.inl hx, fun he => hlast (he ▸ hx)⟩, fun hx => hx.1.resolve_right hx.2⟩

private theorem stepPrefix_start (S : LadderSubdivision G) (d : DirectedSegment) :
    S.vertex (DirectedSegment.start d) ∈ stepPrefix S d :=
  (directedPath S d).dropLast.start_mem_support

private theorem stepPrefix_owner (S : LadderSubdivision G) (d : DirectedSegment) {x : V}
    (h : x ∈ stepPrefix S d) :
    x = S.vertex (DirectedSegment.start d) ∨ x ∈ S.interior d.1 := by
  obtain ⟨hs, hf⟩ := (mem_stepPrefix S d).mp h
  by_cases he : x = S.vertex (DirectedSegment.start d)
  · exact Or.inl he
  · obtain ⟨e, b⟩ := d
    cases b
    · exact Or.inr ⟨hs, he, hf⟩
    · exact Or.inr ⟨hs, hf, he⟩

/-- The boundary order lists each directed segment up to its final
vertex, which is the initial vertex of the following segment. -/
@[no_expose] def LadderFace.boundaryList (F : LadderFace) (S : LadderSubdivision G) : List V :=
  F.steps.flatMap (stepPrefix S)

theorem LadderFace.boundaryList_eq (F : LadderFace) (S : LadderSubdivision G) :
    F.boundaryList S = F.steps.flatMap (stepPrefix S) := by
  unfold boundaryList
  rfl

theorem LadderFace.mem_boundaryList (F : LadderFace) (S : LadderSubdivision G) (x : V) :
    x ∈ F.boundaryList S ↔ x ∈ F.boundary S := by
  constructor
  · intro hx
    obtain ⟨d, hd, hx'⟩ := List.mem_flatMap.mp hx
    exact ⟨d.1, (uses_iff_step F d.1).mpr ⟨d, hd, rfl⟩, ((mem_stepPrefix S d).mp hx').1⟩
  · rintro ⟨e, he, hx⟩
    obtain ⟨d, hd, hde⟩ := (uses_iff_step F e).mp he
    by_cases he' : x = S.vertex (DirectedSegment.finish d)
    · obtain ⟨c, hc, hcd⟩ := finish_is_start hd
      exact List.mem_flatMap.mpr ⟨c, hc, (he'.trans (congrArg S.vertex hcd).symm).symm ▸
        stepPrefix_start S c⟩
    · exact List.mem_flatMap.mpr ⟨d, hd, (mem_stepPrefix S d).mpr ⟨hde.symm ▸ hx, he'⟩⟩

theorem LadderFace.boundaryList_nodup (F : LadderFace) (S : LadderSubdivision G) :
    (F.boundaryList S).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun d _ => (directedPath_path S d).dropLast.support_nodup, ?_⟩
  have he : F.steps.Pairwise (fun d c => d.1 ≠ c.1) :=
    List.pairwise_map.mp (steps_edges_nodup F)
  have hs : F.steps.Pairwise (fun d c => DirectedSegment.start d ≠ DirectedSegment.start c) :=
    List.pairwise_map.mp (steps_starts_nodup F)
  refine (he.and hs).imp ?_
  intro d c h x hx hy
  rcases stepPrefix_owner S d hx with rfl | hx'
  · rcases stepPrefix_owner S c hy with hh | hy'
    · exact h.2 (S.vertex.injective hh)
    · exact S.avoidsBranches c.1 _ hy'.1 hy'.2.1 hy'.2.2 (mem_range_self _)
  · rcases stepPrefix_owner S c hy with rfl | hy'
    · exact S.avoidsBranches d.1 _ hx'.1 hx'.2.1 hx'.2.2 (mem_range_self _)
    · exact S.privateInteriors h.1 x hx'.1 hx'.2.1 hx'.2.2 hy'.1 hy'.2.1 hy'.2.2

theorem LadderFace.boundaryList_length (F : LadderFace) (S : LadderSubdivision G) :
    4 ≤ (F.boundaryList S).length := by
  have h (ds : List DirectedSegment) : ds.length ≤ (ds.flatMap (stepPrefix S)).length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have hd := List.length_pos_of_mem (stepPrefix_start S d)
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  have hlen : 4 ≤ F.steps.length := by
    cases F with
    | rim s =>
      rw [LadderFace.steps, List.length_ofFn]
      decide
    | cell i =>
      change 4 ≤ 4
      exact le_rfl
  change 4 ≤ (F.steps.flatMap (stepPrefix S)).length
  exact hlen.trans (h F.steps)

/-- The four directed segments in the order of the cell boundary list. -/
def cellStep (i : Fin 104) : Fin 4 → DirectedSegment :=
  ![(.rim 0 i, false), (.rung (i + 1), false), (.rim 1 i, true), (.rung i, true)]

def cellCorner (i : Fin 104) (j : Fin 4) : LadderVertex := (cellStep i j).start

theorem cellStep_finish (i : Fin 104) (j : Fin 4) :
    (cellStep i j).finish = cellCorner i (j + 1) := by
  fin_cases j <;> rfl

theorem cellCorner_injective (i : Fin 104) : Function.Injective (cellCorner i) := by
  have hi : i ≠ i + 1 := fun h => LadderEdge.ends_ne (.rim 0 i) (congrArg (Prod.mk 0) h)
  intro j k h
  fin_cases j <;> fin_cases k <;>
    simp_all [cellCorner, cellStep, DirectedSegment.start, LadderEdge.start, LadderEdge.finish,
      Matrix.cons_val_two, Matrix.cons_val_three]

theorem cellStep_edge_injective (i : Fin 104) : Function.Injective (fun j => (cellStep i j).1) := by
  have hi : i ≠ i + 1 := fun h => LadderEdge.ends_ne (.rim 0 i) (congrArg (Prod.mk 0) h)
  intro j k h
  fin_cases j <;> fin_cases k <;>
    simp_all [cellStep, Matrix.cons_val_two, Matrix.cons_val_three]

/-- A directed position in a cell segment. The following segment owns
the final vertex of each segment. -/
structure CellPosition (S : LadderSubdivision G) (i : Fin 104) where
  step : Fin 4
  offset : ℕ
  isLt : offset < (S.path (cellStep i step).1).length

namespace CellPosition

variable {S : LadderSubdivision G} {i : Fin 104}

def originalIndex (p : CellPosition S i) : ℕ :=
  if (cellStep i p.step).2 then (S.path (cellStep i p.step).1).length - p.offset else p.offset

def vertex (p : CellPosition S i) : V :=
  (S.path (cellStep i p.step).1).getVert p.originalIndex

def slot (p : CellPosition S i) : Fin 8 :=
  ⟨2 * p.step.val + if p.offset = 0 then 0 else 1, by have := p.step.isLt; split <;> omega⟩

theorem originalIndex_le (p : CellPosition S i) :
    p.originalIndex ≤ (S.path (cellStep i p.step).1).length := by
  unfold originalIndex
  split
  · exact Nat.sub_le ..
  · exact p.isLt.le

theorem vertex_of_offset_zero (p : CellPosition S i) (hp : p.offset = 0) :
    p.vertex = S.vertex (cellCorner i p.step) := by
  simp only [vertex, originalIndex, hp, Nat.sub_zero, cellCorner, DirectedSegment.start]
  split <;> simp

theorem vertex_interior (p : CellPosition S i) (hp : 0 < p.offset) :
    p.vertex ∈ S.interior (cellStep i p.step).1 := by
  let e := (cellStep i p.step).1
  have hlo : 0 < p.originalIndex := by
    unfold originalIndex
    split <;> have := p.isLt <;> omega
  have hhi : p.originalIndex < (S.path e).length := by
    have := p.isLt
    dsimp only [e, originalIndex]
    split <;> omega
  refine ⟨(S.path e).getVert_mem_support _, ?_, ?_⟩
  · exact fun h => hlo.ne' ((S.isPath e).getVert_eq_start_iff hhi.le |>.mp h)
  · exact fun h => hhi.ne ((S.isPath e).getVert_eq_end_iff hhi.le |>.mp h)

def index (p : CellPosition S i) : ℕ :=
  (![0, (S.path (.rim 0 i)).length,
      (S.path (.rim 0 i)).length + (S.path (.rung (i + 1))).length,
      (S.path (.rim 0 i)).length + (S.path (.rung (i + 1))).length + (S.path (.rim 1 i)).length] :
      Fin 4 → ℕ) p.step + p.offset

private theorem stepPrefix_length (d : DirectedSegment) :
    (stepPrefix S d).length = (S.path d.1).length := by
  rw [stepPrefix, Walk.length_support, Walk.length_dropLast]
  have hp := directedPath_nonnil S d
  have he := Nat.pos_of_ne_zero (fun h => hp (Walk.length_eq_zero_iff.mp h))
  rw [Nat.sub_add_cancel he]
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · exact Walk.length_reverse _

private theorem get_stepPrefix (p : CellPosition S i) :
    (stepPrefix S (cellStep i p.step))[p.offset]'(by rw [stepPrefix_length]; exact p.isLt) =
      p.vertex := by
  let d := cellStep i p.step
  have hd : (directedPath S d).length = (S.path d.1).length := by
    obtain ⟨e, b, he⟩ := (show ∃ e b, d = (e, b) from ⟨d.1, d.2, rfl⟩)
    rw [he]
    cases b
    · rfl
    · exact Walk.length_reverse _
  change (directedPath S d).dropLast.support[p.offset]'(by
    change p.offset < (stepPrefix S d).length
    rw [stepPrefix_length]
    exact p.isLt) = _
  rw [Walk.support_getElem_eq_getVert, Walk.getVert_dropLast (by rw [hd]; exact p.isLt)]
  change (directedPath S d).getVert p.offset =
    (S.path d.1).getVert (if d.2 then (S.path d.1).length - p.offset else p.offset)
  obtain ⟨e, b, he⟩ := (show ∃ e b, d = (e, b) from ⟨d.1, d.2, rfl⟩)
  rw [he]
  cases b
  · rfl
  · exact Walk.getVert_reverse _ _

private theorem boundary_eq : (LadderFace.cell i).boundaryList S =
    ((stepPrefix S (cellStep i 0) ++ stepPrefix S (cellStep i 1)) ++
      stepPrefix S (cellStep i 2)) ++ stepPrefix S (cellStep i 3) := by
  simp [LadderFace.boundaryList, LadderFace.steps, cellStep, List.append_assoc]

theorem index_lt (p : CellPosition S i) : p.index < ((LadderFace.cell i).boundaryList S).length := by
  obtain ⟨j, n, h⟩ := p
  fin_cases j <;> simp [index, boundary_eq, stepPrefix_length, cellStep] at h ⊢ <;> omega

theorem get_index (p : CellPosition S i) :
    ((LadderFace.cell i).boundaryList S)[p.index]'p.index_lt = p.vertex := by
  obtain ⟨j, n, h⟩ := p
  have hn (j : Fin 4) (hj : n < (S.path (cellStep i j).1).length) :
      (stepPrefix S (cellStep i j))[n]? = some (CellPosition.vertex ⟨j, n, hj⟩) := by
    rw [List.getElem?_eq_getElem (by rw [stepPrefix_length]; exact hj)]
    exact congrArg some (get_stepPrefix (⟨j, n, hj⟩ : CellPosition S i))
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, boundary_eq]
  let A := stepPrefix S (cellStep i 0)
  let B := stepPrefix S (cellStep i 1)
  let C := stepPrefix S (cellStep i 2)
  let D := stepPrefix S (cellStep i 3)
  have hA : A.length = (S.path (.rim 0 i)).length := stepPrefix_length _
  have hB : B.length = (S.path (.rung (i + 1))).length := stepPrefix_length _
  have hC : C.length = (S.path (.rim 1 i)).length := stepPrefix_length _
  fin_cases j
  · change n < (S.path (.rim 0 i)).length at h
    change (((A ++ B) ++ C) ++ D)[0 + n]? = _
    rw [Nat.zero_add, List.getElem?_append_left, List.getElem?_append_left, List.getElem?_append_left]
    · exact hn 0 h
    all_goals
      try simp only [List.length_append, hA]
      omega
  · change n < (S.path (.rung (i + 1))).length at h
    change (((A ++ B) ++ C) ++ D)[(S.path (.rim 0 i)).length + n]? = _
    rw [← hA, List.getElem?_append_left, List.getElem?_append_left, List.getElem?_append_right]
    · simpa using hn 1 h
    all_goals
      try simp only [List.length_append, hB]
      omega
  · change n < (S.path (.rim 1 i)).length at h
    change (((A ++ B) ++ C) ++ D)[(S.path (.rim 0 i)).length + (S.path (.rung (i + 1))).length + n]? = _
    rw [← hA, ← hB, ← List.length_append, List.getElem?_append_left, List.getElem?_append_right]
    · simpa using hn 2 h
    all_goals
      try simp only [List.length_append, hC]
      omega
  · change (((A ++ B) ++ C) ++ D)[(S.path (.rim 0 i)).length + (S.path (.rung (i + 1))).length +
      (S.path (.rim 1 i)).length + n]? = _
    rw [← hA, ← hB, ← hC, ← List.length_append, ← List.length_append, List.getElem?_append_right]
    · simpa using hn 3 h
    · omega

/-- Each index of the boundary list belongs to a directed segment. -/
theorem exists_index (n : ℕ) (hn : n < ((LadderFace.cell i).boundaryList S).length) :
    ∃ p : CellPosition S i, p.index = n := by
  simp only [boundary_eq, List.length_append, stepPrefix_length] at hn
  by_cases h₀ : n < (S.path (.rim 0 i)).length
  · exact ⟨⟨0, n, h₀⟩, Nat.zero_add _⟩
  by_cases h₁ : n < (S.path (.rim 0 i)).length + (S.path (.rung (i + 1))).length
  · refine ⟨⟨1, n - (S.path (.rim 0 i)).length, ?_⟩, ?_⟩
    · change _ < (S.path (.rung (i + 1))).length
      omega
    · dsimp [index]
      omega
  by_cases h₂ : n < (S.path (.rim 0 i)).length + (S.path (.rung (i + 1))).length + (S.path (.rim 1 i)).length
  · refine ⟨⟨2, n - ((S.path (.rim 0 i)).length + (S.path (.rung (i + 1))).length), ?_⟩, ?_⟩
    · change _ < (S.path (.rim 1 i)).length
      omega
    · dsimp [index]
      omega
  · change n < (S.path (.rim 0 i)).length + (S.path (.rung (i + 1))).length +
      (S.path (.rim 1 i)).length + (S.path (.rung i)).length at hn
    refine ⟨⟨3, n - ((S.path (.rim 0 i)).length + (S.path (.rung (i + 1))).length +
      (S.path (.rim 1 i)).length), ?_⟩, ?_⟩
    · change _ < (S.path (.rung i)).length
      omega
    · dsimp [index]
      omega

theorem order {p q : CellPosition S i} (h : p.index < q.index) :
    p.step < q.step ∨ (p.step = q.step ∧ p.offset < q.offset) := by
  obtain ⟨j, m, hm⟩ := p
  obtain ⟨k, n, hn⟩ := q
  fin_cases j <;> fin_cases k <;>
    simp [index, cellStep, Fin.lt_def] at hm hn h ⊢ <;> omega

theorem slot_order {p q : CellPosition S i} (hpq : p.index < q.index) :
    p.slot ≤ q.slot ∧ (p.slot = q.slot → p.slot.val % 2 = 1) := by
  have ho := order hpq
  simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def, slot] at ho ⊢
  split <;> split <;> omega

theorem on_segment (p : CellPosition S i) (j : Fin 4) :
    p.vertex ∈ (S.path (cellStep i j).1).support ↔ cellSlotOnSegment p.slot j := by
  suffices h : p.vertex ∈ (S.path (cellStep i j).1).support ↔
      p.step = j ∨ (p.offset = 0 ∧ p.step = j + 1) by
    rw [h]
    unfold cellSlotOnSegment slot
    have := j.isLt
    have := p.step.isLt
    simp only [Fin.ext_iff, Fin.val_add, Fin.val_one]
    split <;> omega
  by_cases hp : p.offset = 0
  · rw [p.vertex_of_offset_zero hp, branch_on_edge]
    have he (d : DirectedSegment) (v : LadderVertex) :
        (v = d.1.start ∨ v = d.1.finish) ↔ (v = d.start ∨ v = d.finish) := by
      obtain ⟨e, b⟩ := d
      cases b <;> simp [DirectedSegment.start, DirectedSegment.finish, or_comm]
    rw [he, cellStep_finish]
    change (_ = cellCorner i j ∨ _ = cellCorner i (j + 1)) ↔ _
    simp only [(cellCorner_injective i).eq_iff, hp, true_and]
  · have hP := p.vertex_interior (Nat.pos_of_ne_zero hp)
    simp only [hp, false_and, or_false]
    constructor
    · intro h
      by_contra hne
      have hn (w : LadderVertex) : p.vertex ≠ S.vertex w := fun hw =>
        S.avoidsBranches _ _ hP.1 hP.2.1 hP.2.2 ⟨w, hw.symm⟩
      exact S.privateInteriors ((cellStep_edge_injective i).ne hne) _
        hP.1 hP.2.1 hP.2.2 h (hn _) (hn _)
    · rintro rfl
      exact hP.1

end CellPosition

end Paper2.ExtNT2016
