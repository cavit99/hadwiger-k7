module

public import Paper2.ExtNT2016.LadderFaces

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

private theorem uses_iff_step (F : LadderFace) (e : LadderEdge) :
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

private def directedPath (S : LadderSubdivision G) (d : DirectedSegment) :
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

private theorem directedPath_nonnil (S : LadderSubdivision G) (d : DirectedSegment) :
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

private def stepPrefix (S : LadderSubdivision G) (d : DirectedSegment) : List V :=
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

end Paper2.ExtNT2016
