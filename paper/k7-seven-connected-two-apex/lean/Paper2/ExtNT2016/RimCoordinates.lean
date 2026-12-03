module

public import Paper2.ExtNT2016.FaceBoundaries

/-! Walk coordinates of a foot on either rim of a subdivided ladder. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

def rimBlocks (S : LadderSubdivision G) (s : Fin 2) : List (List V) :=
  List.ofFn fun j : Fin 104 => (S.path (.rim s j)).dropLast.support

private theorem rim_boundaryList_eq (S : LadderSubdivision G) (s : Fin 2) :
    (LadderFace.rim s).boundaryList S = (rimBlocks S s).flatten := by
  rw [LadderFace.boundaryList_eq, LadderFace.steps, List.flatMap_def, List.map_ofFn]
  rfl

private theorem locate_flatten {α : Type} (L : List (List α)) :
    ∀ (n : ℕ), n < L.flatten.length →
      ∃ (k : Fin L.length) (r : ℕ), r < (L.get k).length ∧
        n = (L.take k.val).flatten.length + r ∧ L.flatten[n]? = (L.get k)[r]? := by
  induction L with
  | nil => simp
  | cons A L ih =>
    intro n hn
    by_cases hA : n < A.length
    · refine ⟨⟨0, by simp⟩, n, hA, by simp, ?_⟩
      rw [List.flatten_cons, List.getElem?_append_left hA]
      rfl
    · have hle := Nat.le_of_not_gt hA
      have hm : n - A.length < L.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hn
        omega
      obtain ⟨k, r, hr, hn', hget⟩ := ih (n - A.length) hm
      refine ⟨k.succ, r, hr, ?_, ?_⟩
      · rw [Fin.val_succ, List.take_succ_cons, List.flatten_cons, List.length_append]
        omega
      · rw [List.flatten_cons, List.getElem?_append_right hle]
        exact hget

/-- A vertex of the rim order belongs to the half-open segment starting
at its branch column, with offset zero precisely at that branch vertex. -/
structure RimPosition (S : LadderSubdivision G) (s : Fin 2) where
  step : Fin 104
  offset : ℕ
  isLt : offset < (S.path (.rim s step)).length

namespace RimPosition

variable {S : LadderSubdivision G} {s : Fin 2}

def vertex (p : RimPosition S s) : V := (S.path (.rim s p.step)).getVert p.offset

def index (p : RimPosition S s) : ℕ :=
  ((rimBlocks S s).take p.step.val).flatten.length + p.offset

private theorem prefix_length (j : Fin 104) :
    (S.path (.rim s j)).dropLast.support.length = (S.path (.rim s j)).length := by
  rw [Walk.length_support, Walk.length_dropLast]
  have hn := segment_not_nil S (.rim s j)
  exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun he => hn (Walk.length_eq_zero_iff.mp he)))

theorem exists_position (q : Fin ((LadderFace.rim s).boundaryList S).length) :
    ∃ p : RimPosition S s, p.index = q.val ∧ p.vertex = ((LadderFace.rim s).boundaryList S).get q := by
  let L := rimBlocks S s
  have hlen : L.length = 104 := by simp [L, rimBlocks]
  have hq : q.val < L.flatten.length := by
    rw [← rim_boundaryList_eq]
    exact q.isLt
  obtain ⟨j, n, hn, he, hx⟩ := locate_flatten L q.val hq
  let k : Fin 104 := Fin.cast hlen j
  have hk : L.get j = (S.path (.rim s k)).dropLast.support := by
    exact List.getElem_ofFn j.isLt
  have hn' : n < (S.path (.rim s k)).length := by
    simpa only [hk, prefix_length] using hn
  refine ⟨⟨k, n, hn'⟩, he.symm, ?_⟩
  have hp : n < (S.path (.rim s k)).dropLast.support.length := hk ▸ hn
  have hq' : ((LadderFace.rim s).boundaryList S)[(q.val : ℕ)]? = L.flatten[(q.val : ℕ)]? :=
    congrArg (fun l : List V => l[(q.val : ℕ)]?) (rim_boundaryList_eq S s)
  rw [hk, List.getElem?_eq_getElem hp, Walk.support_getElem_eq_getVert, Walk.getVert_dropLast hn'] at hx
  rw [List.getElem?_eq_getElem q.isLt] at hq'
  apply Option.some.inj
  exact (hq'.trans hx).symm

private theorem exhausted_prefix (p q : RimPosition S s) (h : p.step < q.step) :
    ((rimBlocks S s).take p.step.val).flatten.length + (S.path (.rim s p.step)).length ≤
      ((rimBlocks S s).take q.step.val).flatten.length := by
  let L := rimBlocks S s
  have hp : p.step.val < L.length := by simp [L, rimBlocks]
  have ht : L.take (p.step.val + 1) <+: L.take q.step.val := List.take_prefix_take_left h
  have hlen := ht.flatten.length_le
  have hget : L[p.step.val] = (S.path (.rim s p.step)).dropLast.support := by
    exact List.getElem_ofFn hp
  rw [← List.take_concat_get' L p.step.val hp, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.length_append, hget, prefix_length] at hlen
  exact hlen

theorem order {p q : RimPosition S s} (h : p.index < q.index) :
    p.step < q.step ∨ (p.step = q.step ∧ p.offset < q.offset) := by
  rcases lt_trichotomy p.step q.step with ho | he | ho
  · exact Or.inl ho
  · unfold index at h
    rw [he] at h
    exact Or.inr ⟨he, Nat.lt_of_add_lt_add_left h⟩
  · have hh := exhausted_prefix q p ho
    have hq := q.isLt
    unfold index at h
    omega

theorem on_segment (p : RimPosition S s) (j : Fin 104) :
    p.vertex ∈ (S.path (.rim s j)).support ↔ p.step = j ∨ (p.step = j + 1 ∧ p.offset = 0) := by
  by_cases h : p.offset = 0
  · rw [vertex, h, Walk.getVert_zero, branch_on_edge]
    simp [LadderEdge.start, LadderEdge.finish]
  · let e := LadderEdge.rim s p.step
    have hx : p.vertex ∈ S.interior e :=
      ⟨(S.path e).getVert_mem_support _,
        fun he => h ((S.isPath e).getVert_eq_start_iff p.isLt.le |>.mp he),
        fun he => p.isLt.ne ((S.isPath e).getVert_eq_end_iff p.isLt.le |>.mp he)⟩
    simp only [h, and_false, or_false]
    constructor
    · intro hmem
      by_contra hne
      have notBranch (w : LadderVertex) : p.vertex ≠ S.vertex w :=
        fun he => S.avoidsBranches e _ hx.1 hx.2.1 hx.2.2 ⟨w, he.symm⟩
      exact S.privateInteriors (fun he => hne (LadderEdge.rim.inj he).2) _
        hx.1 hx.2.1 hx.2.2 hmem (notBranch _) (notBranch _)
    · rintro rfl
      exact hx.1

end RimPosition

end Paper2.ExtNT2016
