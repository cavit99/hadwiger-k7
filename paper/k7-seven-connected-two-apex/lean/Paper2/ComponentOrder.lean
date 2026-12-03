module

public import Paper2.Basic

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- The two neighbours of an interior vertex of a path exhaust its
neighbourhood when the degree bound is two. -/
theorem path_interior_neighbours [Finite V] {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i : ℕ} (hi : 0 < i) (hl : i < p.length)
    (hdeg : (G.neighborSet (p.getVert i)).ncard ≤ 2) :
    G.neighborSet (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)} := by
  have hprev : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
    have e := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
    rwa [show i - 1 + 1 = i by omega] at e
  have hnext := p.adj_getVert_succ hl
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) :=
    fun h => (show i - 1 ≠ i + 1 by omega) (hp.getVert_injOn (show i - 1 ≤ p.length by omega) (show i + 1 ≤ p.length by omega) h)
  symm
  apply Set.eq_of_subset_of_ncard_le _ (Set.ncard_pair hne ▸ hdeg)
  intro x hx
  rcases Set.mem_insert_iff.1 hx with rfl | hx
  · exact hprev
  · exact (Set.mem_singleton_iff.1 hx).symm ▸ hnext

/-- A connected finite graph of maximum degree two has a path order or a
cyclic order. The only allowed nonconsecutive edge is the closing edge
between the two ends, which is recorded precisely. -/
theorem exists_path_or_cycle_order [Finite V] (hG : G.Connected)
    (hdeg : ∀ u, (G.neighborSet u).ncard ≤ 2) :
    ∃ (k : ℕ) (label : Fin (k + 1) ≃ V) (cyclic : Prop), (cyclic → 3 ≤ k + 1) ∧
      ∀ i j, G.Adj (label i) (label j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          cyclic ∧ ((i.val = 0 ∧ j.val = k) ∨ (j.val = 0 ∧ i.val = k)) := by
  classical
  let _ := hG.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have from_end (p : G.Walk u v) (hp : p.IsPath)
      (hmax : ∀ (x y : V) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
      {w : V} (h : G.Adj v w) : w ∈ p.support := by
    by_contra hn
    have he := hmax u w (p.concat h) (hp.concat hn h)
    rw [Walk.length_concat] at he
    omega
  have from_start {w : V} (h : G.Adj u w) : w ∈ p.support := by
    have hmax' (x y : V) (q : G.Walk x y) (hq : q.IsPath) : q.length ≤ p.reverse.length := by
      rw [Walk.length_reverse]
      exact hmax x y q hq
    by_contra hn
    have he : w ∉ p.reverse.support := by simpa only [Walk.support_reverse, List.mem_reverse] using hn
    have hh := hmax' v w (p.reverse.concat h) (hp.reverse.concat he h)
    rw [Walk.length_concat] at hh
    omega
  have closed {x y : V} (hx : x ∈ p.support) (h : G.Adj x y) : y ∈ p.support := by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hx
    by_cases hzero : i = 0
    · subst i
      exact from_start (by simpa only [Walk.getVert_zero] using h)
    by_cases hend : i = p.length
    · subst i
      exact from_end p hp hmax (by simpa only [Walk.getVert_length] using h)
    have he := path_interior_neighbours hp (Nat.pos_of_ne_zero hzero) (lt_of_le_of_ne hi hend)
      (hdeg (p.getVert i))
    have hy : y ∈ G.neighborSet (p.getVert i) := h
    rw [he] at hy
    rcases Set.mem_insert_iff.1 hy with rfl | he
    · exact p.getVert_mem_support _
    · obtain rfl := Set.mem_singleton_iff.1 he
      exact p.getVert_mem_support _
  have spanning (x : V) : x ∈ p.support := by
    obtain ⟨q⟩ := hG.preconnected u x
    have walk_in {x y : V} (P : G.Walk x y) (hx : x ∈ p.support) : y ∈ p.support := by
      induction P with
      | nil => exact hx
      | cons h _ ih => exact ih (closed hx h)
    exact walk_in q p.start_mem_support
  let label : Fin (p.length + 1) ≃ V := Equiv.ofBijective (fun i => p.getVert i.val) ⟨
    fun i j he => Fin.ext (hp.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) he),
    fun x => by
      obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.1 (spanning x)
      exact ⟨⟨i, Nat.lt_succ_of_le hle⟩, hi⟩⟩
  refine ⟨p.length, label, 3 ≤ p.length + 1 ∧ G.Adj u v, And.left, ?_⟩
  intro i j
  change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
  have hi := Nat.le_of_lt_succ i.isLt
  have hj := Nat.le_of_lt_succ j.isLt
  have interior (i j : Fin (p.length + 1)) (hi0 : 0 < i.val) (hi' : i.val < p.length)
      (h : G.Adj (p.getVert i.val) (p.getVert j.val)) :
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    have he := path_interior_neighbours hp hi0 hi' (hdeg _)
    have hj : p.getVert j.val ∈ G.neighborSet (p.getVert i.val) := h
    rw [he] at hj
    rcases Set.mem_insert_iff.1 hj with hm | hm
    · have he := hp.getVert_injOn (Nat.le_of_lt_succ j.isLt) (show i.val - 1 ≤ p.length by omega) hm
      exact Or.inr (by omega)
    · have he := hp.getVert_injOn (Nat.le_of_lt_succ j.isLt) (show i.val + 1 ≤ p.length by omega) (Set.mem_singleton_iff.1 hm)
      exact Or.inl he.symm
  have ends (i : Fin (p.length + 1)) (hn : ¬ (0 < i.val ∧ i.val < p.length)) :
      i.val = 0 ∨ i.val = p.length := by have := i.isLt; omega
  constructor
  · intro e
    by_cases intI : 0 < i.val ∧ i.val < p.length
    · exact (interior i j intI.1 intI.2 e).elim Or.inl (fun h => Or.inr (Or.inl h))
    by_cases intJ : 0 < j.val ∧ j.val < p.length
    · exact (interior j i intJ.1 intJ.2 e.symm).elim (fun h => Or.inr (Or.inl h)) Or.inl
    rcases ends i intI with ei | ei <;> rcases ends j intJ with ej | ej
    · exact (e.ne (congrArg p.getVert (ei.trans ej.symm))).elim
    · by_cases hlen : p.length = 1
      · exact Or.inl (by omega)
      · have hpos : p.length ≠ 0 := fun h => e.ne (congrArg p.getVert (ei.trans (h.symm.trans ej.symm)))
        exact Or.inr (Or.inr ⟨⟨by omega, by simpa only [ei, ej, Walk.getVert_zero, Walk.getVert_length] using e⟩,
          Or.inl ⟨ei, ej⟩⟩)
    · by_cases hlen : p.length = 1
      · exact Or.inr (Or.inl (by omega))
      · have hpos : p.length ≠ 0 := fun h => e.ne (congrArg p.getVert (ei.trans (h.trans ej.symm)))
        exact Or.inr (Or.inr ⟨⟨by omega, by simpa only [ei, ej, Walk.getVert_zero, Walk.getVert_length] using e.symm⟩,
          Or.inr ⟨ej, ei⟩⟩)
    · exact (e.ne (congrArg p.getVert (ei.trans ej.symm))).elim
  · rintro (he | he | ⟨⟨_, e⟩, h | h⟩)
    · exact he ▸ p.adj_getVert_succ (i := i.val) (by omega)
    · exact he ▸ (p.adj_getVert_succ (i := j.val) (by omega)).symm
    · simpa only [h.1, h.2, Walk.getVert_zero, Walk.getVert_length] using e
    · simpa only [h.1, h.2, Walk.getVert_zero, Walk.getVert_length] using e.symm

end Paper2
