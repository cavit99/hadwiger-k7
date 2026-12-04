module

public import Paper2.ExtKNTW18Leaps
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph Paper2.ExtKNTW18Leaps

variable {V E : Type} {n : ℕ}

private theorem sub_val {a i : Fin (n + 1)} :
    (i - a).val = if a ≤ i then i.val - a.val else n + 1 - a.val + i.val := by
  split
  · exact Fin.sub_val_of_le ‹a ≤ i›
  · rw [Fin.val_sub, Nat.mod_eq_of_lt]
    have h : i.val < a.val := lt_of_not_ge ‹¬a ≤ i›
    have := a.isLt
    omega

private theorem mem_slots_iff {a b i : Fin (n + 1)} : i ∈ arcSlots a b ↔ i - a ≤ b - a := by
  change i ∈ arcSlots a b ↔ (i - a).val ≤ (b - a).val
  rw [arcSlots, sub_val, sub_val]
  split_ifs with hab hai
  all_goals simp only [mem_Icc, mem_Ici, mem_Iic, mem_union, Fin.le_def] at *
  all_goals have := a.isLt; have := b.isLt; have := i.isLt; omega

private theorem mem_gaps_iff {a b i : Fin (n + 1)} : i ∈ arcGaps a b ↔ i - a < b - a := by
  change i ∈ arcGaps a b ↔ (i - a).val < (b - a).val
  rw [arcGaps, sub_val, sub_val]
  split_ifs with hab hai
  all_goals simp only [mem_Ico, mem_Ici, mem_Iio, mem_union, Fin.le_def, Fin.lt_def] at *
  all_goals have := a.isLt; have := b.isLt; have := i.isLt; omega

/-- An occurrence arc meets both bags at a cyclic gap if it traverses
the gap or traverses every other gap. -/
theorem adjacent_slots_iff {a b j : Fin (n + 1)} :
    j ∈ arcSlots a b ∧ j + 1 ∈ arcSlots a b ↔
      j ∈ arcGaps a b ∨ ∀ k ≠ j, k ∈ arcGaps a b := by
  have hadd : j + 1 - a = j - a + 1 := by abel
  rw [mem_slots_iff, mem_slots_iff, hadd, mem_gaps_iff]
  constructor
  · rintro ⟨hle, hnext⟩
    rcases hle.lt_or_eq with hlt | he
    · exact Or.inl hlt
    · right
      have hlast : j - a = Fin.last n := by
        by_contra h
        have hval : (j - a).val + 1 < n + 1 := by
          have hle := Fin.le_last (j - a)
          have hne := Fin.val_ne_of_ne h
          simp only [Fin.le_def, Fin.val_last] at hle hne
          omega
        rw [← he, Fin.le_def, Fin.val_add_one_of_lt' hval] at hnext
        omega
      intro k hk
      rw [mem_gaps_iff, ← he, hlast]
      exact lt_of_le_of_ne (Fin.le_last _) fun hk' => hk
        (by simpa only [sub_add_cancel] using congrArg (· + a) (hk'.trans hlast.symm))
  · rintro (h | h)
    · exact ⟨h.le, Fin.add_one_le_of_lt h⟩
    · have hlast : Fin.last n = j - a := by
        by_contra hn
        have hbad := mem_gaps_iff.mp (h (Fin.last n + a) (by
          intro he
          exact hn (by rw [← he, add_sub_cancel_right])))
        rw [add_sub_cancel_right] at hbad
        exact hbad.not_ge (Fin.le_last _)
      have hb : b - a = Fin.last n := by
        by_contra hn
        exact (lt_irrefl (b - a)) (mem_gaps_iff.mp (h b (fun he => hn (he ▸ hlast.symm))))
      rw [← hlast, hb, Fin.last_add_one]
      exact ⟨le_rfl, Fin.zero_le _⟩

/-- An empty gap removes the second possibility at every other gap.
Here the bag intersection is exactly the set charged by the arc budget. -/
theorem adjacent_slots_eq_traversers_of_empty_gap (a : BoundaryArcs V n)
    {X : Set V} {j k : Fin (n + 1)} (hk : k ≠ j)
    (hempty : a.traversers X k = ∅) :
    {v ∈ X | j ∈ a.slots v ∧ j + 1 ∈ a.slots v} = a.traversers X j := by
  ext v
  simp only [mem_ofPred_eq, BoundaryArcs.slots, BoundaryArcs.traversers, BoundaryArcs.gaps,
    adjacent_slots_iff]
  exact ⟨fun ⟨hv, h⟩ => ⟨hv, h.resolve_right fun hb =>
    (hempty ▸ (show v ∈ a.traversers X k from ⟨hv, hb k hk⟩) : v ∈ (∅ : Set V)).elim⟩,
    fun ⟨hv, h⟩ => ⟨hv, Or.inl h⟩⟩

/-- With an empty gap, a uniform bound on the traversers is also a
uniform bound on literal intersections of distinct adjacent bags. -/
theorem adjacent_bag_intersections_le (a : BoundaryArcs V n) {X : Set V} (hX : X.Finite)
    {d : ℕ} {k : Fin (n + 1)} (hempty : a.traversers X k = ∅)
    (hbound : ∀ j, (a.traversers X j).ncard ≤ d)
    (j : Fin (n + 1)) (hj : j ≠ j + 1) :
    {v ∈ X | j ∈ a.slots v ∧ j + 1 ∈ a.slots v}.ncard ≤ d := by
  by_cases h : k = j
  · subst k
    refine (ncard_le_ncard ?_ (hX.subset (fun _ hv => hv.1))).trans (hbound (j + 1))
    rintro v ⟨hv, hslots⟩
    have hgap : j ∉ a.gaps v := fun hg =>
      (hempty ▸ (show v ∈ a.traversers X j from ⟨hv, hg⟩) : v ∈ (∅ : Set V)).elim
    exact ⟨hv, ((adjacent_slots_iff.mp hslots).resolve_left hgap) (j + 1) hj.symm⟩
  · rw [adjacent_slots_eq_traversers_of_empty_gap a h hempty]
    exact hbound j

/-- Change which slot is first, to place the old bank of a band at the
start of the enumeration. Every gap retains exactly its old traversers. -/
theorem rotate_arc_assignment (a : BoundaryArcs V n) (k : Fin (n + 1)) :
    ∃ b : BoundaryArcs V n,
      (∀ v i, i ∈ b.slots v ↔ i + k ∈ a.slots v) ∧
      ∀ X i, b.traversers X i = a.traversers X (i + k) := by
  let b : BoundaryArcs V n := ⟨fun v => a.first v - k, fun v => a.last v - k⟩
  have hshift (i j : Fin (n + 1)) : i - (j - k) = i + k - j := by abel
  refine ⟨b, fun v i => ?_, fun X i => ?_⟩
  · simp only [BoundaryArcs.slots, mem_slots_iff, b, hshift, sub_add_cancel]
  · ext v
    simp only [BoundaryArcs.traversers, BoundaryArcs.gaps, mem_ofPred_eq, mem_gaps_iff, b, hshift,
      sub_add_cancel]

private theorem sub_le_self_iff {x y : Fin (n + 1)} : y - x ≤ y ↔ x ≤ y := by
  rw [Fin.le_def, sub_val]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => Nat.sub_le _ _⟩
  · have := x.isLt
    exact ⟨fun h' => False.elim (by omega), fun h' => (h h').elim⟩

private theorem sub_sub_one_lt_iff {x y : Fin (n + 1)} : y - x - 1 < y ↔ x < y := by
  rw [sub_sub]
  by_cases hx : x = Fin.last n
  · subst x
    rw [Fin.last_add_one, sub_zero]
    exact ⟨fun h => (lt_irrefl _ h).elim, fun h => ((Fin.le_last y).not_gt h).elim⟩
  · have hx' : x.val + 1 < n + 1 := by
      have hne := Fin.val_ne_of_ne hx
      rw [Fin.val_last] at hne
      have := x.isLt
      omega
    rw [Fin.lt_def, sub_val]
    split_ifs with h
    · rw [Fin.le_def, Fin.val_add_one_of_lt' hx'] at h
      rw [Fin.val_add_one_of_lt' hx', Fin.lt_def]
      omega
    · rw [Fin.le_def, Fin.val_add_one_of_lt' hx'] at h
      rw [Fin.val_add_one_of_lt' hx', Fin.lt_def]
      omega

/-- Reversing both the order of the feet and the direction of each
occurrence arc preserves its slots, with each gap charged in reverse. -/
theorem reverse_arc_assignment (a : BoundaryArcs V n) :
    ∃ b : BoundaryArcs V n,
      (∀ v i, i ∈ b.slots v ↔ -i ∈ a.slots v) ∧
      ∀ X i, b.traversers X i = a.traversers X (-i - 1) := by
  let b : BoundaryArcs V n := ⟨fun v => -a.last v, fun v => -a.first v⟩
  refine ⟨b, ?_, ?_⟩
  · intro v i
    simp only [BoundaryArcs.slots, mem_slots_iff, b]
    rw [show -a.first v - -a.last v = a.last v - a.first v by abel,
      show -i - a.first v = (a.last v - a.first v) - (i - -a.last v) by abel]
    exact sub_le_self_iff.symm
  · intro X i
    ext v
    simp only [BoundaryArcs.traversers, BoundaryArcs.gaps, mem_ofPred_eq, mem_gaps_iff, b]
    rw [show -a.first v - -a.last v = a.last v - a.first v by abel,
      show -i - 1 - a.first v = (a.last v - a.first v) - (i - -a.last v) - 1 by abel]
    exact and_congr_right fun _ => sub_sub_one_lt_iff.symm

end Paper2.ExtKNTW18Nest
