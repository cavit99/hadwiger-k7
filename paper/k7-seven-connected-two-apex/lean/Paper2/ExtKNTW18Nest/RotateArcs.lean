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

end Paper2.ExtKNTW18Nest
