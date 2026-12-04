module

public import Paper2.HighTangle.TorsoExistence

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {W : Type} {B : SimpleGraph W}

/-- The neighbours of degree-three exceptional vertices multiply the
size of the exceptional set by at most four. -/
theorem exists_marks_avoiding_degree_three_neighbours [Finite W] (E₀ : Finset W)
    (hdeg : ∀ v ∉ E₀, 4 ≤ degree B v) :
    ∃ E : Finset W, E₀ ⊆ E ∧ E.card ≤ 4 * E₀.card ∧
      ∀ v ∉ E, ∀ w, B.Adj v w → degree B w ≠ 3 := by
  classical
  let S := E₀.filter (fun v => degree B v = 3)
  let nbr (v : W) := (Set.toFinite (B.neighborSet v)).toFinset
  let E := E₀ ∪ S.biUnion nbr
  have hS : S.card ≤ E₀.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hcard (v : W) : (nbr v).card = degree B v :=
    (ncard_eq_toFinset_card _ (Set.toFinite (B.neighborSet v))).symm
  have hbound : (S.biUnion nbr).card ≤ 3 * E₀.card := calc
    _ ≤ ∑ v ∈ S, (nbr v).card := Finset.card_biUnion_le
    _ = ∑ _v ∈ S, 3 := Finset.sum_congr rfl (fun v hv => (hcard v).trans (Finset.mem_filter.1 hv).2)
    _ = 3 * S.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hS
  refine ⟨E, Finset.subset_union_left, ?_, ?_⟩
  · have he := Finset.card_union_le E₀ (S.biUnion nbr)
    change E.card ≤ _ at he
    omega
  · intro v hv w hvw hw
    have hw' : w ∈ E₀ := by
      by_contra h
      have := hdeg w h
      omega
    exact hv (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, Finset.mem_filter.2 ⟨hw', hw⟩,
      (Set.toFinite (B.neighborSet w)).mem_toFinset.2 hvw.symm⟩))

end Paper2.HighTangle
