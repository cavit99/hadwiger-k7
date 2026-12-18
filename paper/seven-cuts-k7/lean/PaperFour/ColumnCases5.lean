import PaperFour.FourSubsets

namespace PaperFour.ColumnCases5
open C21 C21.Graph Finset
open scoped Classical
theorem column_cases_5 : ∀ C : Finset (Fin 4), let A := ({0} : Finset (Fin 4)); let B := ({0,1,2} : Finset (Fin 4)); B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → C ∈ [({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro C
  have h := FourSubsets.four_subsets C
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    intro hcard _ _ _ horder
    first
    | simp only [List.mem_cons, List.mem_nil_iff, or_false, eq_self, true_or, or_true]
      done
    | exfalso
      revert hcard
      decide +kernel
    | exfalso
      have hnot : (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) := by
        decide +kernel
      exact hnot (horder 1 2 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))

end PaperFour.ColumnCases5

#print axioms PaperFour.ColumnCases5.column_cases_5
