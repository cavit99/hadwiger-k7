import PaperFour.FourSubsets

namespace PaperFour.ColumnCases9
open C21 C21.Graph Finset
open scoped Classical
theorem column_cases_9 : ∀ C : Finset (Fin 4), let A := ({0,1} : Finset (Fin 4)); let B := ({0,1} : Finset (Fin 4)); B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → C ∈ [({0,2} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro C
  have hC := PaperFour.FourSubsets.four_subsets C
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    intro hcard hunion _ _ hprefix
    first
    | decide +kernel
    | exfalso
      revert hcard
      decide +kernel
    | exfalso
      revert hunion
      decide +kernel
    | exfalso
      have h := hprefix 0 1 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
      revert h
      decide +kernel
    | exfalso
      have h := hprefix 2 3 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
      revert h
      decide +kernel

end PaperFour.ColumnCases9

#print axioms PaperFour.ColumnCases9.column_cases_9
