import PaperFour.FourSubsets

namespace PaperFour.ColumnCases1
open C21 C21.Graph Finset
open scoped Classical
theorem column_cases_1 : ∀ C : Finset (Fin 4), let A := ({0} : Finset (Fin 4)); let B := ({1} : Finset (Fin 4)); B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → C ∈ [({2} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro C
  have h := PaperFour.FourSubsets.four_subsets C
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    intro hcard hunion hinter htie horder
    first
    | decide +kernel
    | exfalso
      revert hunion
      decide +kernel
    | exfalso
      have hle := hinter (by decide +kernel)
      revert hle
      decide +kernel
    | exfalso
      have hmem := horder 2 3 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
      revert hmem
      decide +kernel

end PaperFour.ColumnCases1

#print axioms PaperFour.ColumnCases1.column_cases_1
