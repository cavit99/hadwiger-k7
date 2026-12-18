import PaperFour.FourSubsets

namespace PaperFour.ColumnCases7
open C21 C21.Graph Finset
open scoped Classical
theorem column_cases_7 : ∀ C : Finset (Fin 4), let A := ({0,1} : Finset (Fin 4)); let B := ({2,3} : Finset (Fin 4)); B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → C ∈ [({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro C
  have h := PaperFour.FourSubsets.four_subsets C
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    intro hcard _ hbalance htwo hprefix
    first
    | decide +kernel
    | exfalso
      revert hcard
      decide +kernel
    | exfalso
      have hh := hbalance (by decide +kernel)
      revert hh
      decide +kernel
    | exfalso
      have hh := htwo (by decide +kernel)
      revert hh
      decide +kernel
    | exfalso
      have hh := hprefix 2 3 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
      revert hh
      decide +kernel

end PaperFour.ColumnCases7

#print axioms PaperFour.ColumnCases7.column_cases_7
