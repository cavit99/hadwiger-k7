import PaperFour.FourSubsets

namespace PaperFour.ColumnCases13
open C21 C21.Graph Finset
open scoped Classical
theorem column_cases_13 : ∀ C : Finset (Fin 4), let A := ({0,1,2} : Finset (Fin 4)); let B := ({0,1,3} : Finset (Fin 4)); B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → C ∈ [({0,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro C
  have h := FourSubsets.four_subsets C
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    intro hcard _ hinter hcap horder
    first
    | decide +kernel
    | exfalso
      revert hcard
      decide +kernel
    | have hbad := hcap (by decide +kernel)
      exfalso
      revert hbad
      decide +kernel
    | have hbad := hinter (by decide +kernel)
      exfalso
      revert hbad
      decide +kernel
    | have hbad := horder 0 1 (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)
      exfalso
      revert hbad
      decide +kernel

end PaperFour.ColumnCases13

#print axioms PaperFour.ColumnCases13.column_cases_13
