import PaperFour.FourSubsets

namespace PaperFour.SecondRow2
open C21 C21.Graph Finset
open scoped Classical
theorem second_row_2 : ∀ B : Finset (Fin 4), let A := ({0,1} : Finset (Fin 4)); A.Nonempty → A.card ≤ B.card → 2 ≤ (A ∪ B).card → (∀ i j : Fin 4, i < j → j ∈ A → i ∈ A) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → j ∈ B → i ∈ B) → B ∈ [({2,3} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro B
  dsimp only
  intro _ hcard _ _ hprefix
  have h01 : (1 : Fin 4) ∈ B → (0 : Fin 4) ∈ B :=
    hprefix 0 1 (by decide) (by decide)
  have h23 : (3 : Fin 4) ∈ B → (2 : Fin 4) ∈ B :=
    hprefix 2 3 (by decide) (by decide)
  have h := PaperFour.FourSubsets.four_subsets B
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    subst B
    first
    | decide
    | exfalso
      revert hcard
      decide
    | exfalso
      revert h01
      decide
    | exfalso
      revert h23
      decide

end PaperFour.SecondRow2

#print axioms PaperFour.SecondRow2.second_row_2
