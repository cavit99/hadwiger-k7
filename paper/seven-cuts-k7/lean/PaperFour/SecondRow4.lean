import PaperFour.FourSubsets

namespace PaperFour.SecondRow4
open C21 C21.Graph Finset
open scoped Classical
theorem second_row_4 : ∀ B : Finset (Fin 4), let A := ({0,1,2,3} : Finset (Fin 4)); A.Nonempty → A.card ≤ B.card → 2 ≤ (A ∪ B).card → (∀ i j : Fin 4, i < j → j ∈ A → i ∈ A) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → j ∈ B → i ∈ B) → B ∈ [({0,1,2,3} : Finset (Fin 4))] := by
  intro B
  dsimp only
  have hB := PaperFour.FourSubsets.four_subsets B
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 |
    h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  all_goals
    subst B
    intro _ hcard _ _ _
    revert hcard
    decide

end PaperFour.SecondRow4

#print axioms PaperFour.SecondRow4.second_row_4
