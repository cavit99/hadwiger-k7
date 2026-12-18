import PaperFour.FourSubsets

namespace PaperFour.SecondRow3
open C21 C21.Graph Finset
open scoped Classical
theorem second_row_3 : ∀ B : Finset (Fin 4), let A := ({0,1,2} : Finset (Fin 4)); A.Nonempty → A.card ≤ B.card → 2 ≤ (A ∪ B).card → (∀ i j : Fin 4, i < j → j ∈ A → i ∈ A) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → j ∈ B → i ∈ B) → B ∈ [({0,1,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro B
  dsimp only
  intro hne hcard hunion hA hinit
  have hcases := PaperFour.FourSubsets.four_subsets B
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  rcases hcases with h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h
  all_goals subst B
  all_goals
    first
    | decide +kernel
    | exfalso
      revert hcard
      decide +kernel
    | exfalso
      have hm := hinit 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      revert hm
      decide +kernel
    | exfalso
      have hm := hinit 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      revert hm
      decide +kernel

end PaperFour.SecondRow3

#print axioms PaperFour.SecondRow3.second_row_3
