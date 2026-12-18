import PaperFour.FourSubsets

namespace PaperFour.FirstRow
open C21 C21.Graph Finset
open scoped Classical
theorem first_row : ∀ A : Finset (Fin 4), A.Nonempty → (∀ i j : Fin 4, i < j → j ∈ A → i ∈ A) → A ∈ [({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro A hnon hmono
  have hne : A ≠ ∅ := hnon.ne_empty
  have h01 := hmono 0 1 (by decide)
  have h12 := hmono 1 2 (by decide)
  have h23 := hmono 2 3 (by decide)
  clear hnon hmono
  have hs := PaperFour.FourSubsets.four_subsets A
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    subst A
    revert hne h01 h12 h23
    decide

end PaperFour.FirstRow

#print axioms PaperFour.FirstRow.first_row
