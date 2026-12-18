import PaperFour.FourSubsets

namespace PaperFour.SecondRow1
open C21 C21.Graph Finset
open scoped Classical
theorem second_row_1 : ∀ B : Finset (Fin 4), let A := ({0} : Finset (Fin 4)); A.Nonempty → A.card ≤ B.card → 2 ≤ (A ∪ B).card → (∀ i j : Fin 4, i < j → j ∈ A → i ∈ A) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → j ∈ B → i ∈ B) → B ∈ [({1} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro B
  dsimp only
  intro _ _ hUnion _ hOrder
  have hB := PaperFour.FourSubsets.four_subsets B
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> subst B <;>
    first
    | decide +kernel
    | exfalso
      revert hUnion
      decide +kernel
    | exfalso
      have h12 := hOrder 1 2 (by decide +kernel) (by decide +kernel)
      revert h12
      decide +kernel
    | exfalso
      have h23 := hOrder 2 3 (by decide +kernel) (by decide +kernel)
      revert h23
      decide +kernel

end PaperFour.SecondRow1

#print axioms PaperFour.SecondRow1.second_row_1
