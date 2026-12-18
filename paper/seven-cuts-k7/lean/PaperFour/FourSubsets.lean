import PaperFour

namespace PaperFour.FourSubsets
open C21 C21.Graph Finset
open scoped Classical
theorem four_subsets : ∀ C : Finset (Fin 4), C ∈ [(∅ : Finset (Fin 4)),({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({3} : Finset (Fin 4)),({0,3} : Finset (Fin 4)),({1,3} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro C
  let pick (j : Fin 4) : Finset (Fin 4) := if j ∈ C then {j} else ∅
  let D := ((pick 0 ∪ pick 1) ∪ pick 2) ∪ pick 3
  have mem_pick (i j : Fin 4) : i ∈ pick j ↔ i = j ∧ j ∈ C := by
    by_cases hj : j ∈ C <;> simp [pick, hj]
  have hD : C = D := by
    ext i
    simp only [D, Finset.mem_union, mem_pick]
    constructor
    · intro hi
      fin_cases i <;> first
        | exact Or.inl (Or.inl (Or.inl ⟨rfl, hi⟩))
        | exact Or.inl (Or.inl (Or.inr ⟨rfl, hi⟩))
        | exact Or.inl (Or.inr ⟨rfl, hi⟩)
        | exact Or.inr ⟨rfl, hi⟩
    · intro hi
      rcases hi with ((h | h) | h) | h <;> simpa only [h.1] using h.2
  rw [hD]
  by_cases h0 : (0 : Fin 4) ∈ C <;>
    by_cases h1 : (1 : Fin 4) ∈ C <;>
    by_cases h2 : (2 : Fin 4) ∈ C <;>
    by_cases h3 : (3 : Fin 4) ∈ C <;>
    simp only [D, pick, h0, h1, h2, h3, if_true, if_false] <;> decide

end PaperFour.FourSubsets

#print axioms PaperFour.FourSubsets.four_subsets
