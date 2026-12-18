import PaperFour

namespace PaperFour.ClassBoth1
open C21 C21.Graph Finset
open scoped Classical
theorem class_both_1 : (let E := ([(0,4),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 2 = false ∧ f 4 6 = false ∧ (f 0 2 = true → f 4 6 = true → (f 1 3 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 5 = true ∨ f 3 5 = true) ∧ (f 0 4 = true ∨ f 0 6 = true ∨ f 2 4 = true ∨ f 2 6 = true))) ∧ (f 0 4 = true → f 2 6 = true → (f 1 3 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 5 = true ∨ f 3 5 = true) ∧ (f 0 2 = true ∨ f 0 6 = true ∨ f 4 2 = true ∨ f 4 6 = true))) ∧ (f 0 6 = true → f 2 4 = true → (f 1 3 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 5 = true ∨ f 3 5 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 6 2 = true ∨ f 6 4 = true)))) ∧ (f 1 3 = false ∧ f 5 6 = false ∧ (f 1 3 = true → f 5 6 = true → (f 0 2 = true ∧ ([1,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,3,5,6] : List (Fin 7)).any (f 2) = true) ∨ (f 2 4 = true ∧ ([1,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 2 = true ∨ f 0 4 = true ∨ f 2 4 = true) ∧ (f 1 5 = true ∨ f 1 6 = true ∨ f 3 5 = true ∨ f 3 6 = true))) ∧ (f 1 5 = true → f 3 6 = true → (f 0 2 = true ∧ ([1,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,3,5,6] : List (Fin 7)).any (f 2) = true) ∨ (f 2 4 = true ∧ ([1,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 2 = true ∨ f 0 4 = true ∨ f 2 4 = true) ∧ (f 1 3 = true ∨ f 1 6 = true ∨ f 5 3 = true ∨ f 5 6 = true))) ∧ (f 1 6 = true → f 3 5 = true → (f 0 2 = true ∧ ([1,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,3,5,6] : List (Fin 7)).any (f 2) = true) ∨ (f 2 4 = true ∧ ([1,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 2 = true ∨ f 0 4 = true ∨ f 2 4 = true) ∧ (f 1 3 = true ∨ f 1 5 = true ∨ f 6 3 = true ∨ f 6 5 = true)))) ∧ (∀ e ∈ E, (e.1 ∈ ([0,2,4,6] : List (Fin 7)) ∧ e.2 ∈ ([0,2,4,6] : List (Fin 7))) ∨ (e.1 ∈ ([1,3,5,6] : List (Fin 7)) ∧ e.2 ∈ ([1,3,5,6] : List (Fin 7))))) ∧
    (let E := ([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 3 = false ∧ f 4 6 = false ∧ (f 0 3 = true → f 4 6 = true → (f 1 2 = true ∧ ([0,3,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,3,4,6] : List (Fin 7)).any (f 2) = true) ∨ (f 2 5 = true ∧ ([0,3,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 2 = true ∨ f 1 5 = true ∨ f 2 5 = true) ∧ (f 0 4 = true ∨ f 0 6 = true ∨ f 3 4 = true ∨ f 3 6 = true))) ∧ (f 0 4 = true → f 3 6 = true → (f 1 2 = true ∧ ([0,3,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,3,4,6] : List (Fin 7)).any (f 2) = true) ∨ (f 2 5 = true ∧ ([0,3,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 2 = true ∨ f 1 5 = true ∨ f 2 5 = true) ∧ (f 0 3 = true ∨ f 0 6 = true ∨ f 4 3 = true ∨ f 4 6 = true))) ∧ (f 0 6 = true → f 3 4 = true → (f 1 2 = true ∧ ([0,3,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,3,4,6] : List (Fin 7)).any (f 2) = true) ∨ (f 2 5 = true ∧ ([0,3,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 2 = true ∨ f 1 5 = true ∨ f 2 5 = true) ∧ (f 0 3 = true ∨ f 0 4 = true ∨ f 6 3 = true ∨ f 6 4 = true)))) ∧ (f 1 2 = false ∧ f 5 6 = false ∧ (f 1 2 = true → f 5 6 = true → (f 0 3 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 4 = true ∨ f 3 4 = true) ∧ (f 1 5 = true ∨ f 1 6 = true ∨ f 2 5 = true ∨ f 2 6 = true))) ∧ (f 1 5 = true → f 2 6 = true → (f 0 3 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 4 = true ∨ f 3 4 = true) ∧ (f 1 2 = true ∨ f 1 6 = true ∨ f 5 2 = true ∨ f 5 6 = true))) ∧ (f 1 6 = true → f 2 5 = true → (f 0 3 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 4 = true ∨ f 3 4 = true) ∧ (f 1 2 = true ∨ f 1 5 = true ∨ f 6 2 = true ∨ f 6 5 = true)))) ∧ (∀ e ∈ E, (e.1 ∈ ([0,3,4,6] : List (Fin 7)) ∧ e.2 ∈ ([0,3,4,6] : List (Fin 7))) ∨ (e.1 ∈ ([1,2,5,6] : List (Fin 7)) ∧ e.2 ∈ ([1,2,5,6] : List (Fin 7))))) := by
  dsimp
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · decide
      · decide
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · decide
      · decide
    · decide
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · decide
      · decide
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · decide
      · decide
    · decide

end PaperFour.ClassBoth1

#print axioms PaperFour.ClassBoth1.class_both_1
