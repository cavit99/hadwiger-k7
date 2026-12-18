import PaperFour

namespace PaperFour.ClassPair11
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_11 : (let E := ([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 4 6 = false ∧ (∀ x y : Fin 7, x ≠ 4 → x ≠ 6 → y ≠ 4 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 4 → x ≠ 6 → missing x 4 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 2 = false ∧ f 5 6 = false ∧ (f 0 2 = true → f 5 6 = true → (f 1 3 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 1 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 4 = true ∨ f 3 4 = true) ∧ (f 0 5 = true ∨ f 0 6 = true ∨ f 2 5 = true ∨ f 2 6 = true))) ∧ (f 0 5 = true → f 2 6 = true → (f 1 3 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 1 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 4 = true ∨ f 3 4 = true) ∧ (f 0 2 = true ∨ f 0 6 = true ∨ f 5 2 = true ∨ f 5 6 = true))) ∧ (f 0 6 = true → f 2 5 = true → (f 1 3 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 1 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 4 = true ∨ f 3 4 = true) ∧ (f 0 2 = true ∨ f 0 5 = true ∨ f 6 2 = true ∨ f 6 5 = true)))) ∧ (let missing := fun x y => f x y && !(([0,2,5,6] : List (Fin 7)).contains x && ([0,2,5,6] : List (Fin 7)).contains y); f 3 4 = false ∧ (∀ x y : Fin 7, x ≠ 3 → x ≠ 4 → y ≠ 3 → y ≠ 4 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 3 → x ≠ 4 → missing x 3 = false ∨ missing x 4 = false))) ∧
    (let E := ([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 2 6 = false ∧ (∀ x y : Fin 7, x ≠ 2 → x ≠ 6 → y ≠ 2 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 2 → x ≠ 6 → missing x 2 = false ∨ missing x 6 = false))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro x y
        fin_cases x <;> fin_cases y <;> decide +kernel
      · intro x
        fin_cases x <;> decide +kernel
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro x y
        fin_cases x <;> fin_cases y <;> decide +kernel
      · intro x
        fin_cases x <;> decide +kernel
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro x y
        fin_cases x <;> fin_cases y <;> decide +kernel
      · intro x
        fin_cases x <;> decide +kernel

end PaperFour.ClassPair11

#print axioms PaperFour.ClassPair11.class_pair_11
