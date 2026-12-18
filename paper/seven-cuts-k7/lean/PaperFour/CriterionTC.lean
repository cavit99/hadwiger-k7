import PaperFour

namespace PaperFour.CriterionTC
open C21 C21.Graph Finset
open scoped Classical
theorem criterion_tc : (let E := ([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 6 = false ∧ f 2 3 = false ∧ (f 0 2 = true → f 3 6 = true → (f 1 4 = true ∧ ([0,2,3,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,3,6] : List (Fin 7)).any (f 4) = true) ∨ (f 4 5 = true ∧ ([0,2,3,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 4 = true ∨ f 1 5 = true ∨ f 4 5 = true) ∧ (f 0 3 = true ∨ f 0 6 = true ∨ f 2 3 = true ∨ f 2 6 = true))) ∧ (f 0 3 = true → f 2 6 = true → (f 1 4 = true ∧ ([0,2,3,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,3,6] : List (Fin 7)).any (f 4) = true) ∨ (f 4 5 = true ∧ ([0,2,3,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 4 = true ∨ f 1 5 = true ∨ f 4 5 = true) ∧ (f 0 2 = true ∨ f 0 6 = true ∨ f 3 2 = true ∨ f 3 6 = true))) ∧ (f 0 6 = true → f 2 3 = true → (f 1 4 = true ∧ ([0,2,3,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,3,6] : List (Fin 7)).any (f 4) = true) ∨ (f 4 5 = true ∧ ([0,2,3,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 4 = true ∨ f 1 5 = true ∨ f 4 5 = true) ∧ (f 0 2 = true ∨ f 0 3 = true ∨ f 6 2 = true ∨ f 6 3 = true))))) ∧
    (let E := ([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 2 6 = false ∧ f 3 5 = false ∧ (f 2 3 = true → f 5 6 = true → (f 0 1 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 4 = true ∨ f 1 4 = true) ∧ (f 2 5 = true ∨ f 2 6 = true ∨ f 3 5 = true ∨ f 3 6 = true))) ∧ (f 2 5 = true → f 3 6 = true → (f 0 1 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 4 = true ∨ f 1 4 = true) ∧ (f 2 3 = true ∨ f 2 6 = true ∨ f 5 3 = true ∨ f 5 6 = true))) ∧ (f 2 6 = true → f 3 5 = true → (f 0 1 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 4 = true ∨ f 1 4 = true) ∧ (f 2 3 = true ∨ f 2 5 = true ∨ f 6 3 = true ∨ f 6 5 = true))))) ∧
    (let E := ([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 2 6 = false ∧ f 4 5 = false ∧ (f 2 4 = true → f 5 6 = true → (f 0 1 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 0 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 3 = true ∨ f 1 3 = true) ∧ (f 2 5 = true ∨ f 2 6 = true ∨ f 4 5 = true ∨ f 4 6 = true))) ∧ (f 2 5 = true → f 4 6 = true → (f 0 1 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 0 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 3 = true ∨ f 1 3 = true) ∧ (f 2 4 = true ∨ f 2 6 = true ∨ f 5 4 = true ∨ f 5 6 = true))) ∧ (f 2 6 = true → f 4 5 = true → (f 0 1 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 0 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 3 = true ∨ f 1 3 = true) ∧ (f 2 4 = true ∨ f 2 5 = true ∨ f 6 4 = true ∨ f 6 5 = true))))) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    intro h k
    first
    | exact (Bool.false_ne_true h).elim
    | exact (Bool.false_ne_true k).elim
    | decide +kernel

end PaperFour.CriterionTC

#print axioms PaperFour.CriterionTC.criterion_tc
