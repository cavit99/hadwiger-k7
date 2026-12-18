import PaperFour

namespace PaperFour.CriterionTB
open C21 C21.Graph Finset
open scoped Classical
theorem criterion_tb : (let E := ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 4 = false ∧ f 2 6 = false ∧ (f 0 2 = true → f 4 6 = true → (f 1 3 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 5 = true ∨ f 3 5 = true) ∧ (f 0 4 = true ∨ f 0 6 = true ∨ f 2 4 = true ∨ f 2 6 = true))) ∧ (f 0 4 = true → f 2 6 = true → (f 1 3 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 5 = true ∨ f 3 5 = true) ∧ (f 0 2 = true ∨ f 0 6 = true ∨ f 4 2 = true ∨ f 4 6 = true))) ∧ (f 0 6 = true → f 2 4 = true → (f 1 3 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 5 = true ∨ f 3 5 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 6 2 = true ∨ f 6 4 = true))))) ∧
    (let E := ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 2 6 = false ∧ f 3 5 = false ∧ (f 2 3 = true → f 5 6 = true → (f 0 1 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 4 = true ∨ f 1 4 = true) ∧ (f 2 5 = true ∨ f 2 6 = true ∨ f 3 5 = true ∨ f 3 6 = true))) ∧ (f 2 5 = true → f 3 6 = true → (f 0 1 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 4 = true ∨ f 1 4 = true) ∧ (f 2 3 = true ∨ f 2 6 = true ∨ f 5 3 = true ∨ f 5 6 = true))) ∧ (f 2 6 = true → f 3 5 = true → (f 0 1 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 4 = true ∨ f 1 4 = true) ∧ (f 2 3 = true ∨ f 2 5 = true ∨ f 6 3 = true ∨ f 6 5 = true))))) ∧
    (let E := ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 2 6 = false ∧ f 4 5 = false ∧ (f 2 4 = true → f 5 6 = true → (f 0 1 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 0 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 3 = true ∨ f 1 3 = true) ∧ (f 2 5 = true ∨ f 2 6 = true ∨ f 4 5 = true ∨ f 4 6 = true))) ∧ (f 2 5 = true → f 4 6 = true → (f 0 1 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 0 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 3 = true ∨ f 1 3 = true) ∧ (f 2 4 = true ∨ f 2 6 = true ∨ f 5 4 = true ∨ f 5 6 = true))) ∧ (f 2 6 = true → f 4 5 = true → (f 0 1 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 0 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 3 = true ∧ ([2,4,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 3 = true ∨ f 1 3 = true) ∧ (f 2 4 = true ∨ f 2 5 = true ∨ f 6 4 = true ∨ f 6 5 = true))))) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro _ _
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro h _
      exact (Bool.false_ne_true h).elim
    · intro h _
      exact (Bool.false_ne_true h).elim
  · dsimp only
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro h _
      exact (Bool.false_ne_true h).elim
    · intro _ _
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · intro h _
      exact (Bool.false_ne_true h).elim
  · dsimp only
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro _ _
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro _ _
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro h _
      exact (Bool.false_ne_true h).elim

end PaperFour.CriterionTB

#print axioms PaperFour.CriterionTB.criterion_tb
