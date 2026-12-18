import PaperFour

namespace PaperFour.ClassBoth3
open C21 C21.Graph Finset
open scoped Classical
theorem class_both_3 : (let E := ([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 6 = false ∧ (f 0 1 = true → f 4 6 = true → (f 2 3 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 2 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 5 = true ∨ f 3 5 = true) ∧ (f 0 4 = true ∨ f 0 6 = true ∨ f 1 4 = true ∨ f 1 6 = true))) ∧ (f 0 4 = true → f 1 6 = true → (f 2 3 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 2 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 5 = true ∨ f 3 5 = true) ∧ (f 0 1 = true ∨ f 0 6 = true ∨ f 4 1 = true ∨ f 4 6 = true))) ∧ (f 0 6 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 2 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 5 = true ∨ f 3 5 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 6 1 = true ∨ f 6 4 = true)))) ∧ (f 0 2 = false ∧ f 5 6 = false ∧ (f 0 2 = true → f 5 6 = true → (f 1 3 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 1 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 4 = true ∨ f 3 4 = true) ∧ (f 0 5 = true ∨ f 0 6 = true ∨ f 2 5 = true ∨ f 2 6 = true))) ∧ (f 0 5 = true → f 2 6 = true → (f 1 3 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 1 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 4 = true ∨ f 3 4 = true) ∧ (f 0 2 = true ∨ f 0 6 = true ∨ f 5 2 = true ∨ f 5 6 = true))) ∧ (f 0 6 = true → f 2 5 = true → (f 1 3 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 1 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([0,2,5,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 4 = true ∨ f 3 4 = true) ∧ (f 0 2 = true ∨ f 0 5 = true ∨ f 6 2 = true ∨ f 6 5 = true)))) ∧ (∀ e ∈ E, (e.1 ∈ ([0,1,4,6] : List (Fin 7)) ∧ e.2 ∈ ([0,1,4,6] : List (Fin 7))) ∨ (e.1 ∈ ([0,2,5,6] : List (Fin 7)) ∧ e.2 ∈ ([0,2,5,6] : List (Fin 7))))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro h _; cases h
    · intro _ _
      exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
    · intro _ _
      exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro h _; cases h
    · intro _ _
      exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
    · intro _ _
      exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
  · intro e he
    cases he with
    | head _ =>
      exact Or.inl ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
    | tail _ he =>
      cases he with
      | head _ =>
        exact Or.inl ⟨List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
      | tail _ he =>
        cases he with
        | head _ =>
          exact Or.inr ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
        | tail _ he =>
          cases he with
          | head _ =>
            exact Or.inr ⟨List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
          | tail _ he =>
            cases he with
            | head _ =>
              exact Or.inl ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
            | tail _ he =>
              cases he with
              | head _ =>
                exact Or.inl ⟨List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
              | tail _ he =>
                cases he with
                | head _ =>
                  exact Or.inr ⟨List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
                | tail _ he =>
                  cases he

end PaperFour.ClassBoth3

#print axioms PaperFour.ClassBoth3.class_both_3
