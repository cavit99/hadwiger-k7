import PaperFour

namespace PaperFour.ClassPair13
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_13 : (let E := ([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 2 = false ∧ f 1 3 = false ∧ (f 0 1 = true → f 2 3 = true → (f 4 5 = true ∧ ([0,1,2,3] : List (Fin 7)).any (f 6) = true) ∨ (f 4 6 = true ∧ ([0,1,2,3] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,3] : List (Fin 7)).any (f 4) = true) ∨ ((f 4 5 = true ∨ f 4 6 = true ∨ f 5 6 = true) ∧ (f 0 2 = true ∨ f 0 3 = true ∨ f 1 2 = true ∨ f 1 3 = true))) ∧ (f 0 2 = true → f 1 3 = true → (f 4 5 = true ∧ ([0,1,2,3] : List (Fin 7)).any (f 6) = true) ∨ (f 4 6 = true ∧ ([0,1,2,3] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,3] : List (Fin 7)).any (f 4) = true) ∨ ((f 4 5 = true ∨ f 4 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 3 = true ∨ f 2 1 = true ∨ f 2 3 = true))) ∧ (f 0 3 = true → f 1 2 = true → (f 4 5 = true ∧ ([0,1,2,3] : List (Fin 7)).any (f 6) = true) ∨ (f 4 6 = true ∧ ([0,1,2,3] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,3] : List (Fin 7)).any (f 4) = true) ∨ ((f 4 5 = true ∨ f 4 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 3 1 = true ∨ f 3 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,3] : List (Fin 7)).contains x && ([0,1,2,3] : List (Fin 7)).contains y); f 4 5 = false ∧ (∀ x y : Fin 7, x ≠ 4 → x ≠ 5 → y ≠ 4 → y ≠ 5 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 4 → x ≠ 5 → missing x 4 = false ∨ missing x 5 = false))) ∧
    (let E := ([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 2 = false ∧ f 1 4 = false ∧ (f 0 1 = true → f 2 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 1 2 = true ∨ f 1 4 = true))) ∧ (f 0 2 = true → f 1 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 2 1 = true ∨ f 2 4 = true))) ∧ (f 0 4 = true → f 1 2 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 4 1 = true ∨ f 4 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,4] : List (Fin 7)).contains x && ([0,1,2,4] : List (Fin 7)).contains y); f 3 6 = false ∧ (∀ x y : Fin 7, x ≠ 3 → x ≠ 6 → y ≠ 3 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 3 → x ≠ 6 → missing x 3 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 1 3 = false ∧ f 2 4 = false ∧ (f 1 2 = true → f 3 4 = true → (f 0 5 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 6) = true) ∨ (f 0 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 5 = true ∨ f 0 6 = true ∨ f 5 6 = true) ∧ (f 1 3 = true ∨ f 1 4 = true ∨ f 2 3 = true ∨ f 2 4 = true))) ∧ (f 1 3 = true → f 2 4 = true → (f 0 5 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 6) = true) ∨ (f 0 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 5 = true ∨ f 0 6 = true ∨ f 5 6 = true) ∧ (f 1 2 = true ∨ f 1 4 = true ∨ f 3 2 = true ∨ f 3 4 = true))) ∧ (f 1 4 = true → f 2 3 = true → (f 0 5 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 6) = true) ∨ (f 0 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 5 = true ∨ f 0 6 = true ∨ f 5 6 = true) ∧ (f 1 2 = true ∨ f 1 3 = true ∨ f 4 2 = true ∨ f 4 3 = true)))) ∧ (let missing := fun x y => f x y && !(([1,2,3,4] : List (Fin 7)).contains x && ([1,2,3,4] : List (Fin 7)).contains y); f 0 2 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 2 → y ≠ 0 → y ≠ 2 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 2 → missing x 0 = false ∨ missing x 2 = false))) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
    · intro _ _
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · intro h
      cases h
    · intro h
      cases h
    · intro x y hx4 hx5 hy4 hy5
      fin_cases x <;> fin_cases y
      all_goals first | rfl | exact (hx4 rfl).elim | exact (hx5 rfl).elim | exact (hy4 rfl).elim | exact (hy5 rfl).elim
    · intro x hx4 hx5
      fin_cases x
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact (hx4 rfl).elim | exact (hx5 rfl).elim
  · dsimp only
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
    · intro _ h
      cases h
    · intro h
      cases h
    · intro _ _
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · intro x y hx3 hx6 hy3 hy6
      fin_cases x <;> fin_cases y
      all_goals first | rfl | exact (hx3 rfl).elim | exact (hx6 rfl).elim | exact (hy3 rfl).elim | exact (hy6 rfl).elim
    · intro x hx3 hx6
      fin_cases x
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact (hx3 rfl).elim | exact (hx6 rfl).elim
  · dsimp only
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
    · intro _ _
      exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩))
    · intro h
      cases h
    · intro h
      cases h
    · intro x y hx0 hx2 hy0 hy2
      fin_cases x <;> fin_cases y
      all_goals first | rfl | exact (hx0 rfl).elim | exact (hx2 rfl).elim | exact (hy0 rfl).elim | exact (hy2 rfl).elim
    · intro x hx0 hx2
      fin_cases x
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact (hx0 rfl).elim | exact (hx2 rfl).elim

end PaperFour.ClassPair13

#print axioms PaperFour.ClassPair13.class_pair_13
