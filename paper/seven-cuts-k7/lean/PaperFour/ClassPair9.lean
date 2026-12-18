import PaperFour

namespace PaperFour.ClassPair9
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_9 : (let E := ([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 2 6 = false ∧ (∀ x y : Fin 7, x ≠ 2 → x ≠ 6 → y ≠ 2 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 2 → x ≠ 6 → missing x 2 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 1 2 = false ∧ f 4 5 = false ∧ (f 1 2 = true → f 4 5 = true → (f 0 3 = true ∧ ([1,2,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 0 6 = true ∧ ([1,2,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([1,2,4,5] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 6 = true ∨ f 3 6 = true) ∧ (f 1 4 = true ∨ f 1 5 = true ∨ f 2 4 = true ∨ f 2 5 = true))) ∧ (f 1 4 = true → f 2 5 = true → (f 0 3 = true ∧ ([1,2,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 0 6 = true ∧ ([1,2,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([1,2,4,5] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 6 = true ∨ f 3 6 = true) ∧ (f 1 2 = true ∨ f 1 5 = true ∨ f 4 2 = true ∨ f 4 5 = true))) ∧ (f 1 5 = true → f 2 4 = true → (f 0 3 = true ∧ ([1,2,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 0 6 = true ∧ ([1,2,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([1,2,4,5] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 6 = true ∨ f 3 6 = true) ∧ (f 1 2 = true ∨ f 1 4 = true ∨ f 5 2 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([1,2,4,5] : List (Fin 7)).contains x && ([1,2,4,5] : List (Fin 7)).contains y); f 0 6 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 6 → y ≠ 0 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 6 → missing x 0 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 1 6 = false ∧ (∀ x y : Fin 7, x ≠ 1 → x ≠ 6 → y ≠ 1 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 1 → x ≠ 6 → missing x 1 = false ∨ missing x 6 = false))) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · rfl
      · intro h _
        change false = true at h
        exact (Bool.false_ne_true h).elim
      · intro _ h
        change false = true at h
        exact (Bool.false_ne_true h).elim
      · intro _ _
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · refine ⟨?_, ?_, ?_⟩
      · rfl
      · intro x y h1 h2 h3 h4
        fin_cases x <;> fin_cases y <;> first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | exact absurd rfl h4
          | rfl
      · intro x h1 h2
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact absurd rfl h1
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl h2
  · dsimp only
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · rfl
      · intro h _
        change false = true at h
        exact (Bool.false_ne_true h).elim
      · intro _ _
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · intro h _
        change false = true at h
        exact (Bool.false_ne_true h).elim
    · refine ⟨?_, ?_, ?_⟩
      · rfl
      · intro x y h1 h2 h3 h4
        fin_cases x <;> fin_cases y <;> first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | exact absurd rfl h4
          | rfl
      · intro x h1 h2
        fin_cases x
        · exact absurd rfl h1
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact absurd rfl h2
  · dsimp only
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · rfl
      · intro h _
        change false = true at h
        exact (Bool.false_ne_true h).elim
      · intro _ _
        exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
      · intro _ _
        exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
    · refine ⟨?_, ?_, ?_⟩
      · rfl
      · intro x y h1 h2 h3 h4
        fin_cases x <;> fin_cases y <;> first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | exact absurd rfl h4
          | rfl
      · intro x h1 h2
        fin_cases x
        · exact Or.inl rfl
        · exact absurd rfl h1
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact absurd rfl h2

end PaperFour.ClassPair9

#print axioms PaperFour.ClassPair9.class_pair_9
