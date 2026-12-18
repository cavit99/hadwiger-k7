import PaperFour

namespace PaperFour.ClassPair5
open C21 C21.Graph Finset
open scoped Classical
lemma class_pair_5_15 : (let E := ([(0,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 2 4 = false ∧ (f 0 1 = true → f 2 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 1 2 = true ∨ f 1 4 = true))) ∧ (f 0 2 = true → f 1 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 2 1 = true ∨ f 2 4 = true))) ∧ (f 0 4 = true → f 1 2 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 4 1 = true ∨ f 4 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,4] : List (Fin 7)).contains x && ([0,1,2,4] : List (Fin 7)).contains y); f 5 6 = false ∧ (∀ x y : Fin 7, x ≠ 5 → x ≠ 6 → y ≠ 5 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 5 → x ≠ 6 → missing x 5 = false ∨ missing x 6 = false))) := by
  dsimp only
  refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
  · first
      | rfl
      | decide +kernel
  · first
      | rfl
      | decide +kernel
  · intro h
    exfalso
    revert h
    decide +kernel
  · intro h
    exfalso
    revert h
    decide +kernel
  · intro _ h
    exfalso
    revert h
    decide +kernel
  · first
      | rfl
      | decide +kernel
  · intro x y hx5 hx6 hy5 hy6
    fin_cases x <;> fin_cases y
    all_goals
      first
        | contradiction
        | exact absurd rfl hx5
        | exact absurd rfl hx6
        | exact absurd rfl hy5
        | exact absurd rfl hy6
        | rfl
        | decide +kernel
  · intro x hx5 hx6
    fin_cases x
    all_goals
      first
        | contradiction
        | exact absurd rfl hx5
        | exact absurd rfl hx6
        | decide +kernel
lemma class_pair_5_16 : (let E := ([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 3 6 = false ∧ (∀ x y : Fin 7, x ≠ 3 → x ≠ 6 → y ≠ 3 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 3 → x ≠ 6 → missing x 3 = false ∨ missing x 6 = false))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · exact fun _ _ => Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl (by decide)), Or.inr (Or.inl (by decide))⟩))
    · decide
  · refine ⟨?_, ?_, ?_⟩
    · decide
    · intro x y hx3 hx6 hy3 hy6
      revert hx3 hx6 hy3 hy6
      fin_cases x <;> fin_cases y <;> decide
    · intro x hx3 hx6
      revert hx3 hx6
      fin_cases x <;> decide
lemma class_pair_5_17 : (let E := ([(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 1 6 = false ∧ (∀ x y : Fin 7, x ≠ 1 → x ≠ 6 → y ≠ 1 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 1 → x ≠ 6 → missing x 1 = false ∨ missing x 6 = false))) := by
  conv => zeta
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
    · first | decide | rfl
    · first | decide | rfl
    · intro h _
      exact absurd h (by decide)
    · intro _ _
      refine Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl ?_), Or.inr (Or.inl ?_)⟩))
      · first | decide | rfl
      · first | decide | rfl
    · intro _ h
      exact absurd h (by decide)
  · conv => zeta
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · first | decide | rfl
    · intro x y hx1 hx6 hy1 hy6
      fin_cases x <;> fin_cases y <;> first
        | exact absurd rfl hx1
        | exact absurd rfl hx6
        | exact absurd rfl hy1
        | exact absurd rfl hy6
        | decide
        | rfl
    · intro x hx1 hx6
      fin_cases x <;> first
        | exact absurd rfl hx1
        | exact absurd rfl hx6
        | exact Or.inl (by first | decide | rfl)
theorem class_pair_5 : (let E := ([(0,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 2 4 = false ∧ (f 0 1 = true → f 2 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 1 2 = true ∨ f 1 4 = true))) ∧ (f 0 2 = true → f 1 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 2 1 = true ∨ f 2 4 = true))) ∧ (f 0 4 = true → f 1 2 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 4 1 = true ∨ f 4 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,4] : List (Fin 7)).contains x && ([0,1,2,4] : List (Fin 7)).contains y); f 5 6 = false ∧ (∀ x y : Fin 7, x ≠ 5 → x ≠ 6 → y ≠ 5 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 5 → x ≠ 6 → missing x 5 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 3 6 = false ∧ (∀ x y : Fin 7, x ≠ 3 → x ≠ 6 → y ≠ 3 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 3 → x ≠ 6 → missing x 3 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 1 6 = false ∧ (∀ x y : Fin 7, x ≠ 1 → x ≠ 6 → y ≠ 1 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 1 → x ≠ 6 → missing x 1 = false ∨ missing x 6 = false))) := by
  exact ⟨class_pair_5_15, class_pair_5_16, class_pair_5_17⟩

end PaperFour.ClassPair5

#print axioms PaperFour.ClassPair5.class_pair_5
