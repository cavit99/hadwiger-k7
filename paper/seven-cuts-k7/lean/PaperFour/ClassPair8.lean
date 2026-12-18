import PaperFour

namespace PaperFour.ClassPair8
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_8 : (let E := ([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 2 = false ∧ f 4 6 = false ∧ (f 0 2 = true → f 4 6 = true → (f 1 3 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 5 = true ∨ f 3 5 = true) ∧ (f 0 4 = true ∨ f 0 6 = true ∨ f 2 4 = true ∨ f 2 6 = true))) ∧ (f 0 4 = true → f 2 6 = true → (f 1 3 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 5 = true ∨ f 3 5 = true) ∧ (f 0 2 = true ∨ f 0 6 = true ∨ f 4 2 = true ∨ f 4 6 = true))) ∧ (f 0 6 = true → f 2 4 = true → (f 1 3 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 1 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,2,4,6] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 5 = true ∨ f 3 5 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 6 2 = true ∨ f 6 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,2,4,6] : List (Fin 7)).contains x && ([0,2,4,6] : List (Fin 7)).contains y); f 1 5 = false ∧ (∀ x y : Fin 7, x ≠ 1 → x ≠ 5 → y ≠ 1 → y ≠ 5 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 1 → x ≠ 5 → missing x 1 = false ∨ missing x 5 = false))) ∧
    (let E := ([(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 2 6 = false ∧ (∀ x y : Fin 7, x ≠ 2 → x ≠ 6 → y ≠ 2 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 2 → x ≠ 6 → missing x 2 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(1,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 2 4 = false ∧ (f 0 1 = true → f 2 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 1 2 = true ∨ f 1 4 = true))) ∧ (f 0 2 = true → f 1 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 2 1 = true ∨ f 2 4 = true))) ∧ (f 0 4 = true → f 1 2 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 4 1 = true ∨ f 4 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,4] : List (Fin 7)).contains x && ([0,1,2,4] : List (Fin 7)).contains y); f 5 6 = false ∧ (∀ x y : Fin 7, x ≠ 5 → x ≠ 6 → y ≠ 5 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 5 → x ≠ 6 → missing x 5 = false ∨ missing x 6 = false))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · rfl
      · intro h _
        change (false = true) at h
        nomatch h
      · intro _ _
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · intro _ h
        change (false = true) at h
        nomatch h
    · refine ⟨?_, ?_, ?_⟩
      · rfl
      · intro x y hx1 hx5 hy1 hy5
        match x with
        | 1 => exact absurd rfl hx1
        | 5 => exact absurd rfl hx5
        | 0 | 2 | 3 | 4 | 6 =>
          match y with
          | 1 => exact absurd rfl hy1
          | 5 => exact absurd rfl hy5
          | 0 | 2 | 3 | 4 | 6 => rfl
      · intro x hx1 hx5
        match x with
        | 1 => exact absurd rfl hx1
        | 5 => exact absurd rfl hx5
        | 0 | 2 | 3 => left; rfl
        | 4 | 6 => right; rfl
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · rfl
      · intro h _
        change (false = true) at h
        nomatch h
      · intro _ h
        change (false = true) at h
        nomatch h
      · intro _ _
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · refine ⟨?_, ?_, ?_⟩
      · rfl
      · intro x y hx2 hx6 hy2 hy6
        match x with
        | 2 => exact absurd rfl hx2
        | 6 => exact absurd rfl hx6
        | 0 | 1 | 3 | 4 | 5 =>
          match y with
          | 2 => exact absurd rfl hy2
          | 6 => exact absurd rfl hy6
          | 0 | 1 | 3 | 4 | 5 => rfl
      · intro x hx2 hx6
        match x with
        | 2 => exact absurd rfl hx2
        | 6 => exact absurd rfl hx6
        | 0 | 1 | 3 | 4 => left; rfl
        | 5 => right; rfl
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · rfl
      · intro h _
        change (false = true) at h
        nomatch h
      · intro h _
        change (false = true) at h
        nomatch h
      · intro _ h
        change (false = true) at h
        nomatch h
    · refine ⟨?_, ?_, ?_⟩
      · rfl
      · intro x y hx5 hx6 hy5 hy6
        match x with
        | 5 => exact absurd rfl hx5
        | 6 => exact absurd rfl hx6
        | 0 | 1 | 2 | 3 | 4 =>
          match y with
          | 5 => exact absurd rfl hy5
          | 6 => exact absurd rfl hy6
          | 0 | 1 | 2 | 3 | 4 => rfl
      · intro x hx5 hx6
        match x with
        | 5 => exact absurd rfl hx5
        | 6 => exact absurd rfl hx6
        | 0 | 2 => right; rfl
        | 1 | 3 | 4 => left; rfl

end PaperFour.ClassPair8

#print axioms PaperFour.ClassPair8.class_pair_8
