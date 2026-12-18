import PaperFour

namespace PaperFour.ClassPair14
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_14 : (let E := ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 3 = false ∧ f 1 4 = false ∧ (f 0 1 = true → f 3 4 = true → (f 2 5 = true ∧ ([0,1,3,4] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,3,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,3,4] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 5 = true ∨ f 2 6 = true ∨ f 5 6 = true) ∧ (f 0 3 = true ∨ f 0 4 = true ∨ f 1 3 = true ∨ f 1 4 = true))) ∧ (f 0 3 = true → f 1 4 = true → (f 2 5 = true ∧ ([0,1,3,4] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,3,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,3,4] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 5 = true ∨ f 2 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 3 1 = true ∨ f 3 4 = true))) ∧ (f 0 4 = true → f 1 3 = true → (f 2 5 = true ∧ ([0,1,3,4] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,3,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,3,4] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 5 = true ∨ f 2 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 3 = true ∨ f 4 1 = true ∨ f 4 3 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,3,4] : List (Fin 7)).contains x && ([0,1,3,4] : List (Fin 7)).contains y); f 0 2 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 2 → y ≠ 0 → y ≠ 2 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 2 → missing x 0 = false ∨ missing x 2 = false))) := by
  dsimp only []
  refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
  · decide
  · decide
  · intro _ _
    right
    left
    constructor <;> decide
  · intro h
    cases h
  · intro _ h
    cases h
  · decide
  · intro x y hx0 hx2 hy0 hy2
    match x with
    | 0 => exact absurd rfl hx0
    | 1 =>
      match y with
      | 0 => exact absurd rfl hy0
      | 1 => decide
      | 2 => exact absurd rfl hy2
      | 3 => decide
      | 4 => decide
      | 5 => decide
      | 6 => decide
    | 2 => exact absurd rfl hx2
    | 3 =>
      match y with
      | 0 => exact absurd rfl hy0
      | 1 => decide
      | 2 => exact absurd rfl hy2
      | 3 => decide
      | 4 => decide
      | 5 => decide
      | 6 => decide
    | 4 =>
      match y with
      | 0 => exact absurd rfl hy0
      | 1 => decide
      | 2 => exact absurd rfl hy2
      | 3 => decide
      | 4 => decide
      | 5 => decide
      | 6 => decide
    | 5 =>
      match y with
      | 0 => exact absurd rfl hy0
      | 1 => decide
      | 2 => exact absurd rfl hy2
      | 3 => decide
      | 4 => decide
      | 5 => decide
      | 6 => decide
    | 6 =>
      match y with
      | 0 => exact absurd rfl hy0
      | 1 => decide
      | 2 => exact absurd rfl hy2
      | 3 => decide
      | 4 => decide
      | 5 => decide
      | 6 => decide
  · intro x hx0 hx2
    match x with
    | 0 => exact absurd rfl hx0
    | 1 => exact Or.inl (by decide)
    | 2 => exact absurd rfl hx2
    | 3 => exact Or.inl (by decide)
    | 4 => exact Or.inl (by decide)
    | 5 => exact Or.inr (by decide)
    | 6 => exact Or.inl (by decide)

end PaperFour.ClassPair14

#print axioms PaperFour.ClassPair14.class_pair_14
