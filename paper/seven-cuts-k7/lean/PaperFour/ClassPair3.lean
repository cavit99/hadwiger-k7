import PaperFour

namespace PaperFour.ClassPair3
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_3_08 :
    (let E := ([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 5 = false ∧ f 1 2 = false ∧ (f 0 1 = true → f 2 5 = true → (f 3 4 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 4) = true) ∨ (f 4 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 4 = true ∨ f 3 6 = true ∨ f 4 6 = true) ∧ (f 0 2 = true ∨ f 0 5 = true ∨ f 1 2 = true ∨ f 1 5 = true))) ∧ (f 0 2 = true → f 1 5 = true → (f 3 4 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 4) = true) ∨ (f 4 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 4 = true ∨ f 3 6 = true ∨ f 4 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 2 1 = true ∨ f 2 5 = true))) ∧ (f 0 5 = true → f 1 2 = true → (f 3 4 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 4) = true) ∨ (f 4 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 4 = true ∨ f 3 6 = true ∨ f 4 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 5 1 = true ∨ f 5 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,5] : List (Fin 7)).contains x && ([0,1,2,5] : List (Fin 7)).contains y); f 0 6 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 6 → y ≠ 0 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 6 → missing x 0 = false ∨ missing x 6 = false))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rfl
    · refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · intro h _
          cases h
        · refine ⟨?_, ?_⟩
          · intro h _
            cases h
          · intro h _
            cases h
  · refine ⟨?_, ⟨?_, ?_⟩⟩
    · rfl
    · intro x y hx0 hx6 hy0 hy6
      match x, y with
      | 0, 0 => exact absurd rfl hx0
      | 0, 1 => exact absurd rfl hx0
      | 0, 2 => exact absurd rfl hx0
      | 0, 3 => exact absurd rfl hx0
      | 0, 4 => exact absurd rfl hx0
      | 0, 5 => exact absurd rfl hx0
      | 0, 6 => exact absurd rfl hx0
      | 1, 0 => exact absurd rfl hy0
      | 1, 1 => rfl
      | 1, 2 => rfl
      | 1, 3 => rfl
      | 1, 4 => rfl
      | 1, 5 => rfl
      | 1, 6 => exact absurd rfl hy6
      | 2, 0 => exact absurd rfl hy0
      | 2, 1 => rfl
      | 2, 2 => rfl
      | 2, 3 => rfl
      | 2, 4 => rfl
      | 2, 5 => rfl
      | 2, 6 => exact absurd rfl hy6
      | 3, 0 => exact absurd rfl hy0
      | 3, 1 => rfl
      | 3, 2 => rfl
      | 3, 3 => rfl
      | 3, 4 => rfl
      | 3, 5 => rfl
      | 3, 6 => exact absurd rfl hy6
      | 4, 0 => exact absurd rfl hy0
      | 4, 1 => rfl
      | 4, 2 => rfl
      | 4, 3 => rfl
      | 4, 4 => rfl
      | 4, 5 => rfl
      | 4, 6 => exact absurd rfl hy6
      | 5, 0 => exact absurd rfl hy0
      | 5, 1 => rfl
      | 5, 2 => rfl
      | 5, 3 => rfl
      | 5, 4 => rfl
      | 5, 5 => rfl
      | 5, 6 => exact absurd rfl hy6
      | 6, 0 => exact absurd rfl hx6
      | 6, 1 => exact absurd rfl hx6
      | 6, 2 => exact absurd rfl hx6
      | 6, 3 => exact absurd rfl hx6
      | 6, 4 => exact absurd rfl hx6
      | 6, 5 => exact absurd rfl hx6
      | 6, 6 => exact absurd rfl hx6
    · intro x hx0 hx6
      match x with
      | 0 => exact absurd rfl hx0
      | 1 => exact Or.inl rfl
      | 2 => exact Or.inl rfl
      | 3 => exact Or.inl rfl
      | 4 => exact Or.inr rfl
      | 5 => exact Or.inl rfl
      | 6 => exact absurd rfl hx6
theorem class_pair_3_09 :
    (let E := ([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 1 2 = false ∧ f 3 6 = false ∧ (f 1 2 = true → f 3 6 = true → (f 0 4 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 5) = true) ∨ (f 0 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 4) = true) ∨ (f 4 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 4 = true ∨ f 0 5 = true ∨ f 4 5 = true) ∧ (f 1 3 = true ∨ f 1 6 = true ∨ f 2 3 = true ∨ f 2 6 = true))) ∧ (f 1 3 = true → f 2 6 = true → (f 0 4 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 5) = true) ∨ (f 0 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 4) = true) ∨ (f 4 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 4 = true ∨ f 0 5 = true ∨ f 4 5 = true) ∧ (f 1 2 = true ∨ f 1 6 = true ∨ f 3 2 = true ∨ f 3 6 = true))) ∧ (f 1 6 = true → f 2 3 = true → (f 0 4 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 5) = true) ∨ (f 0 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 4) = true) ∨ (f 4 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 4 = true ∨ f 0 5 = true ∨ f 4 5 = true) ∧ (f 1 2 = true ∨ f 1 3 = true ∨ f 6 2 = true ∨ f 6 3 = true)))) ∧ (let missing := fun x y => f x y && !(([1,2,3,6] : List (Fin 7)).contains x && ([1,2,3,6] : List (Fin 7)).contains y); f 0 5 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 5 → y ≠ 0 → y ≠ 5 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 5 → missing x 0 = false ∨ missing x 5 = false))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
    · decide
  · refine ⟨?_, ?_, ?_⟩
    · decide
    · decide
    · decide
theorem class_pair_3_10 :
    (let E := ([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 2 6 = false ∧ (∀ x y : Fin 7, x ≠ 2 → x ≠ 6 → y ≠ 2 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 2 → x ≠ 6 → missing x 2 = false ∨ missing x 6 = false))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · decide
    · refine ⟨?_, ?_⟩
      · decide
      · refine ⟨?_, ?_⟩
        · decide
        · refine ⟨?_, ?_⟩
          · decide
          · decide
  · refine ⟨?_, ?_⟩
    · decide
    · refine ⟨?_, ?_⟩
      · intro x y hx1 hx2 hy1 hy2
        fin_cases x <;> fin_cases y <;> first
          | exact absurd rfl hx1
          | exact absurd rfl hx2
          | exact absurd rfl hy1
          | exact absurd rfl hy2
          | decide
      · intro x hx1 hx2
        fin_cases x <;> first
          | exact absurd rfl hx1
          | exact absurd rfl hx2
          | decide
theorem class_pair_3 : (let E := ([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 5 = false ∧ f 1 2 = false ∧ (f 0 1 = true → f 2 5 = true → (f 3 4 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 4) = true) ∨ (f 4 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 4 = true ∨ f 3 6 = true ∨ f 4 6 = true) ∧ (f 0 2 = true ∨ f 0 5 = true ∨ f 1 2 = true ∨ f 1 5 = true))) ∧ (f 0 2 = true → f 1 5 = true → (f 3 4 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 4) = true) ∨ (f 4 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 4 = true ∨ f 3 6 = true ∨ f 4 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 2 1 = true ∨ f 2 5 = true))) ∧ (f 0 5 = true → f 1 2 = true → (f 3 4 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 4) = true) ∨ (f 4 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 4 = true ∨ f 3 6 = true ∨ f 4 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 5 1 = true ∨ f 5 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,5] : List (Fin 7)).contains x && ([0,1,2,5] : List (Fin 7)).contains y); f 0 6 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 6 → y ≠ 0 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 6 → missing x 0 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 1 2 = false ∧ f 3 6 = false ∧ (f 1 2 = true → f 3 6 = true → (f 0 4 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 5) = true) ∨ (f 0 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 4) = true) ∨ (f 4 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 4 = true ∨ f 0 5 = true ∨ f 4 5 = true) ∧ (f 1 3 = true ∨ f 1 6 = true ∨ f 2 3 = true ∨ f 2 6 = true))) ∧ (f 1 3 = true → f 2 6 = true → (f 0 4 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 5) = true) ∨ (f 0 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 4) = true) ∨ (f 4 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 4 = true ∨ f 0 5 = true ∨ f 4 5 = true) ∧ (f 1 2 = true ∨ f 1 6 = true ∨ f 3 2 = true ∨ f 3 6 = true))) ∧ (f 1 6 = true → f 2 3 = true → (f 0 4 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 5) = true) ∨ (f 0 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 4) = true) ∨ (f 4 5 = true ∧ ([1,2,3,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 4 = true ∨ f 0 5 = true ∨ f 4 5 = true) ∧ (f 1 2 = true ∨ f 1 3 = true ∨ f 6 2 = true ∨ f 6 3 = true)))) ∧ (let missing := fun x y => f x y && !(([1,2,3,6] : List (Fin 7)).contains x && ([1,2,3,6] : List (Fin 7)).contains y); f 0 5 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 5 → y ≠ 0 → y ≠ 5 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 5 → missing x 0 = false ∨ missing x 5 = false))) ∧
    (let E := ([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 2 6 = false ∧ (∀ x y : Fin 7, x ≠ 2 → x ≠ 6 → y ≠ 2 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 2 → x ≠ 6 → missing x 2 = false ∨ missing x 6 = false))) := by
  refine ⟨class_pair_3_08, ?_⟩
  exact ⟨class_pair_3_09, class_pair_3_10⟩

end PaperFour.ClassPair3

#print axioms PaperFour.ClassPair3.class_pair_3
