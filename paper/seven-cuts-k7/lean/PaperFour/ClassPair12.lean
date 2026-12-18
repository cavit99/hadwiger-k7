import PaperFour

namespace PaperFour.ClassPair12
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_12_a :
    (let E := ([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))
     let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x)
     (f 0 2 = false ∧ f 4 5 = false ∧ (f 0 2 = true → f 4 5 = true → (f 1 3 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 1 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 2 4 = true ∨ f 2 5 = true))) ∧ (f 0 4 = true → f 2 5 = true → (f 1 3 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 1 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 6 = true ∨ f 3 6 = true) ∧ (f 0 2 = true ∨ f 0 5 = true ∨ f 4 2 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 2 4 = true → (f 1 3 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 1 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 6 = true ∨ f 3 6 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 5 2 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,2,4,5] : List (Fin 7)).contains x && ([0,2,4,5] : List (Fin 7)).contains y); f 1 6 = false ∧ (∀ x y : Fin 7, x ≠ 1 → x ≠ 6 → y ≠ 1 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 1 → x ≠ 6 → missing x 1 = false ∨ missing x 6 = false))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · refine ⟨?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
theorem class_pair_12_b :
    (let E := ([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))
     let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x)
     (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 2 6 = false ∧ (∀ x y : Fin 7, x ≠ 2 → x ≠ 6 → y ≠ 2 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 2 → x ≠ 6 → missing x 2 = false ∨ missing x 6 = false))) := by
  dsimp
  refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro x y
    fin_cases x <;> fin_cases y <;> decide
  · intro x
    fin_cases x <;> decide
theorem class_pair_12 : (let E := ([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 2 = false ∧ f 4 5 = false ∧ (f 0 2 = true → f 4 5 = true → (f 1 3 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 1 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 2 4 = true ∨ f 2 5 = true))) ∧ (f 0 4 = true → f 2 5 = true → (f 1 3 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 1 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 6 = true ∨ f 3 6 = true) ∧ (f 0 2 = true ∨ f 0 5 = true ∨ f 4 2 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 2 4 = true → (f 1 3 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 1 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,2,4,5] : List (Fin 7)).any (f 1) = true) ∨ ((f 1 3 = true ∨ f 1 6 = true ∨ f 3 6 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 5 2 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,2,4,5] : List (Fin 7)).contains x && ([0,2,4,5] : List (Fin 7)).contains y); f 1 6 = false ∧ (∀ x y : Fin 7, x ≠ 1 → x ≠ 6 → y ≠ 1 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 1 → x ≠ 6 → missing x 1 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 2 6 = false ∧ (∀ x y : Fin 7, x ≠ 2 → x ≠ 6 → y ≠ 2 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 2 → x ≠ 6 → missing x 2 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 1 3 = false ∧ f 2 4 = false ∧ (f 1 2 = true → f 3 4 = true → (f 0 5 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 6) = true) ∨ (f 0 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 5 = true ∨ f 0 6 = true ∨ f 5 6 = true) ∧ (f 1 3 = true ∨ f 1 4 = true ∨ f 2 3 = true ∨ f 2 4 = true))) ∧ (f 1 3 = true → f 2 4 = true → (f 0 5 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 6) = true) ∨ (f 0 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 5 = true ∨ f 0 6 = true ∨ f 5 6 = true) ∧ (f 1 2 = true ∨ f 1 4 = true ∨ f 3 2 = true ∨ f 3 4 = true))) ∧ (f 1 4 = true → f 2 3 = true → (f 0 5 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 6) = true) ∨ (f 0 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([1,2,3,4] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 5 = true ∨ f 0 6 = true ∨ f 5 6 = true) ∧ (f 1 2 = true ∨ f 1 3 = true ∨ f 4 2 = true ∨ f 4 3 = true)))) ∧ (let missing := fun x y => f x y && !(([1,2,3,4] : List (Fin 7)).contains x && ([1,2,3,4] : List (Fin 7)).contains y); f 0 2 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 2 → y ≠ 0 → y ≠ 2 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 2 → missing x 0 = false ∨ missing x 2 = false))) := by
  refine ⟨class_pair_12_a, class_pair_12_b, ?_⟩
  apply And.intro
  · apply And.intro
    · rfl
    · apply And.intro
      · rfl
      · apply And.intro
        · intro _ _
          exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩))
        · apply And.intro
          · intro h _
            exact Bool.noConfusion (h.symm.trans rfl)
          · intro h _
            exact Bool.noConfusion (h.symm.trans rfl)
  · apply And.intro
    · rfl
    · apply And.intro
      · intro x y hx0 hx2 hy0 hy2
        fin_cases x <;> fin_cases y <;>
          (first
            | exact absurd rfl hx0
            | exact absurd rfl hx2
            | exact absurd rfl hy0
            | exact absurd rfl hy2
            | exact rfl)
      · intro x hx0 hx2
        fin_cases x
        · exact absurd rfl hx0
        · right; rfl
        · exact absurd rfl hx2
        · left; rfl
        · right; rfl
        · left; rfl
        · right; rfl

end PaperFour.ClassPair12

#print axioms PaperFour.ClassPair12.class_pair_12
