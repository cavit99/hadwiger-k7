import PaperFour

namespace PaperFour.ClassPair6
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_6 : (let E := ([(0,4),(0,5),(1,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 2 5 = false ∧ (f 0 1 = true → f 2 5 = true → (f 3 4 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 4) = true) ∨ (f 4 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 4 = true ∨ f 3 6 = true ∨ f 4 6 = true) ∧ (f 0 2 = true ∨ f 0 5 = true ∨ f 1 2 = true ∨ f 1 5 = true))) ∧ (f 0 2 = true → f 1 5 = true → (f 3 4 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 4) = true) ∨ (f 4 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 4 = true ∨ f 3 6 = true ∨ f 4 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 2 1 = true ∨ f 2 5 = true))) ∧ (f 0 5 = true → f 1 2 = true → (f 3 4 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 4) = true) ∨ (f 4 6 = true ∧ ([0,1,2,5] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 4 = true ∨ f 3 6 = true ∨ f 4 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 5 1 = true ∨ f 5 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,5] : List (Fin 7)).contains x && ([0,1,2,5] : List (Fin 7)).contains y); f 0 6 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 6 → y ≠ 0 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 6 → missing x 0 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,4,5] : List (Fin 7)).contains x && ([0,1,4,5] : List (Fin 7)).contains y); f 4 6 = false ∧ (∀ x y : Fin 7, x ≠ 4 → x ≠ 6 → y ≠ 4 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 4 → x ≠ 6 → missing x 4 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 1 2 = false ∧ f 5 6 = false ∧ (f 1 2 = true → f 5 6 = true → (f 0 3 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 4 = true ∨ f 3 4 = true) ∧ (f 1 5 = true ∨ f 1 6 = true ∨ f 2 5 = true ∨ f 2 6 = true))) ∧ (f 1 5 = true → f 2 6 = true → (f 0 3 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 4 = true ∨ f 3 4 = true) ∧ (f 1 2 = true ∨ f 1 6 = true ∨ f 5 2 = true ∨ f 5 6 = true))) ∧ (f 1 6 = true → f 2 5 = true → (f 0 3 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 4 = true ∨ f 3 4 = true) ∧ (f 1 2 = true ∨ f 1 5 = true ∨ f 6 2 = true ∨ f 6 5 = true)))) ∧ (let missing := fun x y => f x y && !(([1,2,5,6] : List (Fin 7)).contains x && ([1,2,5,6] : List (Fin 7)).contains y); f 0 3 = false ∧ (∀ x y : Fin 7, x ≠ 0 → x ≠ 3 → y ≠ 0 → y ≠ 3 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 0 → x ≠ 3 → missing x 0 = false ∨ missing x 3 = false))) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine ⟨⟨rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
    · intro h k
      first | exact (Bool.false_ne_true h).elim | exact (Bool.false_ne_true k).elim | decide +kernel
    · intro h k
      first | exact (Bool.false_ne_true h).elim | exact (Bool.false_ne_true k).elim | decide +kernel
    · intro h k
      first | exact (Bool.false_ne_true h).elim | exact (Bool.false_ne_true k).elim | decide +kernel
    · intro x y h1 h2 h3 h4
      fin_cases x <;> fin_cases y <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl h3
        | exact absurd rfl h4
        | rfl
    · intro x h1 h2
      fin_cases x <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact Or.inl rfl
        | exact Or.inr rfl

end PaperFour.ClassPair6

#print axioms PaperFour.ClassPair6.class_pair_6
