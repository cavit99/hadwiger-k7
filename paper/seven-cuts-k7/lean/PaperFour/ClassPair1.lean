import PaperFour

namespace PaperFour.ClassPair1
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_1 : (let E := ([(0,4),(1,5),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 2 4 = false ∧ (f 0 1 = true → f 2 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 1 2 = true ∨ f 1 4 = true))) ∧ (f 0 2 = true → f 1 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 2 1 = true ∨ f 2 4 = true))) ∧ (f 0 4 = true → f 1 2 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 4 1 = true ∨ f 4 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,4] : List (Fin 7)).contains x && ([0,1,2,4] : List (Fin 7)).contains y); f 1 2 = false ∧ (∀ x y : Fin 7, x ≠ 1 → x ≠ 2 → y ≠ 1 → y ≠ 2 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 1 → x ≠ 2 → missing x 1 = false ∨ missing x 2 = false))) ∧
    (let E := ([(0,4),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 2 4 = false ∧ (f 0 1 = true → f 2 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 1 2 = true ∨ f 1 4 = true))) ∧ (f 0 2 = true → f 1 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 2 1 = true ∨ f 2 4 = true))) ∧ (f 0 4 = true → f 1 2 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 4 1 = true ∨ f 4 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,4] : List (Fin 7)).contains x && ([0,1,2,4] : List (Fin 7)).contains y); f 1 6 = false ∧ (∀ x y : Fin 7, x ≠ 1 → x ≠ 6 → y ≠ 1 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 1 → x ≠ 6 → missing x 1 = false ∨ missing x 6 = false))) ∧
    (let E := ([(0,4),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 2 4 = false ∧ (f 0 1 = true → f 2 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 2 = true ∨ f 0 4 = true ∨ f 1 2 = true ∨ f 1 4 = true))) ∧ (f 0 2 = true → f 1 4 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 2 1 = true ∨ f 2 4 = true))) ∧ (f 0 4 = true → f 1 2 = true → (f 3 5 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 6) = true) ∨ (f 3 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 5) = true) ∨ (f 5 6 = true ∧ ([0,1,2,4] : List (Fin 7)).any (f 3) = true) ∨ ((f 3 5 = true ∨ f 3 6 = true ∨ f 5 6 = true) ∧ (f 0 1 = true ∨ f 0 2 = true ∨ f 4 1 = true ∨ f 4 2 = true)))) ∧ (let missing := fun x y => f x y && !(([0,1,2,4] : List (Fin 7)).contains x && ([0,1,2,4] : List (Fin 7)).contains y); f 1 6 = false ∧ (∀ x y : Fin 7, x ≠ 1 → x ≠ 6 → y ≠ 1 → y ≠ 6 → missing x y = false) ∧ (∀ x : Fin 7, x ≠ 1 → x ≠ 6 → missing x 1 = false ∨ missing x 6 = false))) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · decide +kernel
      · decide +kernel
      · intro h
        have hfeq : false = true := by
          refine Eq.trans ?_ h
          decide +kernel
        nomatch hfeq
      · intro h
        have hfeq : false = true := by
          refine Eq.trans ?_ h
          decide +kernel
        nomatch hfeq
      · intro _ h
        have hfeq : false = true := by
          refine Eq.trans ?_ h
          decide +kernel
        nomatch hfeq
    · refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro x y hx1 hx2 hy1 hy2
        match x with
        | 1 => exact False.elim (hx1 rfl)
        | 2 => exact False.elim (hx2 rfl)
        | 0 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 2 => exact False.elim (hy2 rfl)
          | 0 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
          | 6 => decide +kernel
        | 3 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 2 => exact False.elim (hy2 rfl)
          | 0 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
          | 6 => decide +kernel
        | 4 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 2 => exact False.elim (hy2 rfl)
          | 0 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
          | 6 => decide +kernel
        | 5 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 2 => exact False.elim (hy2 rfl)
          | 0 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
          | 6 => decide +kernel
        | 6 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 2 => exact False.elim (hy2 rfl)
          | 0 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
          | 6 => decide +kernel
      · intro x _ _
        match x with
        | 0 => decide +kernel
        | 1 => decide +kernel
        | 2 => decide +kernel
        | 3 => decide +kernel
        | 4 => decide +kernel
        | 5 => decide +kernel
        | 6 => decide +kernel
  · dsimp
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · decide +kernel
      · decide +kernel
      · intro h
        have hfeq : false = true := by
          refine Eq.trans ?_ h
          decide +kernel
        nomatch hfeq
      · intro h
        have hfeq : false = true := by
          refine Eq.trans ?_ h
          decide +kernel
        nomatch hfeq
      · intro _ h
        have hfeq : false = true := by
          refine Eq.trans ?_ h
          decide +kernel
        nomatch hfeq
    · refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro x y hx1 hx6 hy1 hy6
        match x with
        | 1 => exact False.elim (hx1 rfl)
        | 6 => exact False.elim (hx6 rfl)
        | 0 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
        | 2 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
        | 3 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
        | 4 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
        | 5 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
      · intro x _ _
        match x with
        | 0 => decide +kernel
        | 1 => decide +kernel
        | 2 => decide +kernel
        | 3 => decide +kernel
        | 4 => decide +kernel
        | 5 => decide +kernel
        | 6 => decide +kernel
  · dsimp
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · decide +kernel
      · decide +kernel
      · intro h
        have hfeq : false = true := by
          refine Eq.trans ?_ h
          decide +kernel
        nomatch hfeq
      · intro h
        have hfeq : false = true := by
          refine Eq.trans ?_ h
          decide +kernel
        nomatch hfeq
      · intro _ h
        have hfeq : false = true := by
          refine Eq.trans ?_ h
          decide +kernel
        nomatch hfeq
    · refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro x y hx1 hx6 hy1 hy6
        match x with
        | 1 => exact False.elim (hx1 rfl)
        | 6 => exact False.elim (hx6 rfl)
        | 0 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
        | 2 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
        | 3 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
        | 4 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
        | 5 =>
          match y with
          | 1 => exact False.elim (hy1 rfl)
          | 6 => exact False.elim (hy6 rfl)
          | 0 => decide +kernel
          | 2 => decide +kernel
          | 3 => decide +kernel
          | 4 => decide +kernel
          | 5 => decide +kernel
      · intro x _ _
        match x with
        | 0 => decide +kernel
        | 1 => decide +kernel
        | 2 => decide +kernel
        | 3 => decide +kernel
        | 4 => decide +kernel
        | 5 => decide +kernel
        | 6 => decide +kernel

end PaperFour.ClassPair1

#print axioms PaperFour.ClassPair1.class_pair_1
