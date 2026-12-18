import PaperFour

namespace PaperFour.ClassBoth2
open C21 C21.Graph Finset
open scoped Classical
theorem class_both_2 : (let E := ([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 6 = false ∧ (f 0 1 = true → f 4 6 = true → (f 2 3 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 2 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 5 = true ∨ f 3 5 = true) ∧ (f 0 4 = true ∨ f 0 6 = true ∨ f 1 4 = true ∨ f 1 6 = true))) ∧ (f 0 4 = true → f 1 6 = true → (f 2 3 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 2 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 5 = true ∨ f 3 5 = true) ∧ (f 0 1 = true ∨ f 0 6 = true ∨ f 4 1 = true ∨ f 4 6 = true))) ∧ (f 0 6 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 5) = true) ∨ (f 2 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 5 = true ∧ ([0,1,4,6] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 5 = true ∨ f 3 5 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 6 1 = true ∨ f 6 4 = true)))) ∧ (f 2 3 = false ∧ f 5 6 = false ∧ (f 2 3 = true → f 5 6 = true → (f 0 1 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 4 = true ∨ f 1 4 = true) ∧ (f 2 5 = true ∨ f 2 6 = true ∨ f 3 5 = true ∨ f 3 6 = true))) ∧ (f 2 5 = true → f 3 6 = true → (f 0 1 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 4 = true ∨ f 1 4 = true) ∧ (f 2 3 = true ∨ f 2 6 = true ∨ f 5 3 = true ∨ f 5 6 = true))) ∧ (f 2 6 = true → f 3 5 = true → (f 0 1 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 1) = true) ∨ (f 1 4 = true ∧ ([2,3,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 1 = true ∨ f 0 4 = true ∨ f 1 4 = true) ∧ (f 2 3 = true ∨ f 2 5 = true ∨ f 6 3 = true ∨ f 6 5 = true)))) ∧ (∀ e ∈ E, (e.1 ∈ ([0,1,4,6] : List (Fin 7)) ∧ e.2 ∈ ([0,1,4,6] : List (Fin 7))) ∨ (e.1 ∈ ([2,3,5,6] : List (Fin 7)) ∧ e.2 ∈ ([2,3,5,6] : List (Fin 7))))) ∧
    (let E := ([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (f 0 1 = false ∧ f 4 5 = false ∧ (f 0 1 = true → f 4 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 4 = true ∨ f 0 5 = true ∨ f 1 4 = true ∨ f 1 5 = true))) ∧ (f 0 4 = true → f 1 5 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 5 = true ∨ f 4 1 = true ∨ f 4 5 = true))) ∧ (f 0 5 = true → f 1 4 = true → (f 2 3 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 6) = true) ∨ (f 2 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 3) = true) ∨ (f 3 6 = true ∧ ([0,1,4,5] : List (Fin 7)).any (f 2) = true) ∨ ((f 2 3 = true ∨ f 2 6 = true ∨ f 3 6 = true) ∧ (f 0 1 = true ∨ f 0 4 = true ∨ f 5 1 = true ∨ f 5 4 = true)))) ∧ (f 1 2 = false ∧ f 5 6 = false ∧ (f 1 2 = true → f 5 6 = true → (f 0 3 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 4 = true ∨ f 3 4 = true) ∧ (f 1 5 = true ∨ f 1 6 = true ∨ f 2 5 = true ∨ f 2 6 = true))) ∧ (f 1 5 = true → f 2 6 = true → (f 0 3 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 4 = true ∨ f 3 4 = true) ∧ (f 1 2 = true ∨ f 1 6 = true ∨ f 5 2 = true ∨ f 5 6 = true))) ∧ (f 1 6 = true → f 2 5 = true → (f 0 3 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 4) = true) ∨ (f 0 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 3) = true) ∨ (f 3 4 = true ∧ ([1,2,5,6] : List (Fin 7)).any (f 0) = true) ∨ ((f 0 3 = true ∨ f 0 4 = true ∨ f 3 4 = true) ∧ (f 1 2 = true ∨ f 1 5 = true ∨ f 6 2 = true ∨ f 6 5 = true)))) ∧ (∀ e ∈ E, (e.1 ∈ ([0,1,4,5] : List (Fin 7)) ∧ e.2 ∈ ([0,1,4,5] : List (Fin 7))) ∨ (e.1 ∈ ([1,2,5,6] : List (Fin 7)) ∧ e.2 ∈ ([1,2,5,6] : List (Fin 7))))) := by
  refine ⟨?_, ?_⟩
  · extract_lets E f
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨rfl, rfl, ?_, ?_, ?_⟩, ?_⟩
    · intro h _
      have h' : false = true := h
      cases h'
    · intro _ _
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro _ _
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro h _
      have h' : false = true := h
      cases h'
    · intro _ _
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro _ _
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro e he
      dsimp only [E] at he
      simp only [List.mem_cons, List.mem_nil_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
      · exact he.elim
  · extract_lets E f
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨rfl, rfl, ?_, ?_, ?_⟩, ?_⟩
    · intro h _
      have h' : false = true := h
      cases h'
    · intro _ h
      have h' : false = true := h
      cases h'
    · intro _ _
      exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
    · intro h _
      have h' : false = true := h
      cases h'
    · intro h _
      have h' : false = true := h
      cases h'
    · intro _ _
      exact Or.inr (Or.inr (Or.inr
        ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩))
    · intro e he
      dsimp only [E] at he
      simp only [List.mem_cons, List.mem_nil_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | he
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
      · exact he.elim

end PaperFour.ClassBoth2

#print axioms PaperFour.ClassBoth2.class_both_2
