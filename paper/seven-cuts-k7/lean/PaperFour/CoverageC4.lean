import PaperFour

namespace PaperFour.CoverageC4
open C21 C21.Graph Finset
open scoped Classical
theorem bool_ne_bnot (b : Bool) : b ≠ !b := by
  cases b <;> decide

theorem coverage_c4 : let E := ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∃ e ∈ E, e.1 ∉ ([1,2,3] : List (Fin 7)) ∧ e.2 ∉ ([1,2,3] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([1,2,3] : List (Fin 7)) ∧ p.2 ∉ ([1,2,3] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ (∃ e ∈ E, e.1 ∉ ([1,3,5] : List (Fin 7)) ∧ e.2 ∉ ([1,3,5] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([1,3,5] : List (Fin 7)) ∧ p.2 ∉ ([1,3,5] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ f : Fin 7 → Bool, ((∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([4,5,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([4] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([5,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([0,5] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([5] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([0,6] : List (Fin 7)), f x ≠ c))) ∧ ((∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([4,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([4] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([6] : List (Fin 7)), f x ≠ c))) := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro f
    constructor
    · by_cases h45 : f 4 = f 5
      · by_cases h56 : f 5 = f 6
        · left
          refine ⟨!(f 4), ?_, ?_⟩
          · intro x hx
            cases hx
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact bool_ne_bnot (f 4)
            · rcases List.mem_cons.mp hx with rfl | hx
              · rw [← h45]
                exact bool_ne_bnot (f 4)
              · rcases List.mem_cons.mp hx with rfl | hx
                · rw [← h56, ← h45]
                  exact bool_ne_bnot (f 4)
                · cases hx
        · by_cases h05 : f 0 = f 5
          · right; right; left
            refine ⟨!(f 0), ?_, ?_⟩
            · intro x hx
              cases hx
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact bool_ne_bnot (f 0)
              · rcases List.mem_cons.mp hx with rfl | hx
                · rw [← h05]
                  exact bool_ne_bnot (f 0)
                · cases hx
          · right; right; right
            refine ⟨f 5, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · rfl
              · cases hx
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact h05
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact Ne.symm h56
                · cases hx
      · by_cases h56 : f 5 = f 6
        · right; left
          refine ⟨f 4, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · rfl
            · cases hx
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Ne.symm h45
            · rcases List.mem_cons.mp hx with rfl | hx
              · rw [← h56]
                exact Ne.symm h45
              · cases hx
        · by_cases h05 : f 0 = f 5
          · right; right; left
            refine ⟨!(f 0), ?_, ?_⟩
            · intro x hx
              cases hx
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact bool_ne_bnot (f 0)
              · rcases List.mem_cons.mp hx with rfl | hx
                · rw [← h05]
                  exact bool_ne_bnot (f 0)
                · cases hx
          · right; right; right
            refine ⟨f 5, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · rfl
              · cases hx
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact h05
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact Ne.symm h56
                · cases hx
    · by_cases h46 : f 4 = f 6
      · left
        refine ⟨!(f 4), ?_, ?_⟩
        · intro x hx
          cases hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact bool_ne_bnot (f 4)
          · rcases List.mem_cons.mp hx with rfl | hx
            · rw [← h46]
              exact bool_ne_bnot (f 4)
            · cases hx
      · right
        refine ⟨f 4, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · cases hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Ne.symm h46
          · cases hx

end PaperFour.CoverageC4

#print axioms PaperFour.CoverageC4.coverage_c4
