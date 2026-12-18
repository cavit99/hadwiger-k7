import PaperFour

namespace PaperFour.CoverageC1
open C21 C21.Graph Finset
open scoped Classical
theorem coverage_c1 : let E := ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∃ e ∈ E, e.1 ∉ ([1,2,4] : List (Fin 7)) ∧ e.2 ∉ ([1,2,4] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([1,2,4] : List (Fin 7)) ∧ p.2 ∉ ([1,2,4] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ (∃ e ∈ E, e.1 ∉ ([1,2,4] : List (Fin 7)) ∧ e.2 ∉ ([1,2,4] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([1,2,4] : List (Fin 7)) ∧ p.2 ∉ ([1,2,4] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ f : Fin 7 → Bool, ((∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([3,5,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([3] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([5,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([0,5] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([5] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([0,6] : List (Fin 7)), f x ≠ c))) ∧ ((∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([3,5,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([3] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([5,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([5] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([3,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([3,5] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([6] : List (Fin 7)), f x ≠ c))) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(0, 5), ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · refine ⟨(3, 6), ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · decide
  · refine ⟨(0, 5), ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · refine ⟨(3, 6), ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · decide
  · intro f
    have bne : ∀ b : Bool, b ≠ Bool.not b := by
      intro b
      cases b <;> decide
    constructor
    · by_cases h05 : f 0 = f 5
      · right; right; left
        refine ⟨Bool.not (f 0), ?_, ?_⟩
        · intro x hx
          cases hx
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil] at hx
          rcases hx with rfl | hx
          · exact bne (f 0)
          · rcases hx with rfl | hx
            · rw [h05]
              exact bne (f 5)
            · cases hx
      · by_cases h56 : f 5 = f 6
        · by_cases h35 : f 3 = f 5
          · left
            refine ⟨Bool.not (f 5), ?_, ?_⟩
            · intro x hx
              cases hx
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil] at hx
              rcases hx with rfl | hx
              · rw [h35]
                exact bne (f 5)
              · rcases hx with rfl | hx
                · exact bne (f 5)
                · rcases hx with rfl | hx
                  · rw [← h56]
                    exact bne (f 5)
                  · cases hx
          · right; left
            refine ⟨f 3, ?_, ?_⟩
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil] at hx
              rcases hx with rfl | hx
              · rfl
              · cases hx
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil] at hx
              rcases hx with rfl | hx
              · exact fun h => h35 h.symm
              · rcases hx with rfl | hx
                · rw [← h56]
                  exact fun h => h35 h.symm
                · cases hx
        · right; right; right
          refine ⟨f 5, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · rfl
            · cases hx
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · exact h05
            · rcases hx with rfl | hx
              · exact fun h => h56 h.symm
              · cases hx
    · by_cases h35 : f 3 = f 5
      · by_cases h36 : f 3 = f 6
        · left
          refine ⟨Bool.not (f 3), ?_, ?_⟩
          · intro x hx
            cases hx
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · exact bne (f 3)
            · rcases hx with rfl | hx
              · rw [← h35]
                exact bne (f 3)
              · rcases hx with rfl | hx
                · rw [← h36]
                  exact bne (f 3)
                · cases hx
        · right; right; right
          refine ⟨f 3, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · rfl
            · rcases hx with rfl | hx
              · exact h35.symm
              · cases hx
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · exact fun h => h36 h.symm
            · cases hx
      · by_cases h56 : f 5 = f 6
        · right; left
          refine ⟨f 3, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · rfl
            · cases hx
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · exact fun h => h35 h.symm
            · rcases hx with rfl | hx
              · rw [← h56]
                exact fun h => h35 h.symm
              · cases hx
        · right; right; left
          refine ⟨f 5, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · rfl
            · cases hx
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · exact h35
            · rcases hx with rfl | hx
              · exact fun h => h56 h.symm
              · cases hx

end PaperFour.CoverageC1

#print axioms PaperFour.CoverageC1.coverage_c1
