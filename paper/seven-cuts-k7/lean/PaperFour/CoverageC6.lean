import PaperFour

namespace PaperFour.CoverageC6
open C21 C21.Graph Finset
open scoped Classical
theorem coverage_c6 : let E := ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∃ e ∈ E, e.1 ∉ ([0,2,4] : List (Fin 7)) ∧ e.2 ∉ ([0,2,4] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([0,2,4] : List (Fin 7)) ∧ p.2 ∉ ([0,2,4] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ (∃ e ∈ E, e.1 ∉ ([2,3,4] : List (Fin 7)) ∧ e.2 ∉ ([2,3,4] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([2,3,4] : List (Fin 7)) ∧ p.2 ∉ ([2,3,4] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ f : Fin 7 → Bool, ((∃ c : Bool, (∀ x ∈ ([5,6] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([6] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([5] : List (Fin 7)), f x ≠ c))) ∧ ((∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([5,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([5] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([6] : List (Fin 7)), f x ≠ c))) := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · refine Exists.intro (1, 3) ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · refine Exists.intro (5, 6) ⟨?_, ?_, ?_, ?_⟩ <;> decide
  · refine Exists.intro (0, 1) ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · refine Exists.intro (5, 6) ⟨?_, ?_, ?_, ?_⟩ <;> decide
  · intro f
    have hne : ∀ b : Bool, b ≠ Bool.not b := by
      intro b
      cases b <;> decide
    constructor
    · by_cases h : f 5 = f 6
      · left
        refine ⟨f 5, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl
          · rfl
          · exact h.symm
        · intro x hx
          exact (List.not_mem_nil hx).elim
      · right
        refine ⟨f 6, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          subst hx
          rfl
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          subst hx
          exact h
    · by_cases h : f 5 = f 6
      · left
        refine ⟨Bool.not (f 5), ?_, ?_⟩
        · intro x hx
          exact (List.not_mem_nil hx).elim
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl
          · exact hne (f 5)
          · rw [h]
            exact hne (f 6)
      · right
        refine ⟨f 5, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          subst hx
          rfl
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          subst hx
          exact Ne.symm h

end PaperFour.CoverageC6

#print axioms PaperFour.CoverageC6.coverage_c6
