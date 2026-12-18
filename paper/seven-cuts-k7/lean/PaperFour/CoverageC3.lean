import PaperFour

namespace PaperFour.CoverageC3
open C21 C21.Graph Finset
open scoped Classical
theorem coverage_c3 : let E := ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∃ e ∈ E, e.1 ∉ ([1,3,4] : List (Fin 7)) ∧ e.2 ∉ ([1,3,4] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([1,3,4] : List (Fin 7)) ∧ p.2 ∉ ([1,3,4] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ (∃ e ∈ E, e.1 ∉ ([2,3,6] : List (Fin 7)) ∧ e.2 ∉ ([2,3,6] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([2,3,6] : List (Fin 7)) ∧ p.2 ∉ ([2,3,6] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ f : Fin 7 → Bool, ((∃ c : Bool, (∀ x ∈ ([5,6] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([6] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([5] : List (Fin 7)), f x ≠ c))) ∧ ((∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([4,5] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([4] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([5] : List (Fin 7)), f x ≠ c))) := by
  intro E
  constructor
  · refine ⟨(0, 5), ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · refine ⟨(2, 6), ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · decide
  constructor
  · refine ⟨(0, 4), ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · refine ⟨(1, 5), ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · decide
  · intro f
    constructor
    · by_cases h : f 5 = f 6
      · left
        refine ⟨f 5, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with hx | hx
          · rw [hx]
          · rw [hx, h]
        · intro x hx
          exact absurd hx List.not_mem_nil
      · right
        refine ⟨f 6, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rw [hx]
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rw [hx]
          exact h
    · by_cases h : f 5 = f 4
      · left
        refine ⟨Bool.not (f 4), ?_, ?_⟩
        · intro x hx
          exact absurd hx List.not_mem_nil
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with hx | hx
          · rw [hx]
            cases f 4 <;> decide
          · rw [hx, h]
            cases f 4 <;> decide
      · right
        refine ⟨f 4, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rw [hx]
        · intro x hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rw [hx]
          exact h

end PaperFour.CoverageC3

#print axioms PaperFour.CoverageC3.coverage_c3
