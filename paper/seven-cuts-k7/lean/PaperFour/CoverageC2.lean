import PaperFour

namespace PaperFour.CoverageC2
open C21 C21.Graph Finset
open scoped Classical
theorem coverage_c2_match_034 :
    ∃ e ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),
      e.1 ∉ ([0,3,4] : List (Fin 7)) ∧ e.2 ∉ ([0,3,4] : List (Fin 7)) ∧
      ∃ p ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),
        p.1 ∉ ([0,3,4] : List (Fin 7)) ∧ p.2 ∉ ([0,3,4] : List (Fin 7)) ∧
        (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) := by
  decide

theorem coverage_c2_match_045 :
    ∃ e ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),
      e.1 ∉ ([0,4,5] : List (Fin 7)) ∧ e.2 ∉ ([0,4,5] : List (Fin 7)) ∧
      ∃ p ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),
        p.1 ∉ ([0,4,5] : List (Fin 7)) ∧ p.2 ∉ ([0,4,5] : List (Fin 7)) ∧
        (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) := by
  decide
theorem coverage_c2_ne_not (b : Bool) : b ≠ Bool.not b := by
  cases b with
  | false => exact Bool.false_ne_true
  | true => exact Bool.false_ne_true.symm
theorem coverage_c2 : let E := ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∃ e ∈ E, e.1 ∉ ([0,3,4] : List (Fin 7)) ∧ e.2 ∉ ([0,3,4] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([0,3,4] : List (Fin 7)) ∧ p.2 ∉ ([0,3,4] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ (∃ e ∈ E, e.1 ∉ ([0,4,5] : List (Fin 7)) ∧ e.2 ∉ ([0,4,5] : List (Fin 7)) ∧ ∃ p ∈ E, p.1 ∉ ([0,4,5] : List (Fin 7)) ∧ p.2 ∉ ([0,4,5] : List (Fin 7)) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ f : Fin 7 → Bool, ((∃ c : Bool, (∀ x ∈ ([5] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([1] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([1,5] : List (Fin 7)), f x ≠ c))) ∧ ((∃ c : Bool, (∀ x ∈ ([] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([2,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([1] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([3,6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([1,3] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([6] : List (Fin 7)), f x ≠ c)) ∨
      (∃ c : Bool, (∀ x ∈ ([2] : List (Fin 7)), f x = c) ∧ (∀ x ∈ ([1,6] : List (Fin 7)), f x ≠ c))) := by
  refine ⟨coverage_c2_match_034, coverage_c2_match_045, ?_⟩
  intro f
  constructor
  · by_cases h : f 1 = f 5
    · refine Or.inr ⟨Bool.not (f 1), ?_, ?_⟩
      · intro x hx
        cases hx
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil] at hx
        rcases hx with rfl | rfl | hx
        · exact coverage_c2_ne_not (f 1)
        · rw [← h]
          exact coverage_c2_ne_not (f 1)
        · cases hx
    · refine Or.inl ⟨f 5, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil] at hx
        rcases hx with rfl | hx
        · rfl
        · cases hx
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil] at hx
        rcases hx with rfl | hx
        · exact h
        · cases hx
  · by_cases h26 : f 2 = f 6
    · refine Or.inl ⟨Bool.not (f 2), ?_, ?_⟩
      · intro x hx
        cases hx
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil] at hx
        rcases hx with rfl | rfl | hx
        · exact coverage_c2_ne_not (f 2)
        · rw [← h26]
          exact coverage_c2_ne_not (f 2)
        · cases hx
    · by_cases h12 : f 1 = f 2
      · have h61 : f 6 ≠ f 1 := by
          intro heq
          exact h26 (h12.symm.trans heq.symm)
        by_cases h13 : f 3 = f 1
        · refine Or.inr (Or.inr (Or.inl ⟨f 1, ?_, ?_⟩))
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | rfl | hx
            · rfl
            · exact h13
            · cases hx
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · exact h61
            · cases hx
        · refine Or.inr (Or.inl ⟨f 1, ?_, ?_⟩)
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | hx
            · rfl
            · cases hx
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil] at hx
            rcases hx with rfl | rfl | hx
            · exact h13
            · exact h61
            · cases hx
      · refine Or.inr (Or.inr (Or.inr ⟨f 2, ?_, ?_⟩))
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil] at hx
          rcases hx with rfl | hx
          · rfl
          · cases hx
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil] at hx
          rcases hx with rfl | rfl | hx
          · exact h12
          · exact Ne.symm h26
          · cases hx

end PaperFour.CoverageC2

#print axioms PaperFour.CoverageC2.coverage_c2
