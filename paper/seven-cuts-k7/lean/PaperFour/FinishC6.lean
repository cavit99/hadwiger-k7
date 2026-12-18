import PaperFour

namespace PaperFour.FinishC6
open C21 C21.Graph Finset
open scoped Classical
theorem finish_c6 : (let q := ((4,6) : Fin 7 × Fin 7); q ∈ ([(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ (2 : Fin 7) ∈ ([2,3,4] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([2,3,4,5,6] : List (Fin 7)) ∧ (2 : Fin 7) ≠ 6 ∧ ∀ e ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 2 ∧ e.2 ∈ ([2,3,4] : List (Fin 7))) ∨ (e.2 = 2 ∧ e.1 ∈ ([2,3,4] : List (Fin 7)))) ∨ ((e.1 = 6 ∧ e.2 ∈ ([2,3,4,5,6] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([2,3,4,5,6] : List (Fin 7)))) ∨ ((e.1 = 2 ∧ e.2 ∈ ([6] : List (Fin 7))) ∨ (e.2 = 2 ∧ e.1 ∈ ([6] : List (Fin 7))))) ∧
    (let q := ((5,6) : Fin 7 × Fin 7); q ∈ ([(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ (5 : Fin 7) ∈ ([2,3,4,5] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([2,3,4,6] : List (Fin 7)) ∧ (5 : Fin 7) ≠ 6 ∧ ∀ e ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 5 ∧ e.2 ∈ ([2,3,4,5] : List (Fin 7))) ∨ (e.2 = 5 ∧ e.1 ∈ ([2,3,4,5] : List (Fin 7)))) ∨ ((e.1 = 6 ∧ e.2 ∈ ([2,3,4,6] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([2,3,4,6] : List (Fin 7)))) ∨ ((e.1 = 5 ∧ e.2 ∈ ([6] : List (Fin 7))) ∨ (e.2 = 5 ∧ e.1 ∈ ([6] : List (Fin 7))))) := by
  constructor
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro e he h
    simp only [List.mem_cons, List.mem_nil_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
    · exact absurd (⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩) h
    · exact absurd (⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩) h
    · exact absurd (⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩) h
    · exact Or.inl (Or.inl (⟨rfl, by decide +kernel⟩))
    · exact absurd (⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩) h
    · exact Or.inr (Or.inl (Or.inr (⟨rfl, by decide +kernel⟩)))
    · exact Or.inr (Or.inl (Or.inr (⟨rfl, by decide +kernel⟩)))
    · exact Or.inr (Or.inl (Or.inr (⟨rfl, by decide +kernel⟩)))
    · cases he
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro e he h
    simp only [List.mem_cons, List.mem_nil_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
    · exact absurd (⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩) h
    · exact absurd (⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩) h
    · exact absurd (⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩) h
    · exact absurd (⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩) h
    · exact Or.inl (Or.inr (⟨rfl, by decide +kernel⟩))
    · exact Or.inr (Or.inl (Or.inr (⟨rfl, by decide +kernel⟩)))
    · exact Or.inr (Or.inl (Or.inr (⟨rfl, by decide +kernel⟩)))
    · exact Or.inr (Or.inr (Or.inl (⟨rfl, by decide +kernel⟩)))
    · cases he

end PaperFour.FinishC6

#print axioms PaperFour.FinishC6.finish_c6
