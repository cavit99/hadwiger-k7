import PaperFour

namespace PaperFour.FinishC3
open C21 C21.Graph Finset
open scoped Classical
theorem finish_c3 : (let q := ((2,6) : Fin 7 × Fin 7); q ∈ ([(2,6)] : List (Fin 7 × Fin 7)) ∧ (2 : Fin 7) ∈ ([2,3,6] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([2,3,6,4,5] : List (Fin 7)) ∧ (2 : Fin 7) ≠ 6 ∧ ∀ e ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 2 ∧ e.2 ∈ ([2,3,6] : List (Fin 7))) ∨ (e.2 = 2 ∧ e.1 ∈ ([2,3,6] : List (Fin 7)))) ∨ ((e.1 = 6 ∧ e.2 ∈ ([2,3,6,4,5] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([2,3,6,4,5] : List (Fin 7)))) ∨ ((e.1 = 2 ∧ e.2 ∈ ([6] : List (Fin 7))) ∨ (e.2 = 2 ∧ e.1 ∈ ([6] : List (Fin 7))))) ∧
    (let q := ((2,6) : Fin 7 × Fin 7); q ∈ ([(2,6)] : List (Fin 7 × Fin 7)) ∧ (4 : Fin 7) ∈ ([2,3,6,4] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([2,3,6,5] : List (Fin 7)) ∧ (4 : Fin 7) ≠ 6 ∧ ∀ e ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 4 ∧ e.2 ∈ ([2,3,6,4] : List (Fin 7))) ∨ (e.2 = 4 ∧ e.1 ∈ ([2,3,6,4] : List (Fin 7)))) ∨ ((e.1 = 6 ∧ e.2 ∈ ([2,3,6,5] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([2,3,6,5] : List (Fin 7)))) ∨ ((e.1 = 4 ∧ e.2 ∈ ([6] : List (Fin 7))) ∨ (e.2 = 4 ∧ e.1 ∈ ([6] : List (Fin 7))))) := by
  constructor
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel

end PaperFour.FinishC3

#print axioms PaperFour.FinishC3.finish_c3
