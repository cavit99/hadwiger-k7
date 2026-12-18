import PaperFour

namespace PaperFour.FinishC1
open C21 C21.Graph Finset
open scoped Classical
theorem finish_c1 : (let q := ((2,6) : Fin 7 × Fin 7); q ∈ ([(1,2),(1,3),(2,6),(3,6)] : List (Fin 7 × Fin 7)) ∧ (1 : Fin 7) ∈ ([1,2,4] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([1,2,4,3,5,6] : List (Fin 7)) ∧ (1 : Fin 7) ≠ 6 ∧ ∀ e ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 1 ∧ e.2 ∈ ([1,2,4] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([1,2,4] : List (Fin 7)))) ∨ ((e.1 = 6 ∧ e.2 ∈ ([1,2,4,3,5,6] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([1,2,4,3,5,6] : List (Fin 7)))) ∨ ((e.1 = 1 ∧ e.2 ∈ ([6] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([6] : List (Fin 7))))) ∧
    (let q := ((3,6) : Fin 7 × Fin 7); q ∈ ([(1,2),(1,3),(2,6),(3,6)] : List (Fin 7 × Fin 7)) ∧ (3 : Fin 7) ∈ ([1,2,4,3] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([1,2,4,5,6] : List (Fin 7)) ∧ (3 : Fin 7) ≠ 6 ∧ ∀ e ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 3 ∧ e.2 ∈ ([1,2,4,3] : List (Fin 7))) ∨ (e.2 = 3 ∧ e.1 ∈ ([1,2,4,3] : List (Fin 7)))) ∨ ((e.1 = 6 ∧ e.2 ∈ ([1,2,4,5,6] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([1,2,4,5,6] : List (Fin 7)))) ∨ ((e.1 = 3 ∧ e.2 ∈ ([6] : List (Fin 7))) ∨ (e.2 = 3 ∧ e.1 ∈ ([6] : List (Fin 7))))) ∧
    (let q := ((1,3) : Fin 7 × Fin 7); q ∈ ([(1,2),(1,3),(2,6),(3,6)] : List (Fin 7 × Fin 7)) ∧ (1 : Fin 7) ∈ ([1,2,4,5] : List (Fin 7)) ∧ (3 : Fin 7) ∈ ([1,2,4,3,6] : List (Fin 7)) ∧ (1 : Fin 7) ≠ 3 ∧ ∀ e ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 1 ∧ e.2 ∈ ([1,2,4,5] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([1,2,4,5] : List (Fin 7)))) ∨ ((e.1 = 3 ∧ e.2 ∈ ([1,2,4,3,6] : List (Fin 7))) ∨ (e.2 = 3 ∧ e.1 ∈ ([1,2,4,3,6] : List (Fin 7)))) ∨ ((e.1 = 1 ∧ e.2 ∈ ([3] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([3] : List (Fin 7))))) ∧
    (let q := ((1,2) : Fin 7 × Fin 7); q ∈ ([(1,2),(1,3),(2,6),(3,6)] : List (Fin 7 × Fin 7)) ∧ (1 : Fin 7) ∈ ([1,2,4,3,5] : List (Fin 7)) ∧ (2 : Fin 7) ∈ ([1,2,4,6] : List (Fin 7)) ∧ (1 : Fin 7) ≠ 2 ∧ ∀ e ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 1 ∧ e.2 ∈ ([1,2,4,3,5] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([1,2,4,3,5] : List (Fin 7)))) ∨ ((e.1 = 2 ∧ e.2 ∈ ([1,2,4,6] : List (Fin 7))) ∨ (e.2 = 2 ∧ e.1 ∈ ([1,2,4,6] : List (Fin 7)))) ∨ ((e.1 = 1 ∧ e.2 ∈ ([2] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([2] : List (Fin 7))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    decide +kernel
    decide +kernel
    decide +kernel
    decide +kernel
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end PaperFour.FinishC1

#print axioms PaperFour.FinishC1.finish_c1
