import PaperFour

namespace PaperFour.FinishC2
open C21 C21.Graph Finset
open scoped Classical
theorem finish_c2 : (let q := ((0,2) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)) ∧ (0 : Fin 7) ∈ ([0,4,5] : List (Fin 7)) ∧ (2 : Fin 7) ∈ ([0,4,5,2,6] : List (Fin 7)) ∧ (0 : Fin 7) ≠ 2 ∧ ∀ e ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 0 ∧ e.2 ∈ ([0,4,5] : List (Fin 7))) ∨ (e.2 = 0 ∧ e.1 ∈ ([0,4,5] : List (Fin 7)))) ∨ ((e.1 = 2 ∧ e.2 ∈ ([0,4,5,2,6] : List (Fin 7))) ∨ (e.2 = 2 ∧ e.1 ∈ ([0,4,5,2,6] : List (Fin 7)))) ∨ ((e.1 = 0 ∧ e.2 ∈ ([2] : List (Fin 7))) ∨ (e.2 = 0 ∧ e.1 ∈ ([2] : List (Fin 7))))) ∧
    (let q := ((1,3) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)) ∧ (1 : Fin 7) ∈ ([0,4,5,1] : List (Fin 7)) ∧ (3 : Fin 7) ∈ ([0,4,5,3,6] : List (Fin 7)) ∧ (1 : Fin 7) ≠ 3 ∧ ∀ e ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 1 ∧ e.2 ∈ ([0,4,5,1] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([0,4,5,1] : List (Fin 7)))) ∨ ((e.1 = 3 ∧ e.2 ∈ ([0,4,5,3,6] : List (Fin 7))) ∨ (e.2 = 3 ∧ e.1 ∈ ([0,4,5,3,6] : List (Fin 7)))) ∨ ((e.1 = 1 ∧ e.2 ∈ ([3] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([3] : List (Fin 7))))) ∧
    (let q := ((1,4) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)) ∧ (1 : Fin 7) ∈ ([0,4,5,1,3] : List (Fin 7)) ∧ (4 : Fin 7) ∈ ([0,4,5,6] : List (Fin 7)) ∧ (1 : Fin 7) ≠ 4 ∧ ∀ e ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 1 ∧ e.2 ∈ ([0,4,5,1,3] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([0,4,5,1,3] : List (Fin 7)))) ∨ ((e.1 = 4 ∧ e.2 ∈ ([0,4,5,6] : List (Fin 7))) ∨ (e.2 = 4 ∧ e.1 ∈ ([0,4,5,6] : List (Fin 7)))) ∨ ((e.1 = 1 ∧ e.2 ∈ ([4] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([4] : List (Fin 7))))) ∧
    (let q := ((0,4) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)) ∧ (0 : Fin 7) ∈ ([0,4,5,2] : List (Fin 7)) ∧ (4 : Fin 7) ∈ ([0,4,5,1,6] : List (Fin 7)) ∧ (0 : Fin 7) ≠ 4 ∧ ∀ e ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 0 ∧ e.2 ∈ ([0,4,5,2] : List (Fin 7))) ∨ (e.2 = 0 ∧ e.1 ∈ ([0,4,5,2] : List (Fin 7)))) ∨ ((e.1 = 4 ∧ e.2 ∈ ([0,4,5,1,6] : List (Fin 7))) ∨ (e.2 = 4 ∧ e.1 ∈ ([0,4,5,1,6] : List (Fin 7)))) ∨ ((e.1 = 0 ∧ e.2 ∈ ([4] : List (Fin 7))) ∨ (e.2 = 0 ∧ e.1 ∈ ([4] : List (Fin 7))))) := by
  dsimp
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩⟩
  all_goals intro e he
  all_goals simp only [List.mem_cons, List.mem_nil_iff, or_false, false_or] at he
  all_goals rcases he with he | he | he | he | he | he | he | he | he | he
  all_goals subst he
  all_goals decide +kernel

end PaperFour.FinishC2

#print axioms PaperFour.FinishC2.finish_c2
