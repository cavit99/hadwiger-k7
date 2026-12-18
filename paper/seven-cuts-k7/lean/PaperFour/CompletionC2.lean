import PaperFour

namespace PaperFour.CompletionC2
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c2 : ∀ q ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)), q ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ ∀ e ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ∃ p ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) ∧ (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | hq
  all_goals try cases hq
  all_goals refine ⟨by decide, ?_⟩
  all_goals intro e he hdis
  all_goals simp only [List.mem_cons] at he
  all_goals rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
  all_goals try cases he
  all_goals first
    | exact absurd hdis (by decide)
    | exact ⟨(0, 2), by decide⟩
    | exact ⟨(0, 4), by decide⟩
    | exact ⟨(0, 5), by decide⟩
    | exact ⟨(1, 3), by decide⟩
    | exact ⟨(1, 4), by decide⟩
    | exact ⟨(1, 5), by decide⟩
    | exact ⟨(2, 6), by decide⟩
    | exact ⟨(3, 6), by decide⟩
    | exact ⟨(4, 6), by decide⟩
    | exact ⟨(5, 6), by decide⟩

end PaperFour.CompletionC2

#print axioms PaperFour.CompletionC2.completion_c2
