import PaperFour

namespace PaperFour.CompletionC5
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c5 : ∀ q ∈ ([(2,6)] : List (Fin 7 × Fin 7)), q ∈ ([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ ∀ e ∈ ([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ∃ p ∈ ([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) ∧ (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  constructor
  · decide
  · intro e he hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(1, 4), by decide, by decide, by decide⟩
    · exact ⟨(1, 4), by decide, by decide, by decide⟩
    · exact ⟨(0, 3), by decide, by decide, by decide⟩
    · exact ⟨(0, 3), by decide, by decide, by decide⟩
    · exact absurd rfl hd.1
    · exact absurd rfl hd.2.2.2
    · exact absurd rfl hd.2.2.2
    · exact absurd rfl hd.2.2.2

end PaperFour.CompletionC5

#print axioms PaperFour.CompletionC5.completion_c5
