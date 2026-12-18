import PaperFour

namespace PaperFour.CompletionC3
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c3 : ∀ q ∈ ([(2,6)] : List (Fin 7 × Fin 7)), q ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ ∀ e ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ∃ p ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) ∧ (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  intro q hq
  have hq' : q = (2, 6) := List.mem_singleton.mp hq
  subst hq'
  refine ⟨by decide, ?_⟩
  intro e he hdis
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1, 3), by decide⟩
  · exact ⟨(1, 3), by decide⟩
  · exact ⟨(0, 4), by decide⟩
  · exact ⟨(0, 5), by decide⟩
  · exact ⟨(0, 4), by decide⟩
  · exact absurd rfl hdis.1
  · exact absurd rfl hdis.2.2.2
  · exact absurd rfl hdis.2.2.2
  · exact absurd rfl hdis.2.2.2

end PaperFour.CompletionC3

#print axioms PaperFour.CompletionC3.completion_c3
