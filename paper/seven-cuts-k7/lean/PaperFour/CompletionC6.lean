import PaperFour

namespace PaperFour.CompletionC6
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c6 : ∀ q ∈ ([(4,6),(5,6)] : List (Fin 7 × Fin 7)), q ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ ∀ e ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ∃ p ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) ∧ (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · constructor
    · decide
    · intro e he _
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(2, 5), by decide, by decide, by decide⟩
      · exact ⟨(0, 2), by decide, by decide, by decide⟩
      · exact ⟨(1, 3), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩
  · constructor
    · decide
    · intro e he _
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(2, 4), by decide, by decide, by decide⟩
      · exact ⟨(0, 2), by decide, by decide, by decide⟩
      · exact ⟨(1, 3), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide, by decide⟩

end PaperFour.CompletionC6

#print axioms PaperFour.CompletionC6.completion_c6
