import PaperFour

namespace PaperFour.CompletionC4
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c4 : ∀ q ∈ ([(1,3),(1,4)] : List (Fin 7 × Fin 7)), q ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ ∀ e ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ∃ p ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) ∧ (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff] at hq
  rcases hq with rfl | rfl | hq
  · constructor
    · decide
    · intro e he hdisj
      simp only [List.mem_cons, List.mem_nil_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
      · exact ⟨(5, 6), by decide, by decide, by decide⟩
      · exact ⟨(2, 6), by decide, by decide, by decide⟩
      · exact (hdisj.1 rfl).elim
      · exact (hdisj.1 rfl).elim
      · exact (hdisj.1 rfl).elim
      · exact ⟨(0, 5), by decide, by decide, by decide⟩
      · exact (hdisj.2.1 rfl).elim
      · exact ⟨(0, 5), by decide, by decide, by decide⟩
      · exact ⟨(0, 2), by decide, by decide, by decide⟩
      · exact hf.elim
  · constructor
    · decide
    · intro e he hdisj
      simp only [List.mem_cons, List.mem_nil_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
      · exact ⟨(5, 6), by decide, by decide, by decide⟩
      · exact ⟨(2, 6), by decide, by decide, by decide⟩
      · exact (hdisj.1 rfl).elim
      · exact (hdisj.1 rfl).elim
      · exact (hdisj.1 rfl).elim
      · exact ⟨(0, 5), by decide, by decide, by decide⟩
      · exact ⟨(0, 2), by decide, by decide, by decide⟩
      · exact (hdisj.2.1 rfl).elim
      · exact ⟨(0, 2), by decide, by decide, by decide⟩
      · exact hf.elim
  · exact hq.elim

end PaperFour.CompletionC4

#print axioms PaperFour.CompletionC4.completion_c4
