import PaperFour

namespace PaperFour.CompletionC10
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c10 : let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); (∀ q ∈ ([(0,2),(0,3),(0,4)] : List (Fin 7 × Fin 7)), q ∈ E ∧ ∀ e ∈ E, (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → (∃ p ∈ E, (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2))) ∧ (∀ q ∈ E, ∀ e ∈ E, (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → (∃ p ∈ E, (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2))) := by
  intro E
  have hmain : ∀ q ∈ E, ∀ e ∈ E, (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → (∃ p ∈ E, (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
    intro q hq e he hdis
    have hq' : q ∈ ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)) := hq
    have he' : e ∈ ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)) := he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq' he'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rcases hdis with ⟨h1, h2, h3, h4⟩
    <;> first
      | exact False.elim (h1 rfl)
      | exact False.elim (h2 rfl)
      | exact False.elim (h3 rfl)
      | exact False.elim (h4 rfl)
      | exact ⟨(0,2), by repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_))), by decide, by decide⟩
      | exact ⟨(0,3), by repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_))), by decide, by decide⟩
      | exact ⟨(0,4), by repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_))), by decide, by decide⟩
      | exact ⟨(1,5), by repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_))), by decide, by decide⟩
      | exact ⟨(3,5), by repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_))), by decide, by decide⟩
      | exact ⟨(4,5), by repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_))), by decide, by decide⟩
      | exact ⟨(1,6), by repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_))), by decide, by decide⟩
      | exact ⟨(2,6), by repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_))), by decide, by decide⟩
      | exact ⟨(4,6), by repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_))), by decide, by decide⟩
  refine ⟨?_, hmain⟩
  intro q hq
  have hqE : q ∈ E := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    <;> repeat (first | exact (List.mem_cons.mpr (Or.inl rfl)) | refine (List.mem_cons.mpr (Or.inr ?_)))
  exact ⟨hqE, hmain q hqE⟩

end PaperFour.CompletionC10

#print axioms PaperFour.CompletionC10.completion_c10
