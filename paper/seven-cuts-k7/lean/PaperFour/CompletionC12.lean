import PaperFour

namespace PaperFour.CompletionC12
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c12 : let E := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ q ∈ ([(0,3)] : List (Fin 7 × Fin 7)), q ∈ E ∧ ∀ e ∈ E, (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → (∃ p ∈ E, (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2))) ∧ (∀ q ∈ E, ∀ e ∈ E, (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → (¬ (∃ p ∈ E, (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ↔ ((q ∈ ([(0,2),(4,6)] : List (Fin 7 × Fin 7)) ∧ e ∈ ([(0,2),(4,6)] : List (Fin 7 × Fin 7))) ∨ (q ∈ ([(1,2),(3,6)] : List (Fin 7 × Fin 7)) ∧ e ∈ ([(1,2),(3,6)] : List (Fin 7 × Fin 7)))))) := by
  dsimp only
  have mem_nil_false : ∀ x : Fin 7 × Fin 7, x ∈ ([] : List (Fin 7 × Fin 7)) ↔ False := by
    intro x
    constructor <;> intro h <;> cases h
  constructor
  · intro q hq
    simp only [List.mem_cons, mem_nil_false, or_false, false_or] at hq
    subst hq
    constructor
    · decide +kernel
    · intro e he hdisj
      simp only [List.mem_cons, mem_nil_false, or_false, false_or] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (refine ⟨(0, 2), ?_⟩; decide +kernel)
        | (refine ⟨(0, 3), ?_⟩; decide +kernel)
        | (refine ⟨(1, 2), ?_⟩; decide +kernel)
        | (refine ⟨(1, 4), ?_⟩; decide +kernel)
        | (refine ⟨(2, 5), ?_⟩; decide +kernel)
        | (refine ⟨(3, 6), ?_⟩; decide +kernel)
        | (refine ⟨(4, 6), ?_⟩; decide +kernel)
        | (refine ⟨(5, 6), ?_⟩; decide +kernel)
        | (exfalso; exact absurd hdisj (by decide +kernel))
  · intro q hq e he hdisj
    simp only [List.mem_cons, mem_nil_false, or_false, false_or] at hq he
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; exact absurd hdisj (by decide +kernel))
        | apply Iff.intro
            (by
              intro hnex
              first
                | decide +kernel
                | (exfalso; refine hnex ⟨(0, 2), ?_⟩; decide +kernel)
                | (exfalso; refine hnex ⟨(0, 3), ?_⟩; decide +kernel)
                | (exfalso; refine hnex ⟨(1, 2), ?_⟩; decide +kernel)
                | (exfalso; refine hnex ⟨(1, 4), ?_⟩; decide +kernel)
                | (exfalso; refine hnex ⟨(2, 5), ?_⟩; decide +kernel)
                | (exfalso; refine hnex ⟨(3, 6), ?_⟩; decide +kernel)
                | (exfalso; refine hnex ⟨(4, 6), ?_⟩; decide +kernel)
                | (exfalso; refine hnex ⟨(5, 6), ?_⟩; decide +kernel))
            (by
              intro hc
              first
                | (exfalso; exact absurd hc (by decide +kernel))
                | (intro hex
                   rcases hex with ⟨p, hpmem, hrest⟩
                   simp only [List.mem_cons, mem_nil_false, or_false, false_or] at hpmem
                   rcases hpmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                   all_goals exact absurd hrest (by decide +kernel)))

end PaperFour.CompletionC12

#print axioms PaperFour.CompletionC12.completion_c12
