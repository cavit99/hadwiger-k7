import PaperFour

namespace PaperFour.FinishC4
open C21 C21.Graph Finset
open scoped Classical
theorem finish_c4_q14_atoms :
    ((1, 4) : Fin 7 × Fin 7) ∈ ([(1, 3), (1, 4)] : List (Fin 7 × Fin 7)) ∧
      (1 : Fin 7) ∈ ([1, 3, 5] : List (Fin 7)) ∧
        (4 : Fin 7) ∈ ([1, 3, 5, 4, 6] : List (Fin 7)) ∧
          (1 : Fin 7) ≠ 4 := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  decide
theorem finish_c4_q14_edges :
    (let q := ((1, 4) : Fin 7 × Fin 7)
      ∀ e ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
          List (Fin 7 × Fin 7)),
        ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) →
          ((e.1 = 1 ∧ e.2 ∈ ([1, 3, 5] : List (Fin 7))) ∨
              (e.2 = 1 ∧ e.1 ∈ ([1, 3, 5] : List (Fin 7)))) ∨
            ((e.1 = 4 ∧ e.2 ∈ ([1, 3, 5, 4, 6] : List (Fin 7))) ∨
                (e.2 = 4 ∧ e.1 ∈ ([1, 3, 5, 4, 6] : List (Fin 7)))) ∨
              ((e.1 = 1 ∧ e.2 ∈ ([4] : List (Fin 7))) ∨
                (e.2 = 1 ∧ e.1 ∈ ([4] : List (Fin 7))))) := by
  dsimp only
  simp only [List.forall_mem_cons]
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine ⟨?_, ?_⟩
    · decide +kernel
    · intro x hx
      cases hx
theorem finish_c4_q13_atoms :
    ((1, 3) : Fin 7 × Fin 7) ∈ ([(1, 3), (1, 4)] : List (Fin 7 × Fin 7)) ∧
      (1 : Fin 7) ∈ ([1, 3, 5, 4] : List (Fin 7)) ∧
        (3 : Fin 7) ∈ ([1, 3, 5, 6] : List (Fin 7)) ∧
          (1 : Fin 7) ≠ 3 := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  · decide
theorem finish_c4_q13_edges :
    (let q := ((1, 3) : Fin 7 × Fin 7)
      ∀ e ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
          List (Fin 7 × Fin 7)),
        ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) →
          ((e.1 = 1 ∧ e.2 ∈ ([1, 3, 5, 4] : List (Fin 7))) ∨
              (e.2 = 1 ∧ e.1 ∈ ([1, 3, 5, 4] : List (Fin 7)))) ∨
            ((e.1 = 3 ∧ e.2 ∈ ([1, 3, 5, 6] : List (Fin 7))) ∨
                (e.2 = 3 ∧ e.1 ∈ ([1, 3, 5, 6] : List (Fin 7)))) ∨
              ((e.1 = 1 ∧ e.2 ∈ ([3] : List (Fin 7))) ∨
                (e.2 = 1 ∧ e.1 ∈ ([3] : List (Fin 7))))) := by
  dsimp
  intro e he h
  simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at he
  rcases he with he | he | he | he | he | he | he | he | he
  · subst he
    exact False.elim (h ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  · subst he
    exact False.elim (h ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  · subst he
    exact Or.inl (Or.inl ⟨rfl, by decide +kernel⟩)
  · subst he
    exact Or.inl (Or.inl ⟨rfl, by decide +kernel⟩)
  · subst he
    exact Or.inl (Or.inl ⟨rfl, by decide +kernel⟩)
  · subst he
    exact False.elim (h ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  · subst he
    exact Or.inr (Or.inl (Or.inl ⟨rfl, by decide +kernel⟩))
  · subst he
    exact False.elim (h ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  · subst he
    exact False.elim (h ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
theorem finish_c4 : (let q := ((1,4) : Fin 7 × Fin 7); q ∈ ([(1,3),(1,4)] : List (Fin 7 × Fin 7)) ∧ (1 : Fin 7) ∈ ([1,3,5] : List (Fin 7)) ∧ (4 : Fin 7) ∈ ([1,3,5,4,6] : List (Fin 7)) ∧ (1 : Fin 7) ≠ 4 ∧ ∀ e ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 1 ∧ e.2 ∈ ([1,3,5] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([1,3,5] : List (Fin 7)))) ∨ ((e.1 = 4 ∧ e.2 ∈ ([1,3,5,4,6] : List (Fin 7))) ∨ (e.2 = 4 ∧ e.1 ∈ ([1,3,5,4,6] : List (Fin 7)))) ∨ ((e.1 = 1 ∧ e.2 ∈ ([4] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([4] : List (Fin 7))))) ∧
    (let q := ((1,3) : Fin 7 × Fin 7); q ∈ ([(1,3),(1,4)] : List (Fin 7 × Fin 7)) ∧ (1 : Fin 7) ∈ ([1,3,5,4] : List (Fin 7)) ∧ (3 : Fin 7) ∈ ([1,3,5,6] : List (Fin 7)) ∧ (1 : Fin 7) ≠ 3 ∧ ∀ e ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((e.1 = 1 ∧ e.2 ∈ ([1,3,5,4] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([1,3,5,4] : List (Fin 7)))) ∨ ((e.1 = 3 ∧ e.2 ∈ ([1,3,5,6] : List (Fin 7))) ∨ (e.2 = 3 ∧ e.1 ∈ ([1,3,5,6] : List (Fin 7)))) ∨ ((e.1 = 1 ∧ e.2 ∈ ([3] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([3] : List (Fin 7))))) := by
  constructor
  · rcases finish_c4_q14_atoms with ⟨hq, h1, h4, hne⟩
    exact ⟨hq, h1, h4, hne, finish_c4_q14_edges⟩
  · rcases finish_c4_q13_atoms with ⟨hq, h1, h3, hne⟩
    exact ⟨hq, h1, h3, hne, finish_c4_q13_edges⟩

end PaperFour.FinishC4

#print axioms PaperFour.FinishC4.finish_c4
