import PaperFour

namespace PaperFour.ForceC3
open C21 C21.Graph Finset
open scoped Classical
theorem force_c3 : (let q := ((5,6) : Fin 7 × Fin 7); q ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,3,4,5,6] : List (Fin 7)) ∧ q.2 ∈ ([1,3,4,5,6] : List (Fin 7)) ∧ (1 : Fin 7) ∈ ([1,3,4] : List (Fin 7)) ∧ q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ ∀ e ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 1 ∧ e.2 ∈ ([1,3,4] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([1,3,4] : List (Fin 7))))) → (∃ p ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 1 ∧ p.2 ∈ ([1,3,4] : List (Fin 7))) ∨ (p.2 = 1 ∧ p.1 ∈ ([1,3,4] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
    (let q := ((4,6) : Fin 7 × Fin 7); q ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,3,4,6] : List (Fin 7)) ∧ q.2 ∈ ([1,3,4,6] : List (Fin 7)) ∧ (1 : Fin 7) ∈ ([1,3,4,5] : List (Fin 7)) ∧ q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ ∀ e ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 1 ∧ e.2 ∈ ([1,3,4,5] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([1,3,4,5] : List (Fin 7))))) → (∃ p ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 1 ∧ p.2 ∈ ([1,3,4,5] : List (Fin 7))) ∨ (p.2 = 1 ∧ p.1 ∈ ([1,3,4,5] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  constructor
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
      · intro _
        refine And.intro ?_ ?_
        · refine Exists.intro ((1, 3) : Fin 7 × Fin 7) ?_
          refine And.intro (List.Mem.tail (0, 4) (List.Mem.tail (0, 5) (List.Mem.head _))) (And.intro ?_ ?_)
          · refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
            all_goals decide +kernel
          · refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
            all_goals decide +kernel
        · intro p hp hcond
          simp only [List.mem_cons, List.mem_nil_iff] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
          all_goals first | decide +kernel | exact absurd hcond (by decide +kernel) | cases hp
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · cases he
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
      · intro h
        exact absurd h (by decide +kernel)
      · intro _
        refine And.intro ?_ ?_
        · refine Exists.intro ((1, 3) : Fin 7 × Fin 7) ?_
          refine And.intro (List.Mem.tail (0, 4) (List.Mem.tail (0, 5) (List.Mem.head _))) (And.intro ?_ ?_)
          · refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
            all_goals decide +kernel
          · refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
            all_goals decide +kernel
        · intro p hp hcond
          simp only [List.mem_cons, List.mem_nil_iff] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
          all_goals first | decide +kernel | exact absurd hcond (by decide +kernel) | cases hp
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · intro h
        exact absurd h (by decide +kernel)
      · cases he

end PaperFour.ForceC3

#print axioms PaperFour.ForceC3.force_c3
