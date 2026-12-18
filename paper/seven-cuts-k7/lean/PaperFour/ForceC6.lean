import PaperFour

namespace PaperFour.ForceC6
open C21 C21.Graph Finset
open scoped Classical
theorem force_c6 : (let q := ((5,6) : Fin 7 × Fin 7); q ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([0,2,4,5,6] : List (Fin 7)) ∧ q.2 ∈ ([0,2,4,5,6] : List (Fin 7)) ∧ (2 : Fin 7) ∈ ([0,2,4] : List (Fin 7)) ∧ q.1 ≠ 2 ∧ q.2 ≠ 2 ∧ ∀ e ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 2 ∧ e.2 ∈ ([0,2,4] : List (Fin 7))) ∨ (e.2 = 2 ∧ e.1 ∈ ([0,2,4] : List (Fin 7))))) → (∃ p ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 2 ∧ p.2 ∈ ([0,2,4] : List (Fin 7))) ∨ (p.2 = 2 ∧ p.1 ∈ ([0,2,4] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
    (let q := ((4,6) : Fin 7 × Fin 7); q ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([0,2,4,6] : List (Fin 7)) ∧ q.2 ∈ ([0,2,4,6] : List (Fin 7)) ∧ (2 : Fin 7) ∈ ([0,2,4,5] : List (Fin 7)) ∧ q.1 ≠ 2 ∧ q.2 ≠ 2 ∧ ∀ e ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 2 ∧ e.2 ∈ ([0,2,4,5] : List (Fin 7))) ∨ (e.2 = 2 ∧ e.1 ∈ ([0,2,4,5] : List (Fin 7))))) → (∃ p ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 2 ∧ p.2 ∈ ([0,2,4,5] : List (Fin 7))) ∨ (p.2 = 2 ∧ p.1 ∈ ([0,2,4,5] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  constructor
  · dsimp only
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hempty
    · intro h
      constructor
      · refine ⟨((2, 4) : Fin 7 × Fin 7), ?_⟩
        decide +kernel
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hpempty
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · exact hpempty.elim
    · intro h
      constructor
      · refine ⟨((2, 4) : Fin 7 × Fin 7), ?_⟩
        decide +kernel
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hpempty
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · exact hpempty.elim
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · exact hempty.elim
  · dsimp only
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hempty
    · intro h
      constructor
      · refine ⟨((2, 5) : Fin 7 × Fin 7), ?_⟩
        decide +kernel
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hpempty
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · exact hpempty.elim
    · intro h
      constructor
      · refine ⟨((2, 5) : Fin 7 × Fin 7), ?_⟩
        decide +kernel
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hpempty
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · exact hpempty.elim
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · intro h
      refine False.elim (absurd h ?_)
      decide +kernel
    · exact hempty.elim

end PaperFour.ForceC6

#print axioms PaperFour.ForceC6.force_c6
