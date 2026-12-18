import PaperFour

namespace PaperFour.ForceC2
open C21 C21.Graph Finset
open scoped Classical
theorem force_c2 : (let q := ((0,5) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([0,3,4,5] : List (Fin 7)) ∧ q.2 ∈ ([0,3,4,5] : List (Fin 7)) ∧ (1 : Fin 7) ∈ ([0,3,4,1] : List (Fin 7)) ∧ q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ ∀ e ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 1 ∧ e.2 ∈ ([0,3,4,1] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([0,3,4,1] : List (Fin 7))))) → (∃ p ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 1 ∧ p.2 ∈ ([0,3,4,1] : List (Fin 7))) ∨ (p.2 = 1 ∧ p.1 ∈ ([0,3,4,1] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
    (let q := ((0,4) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([0,3,4] : List (Fin 7)) ∧ q.2 ∈ ([0,3,4] : List (Fin 7)) ∧ (1 : Fin 7) ∈ ([0,3,4,1,5] : List (Fin 7)) ∧ q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ ∀ e ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 1 ∧ e.2 ∈ ([0,3,4,1,5] : List (Fin 7))) ∨ (e.2 = 1 ∧ e.1 ∈ ([0,3,4,1,5] : List (Fin 7))))) → (∃ p ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 1 ∧ p.2 ∈ ([0,3,4,1,5] : List (Fin 7))) ∨ (p.2 = 1 ∧ p.1 ∈ ([0,3,4,1,5] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  constructor
  · dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro hpre; exact False.elim (hpre.1.1 rfl)
      · intro hpre; exact False.elim (hpre.1.1 rfl)
      · intro hpre; exact False.elim (hpre.1.1 rfl)
      · intro hpre; exact False.elim (hpre.2 (Or.inl ⟨rfl, by decide +kernel⟩))
      · intro hpre; exact False.elim (hpre.2 (Or.inl ⟨rfl, by decide +kernel⟩))
      · intro hpre; exact False.elim (hpre.1.2.2.2 rfl)
      · intro _
        refine And.intro ?_ ?_
        · exact Exists.intro ((1, 3) : Fin 7 × Fin 7) (And.intro (by decide +kernel) (by decide +kernel))
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide +kernel
      · intro _
        refine And.intro ?_ ?_
        · exact Exists.intro ((1, 4) : Fin 7 × Fin 7) (And.intro (by decide +kernel) (by decide +kernel))
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide +kernel
      · intro _
        refine And.intro ?_ ?_
        · exact Exists.intro ((1, 3) : Fin 7 × Fin 7) (And.intro (by decide +kernel) (by decide +kernel))
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide +kernel
      · intro hpre; exact False.elim (hpre.1.2.1 rfl)
  · dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro hpre; exact False.elim (hpre.1.1 rfl)
      · intro hpre; exact False.elim (hpre.1.1 rfl)
      · intro hpre; exact False.elim (hpre.1.1 rfl)
      · intro hpre; exact False.elim (hpre.2 (Or.inl ⟨rfl, by decide +kernel⟩))
      · intro hpre; exact False.elim (hpre.1.2.2.2 rfl)
      · intro hpre; exact False.elim (hpre.2 (Or.inl ⟨rfl, by decide +kernel⟩))
      · intro _
        refine And.intro ?_ ?_
        · exact Exists.intro ((1, 3) : Fin 7 × Fin 7) (And.intro (by decide +kernel) (by decide +kernel))
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide +kernel
      · intro _
        refine And.intro ?_ ?_
        · exact Exists.intro ((1, 5) : Fin 7 × Fin 7) (And.intro (by decide +kernel) (by decide +kernel))
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide +kernel
      · intro hpre; exact False.elim (hpre.1.2.1 rfl)
      · intro _
        refine And.intro ?_ ?_
        · exact Exists.intro ((1, 3) : Fin 7 × Fin 7) (And.intro (by decide +kernel) (by decide +kernel))
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide +kernel

end PaperFour.ForceC2

#print axioms PaperFour.ForceC2.force_c2
