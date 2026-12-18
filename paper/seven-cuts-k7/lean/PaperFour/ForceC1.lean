import PaperFour

namespace PaperFour.ForceC1
open C21 C21.Graph Finset
open scoped Classical
theorem force_c1_b1 :
    (let q := ((1, 2) : Fin 7 × Fin 7);
      q ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
        List (Fin 7 × Fin 7)) ∧
      q.1 ∈ ([1, 2, 4] : List (Fin 7)) ∧
      q.2 ∈ ([1, 2, 4] : List (Fin 7)) ∧
      (6 : Fin 7) ∈ ([1, 2, 4, 3, 5, 6] : List (Fin 7)) ∧
      q.1 ≠ 6 ∧
      q.2 ≠ 6 ∧
      ∀ e ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
          List (Fin 7 × Fin 7)),
        ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧
            ¬ ((e.1 = 6 ∧ e.2 ∈ ([1, 2, 4, 3, 5, 6] : List (Fin 7))) ∨
              (e.2 = 6 ∧ e.1 ∈ ([1, 2, 4, 3, 5, 6] : List (Fin 7))))) →
          (∃ p ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
              List (Fin 7 × Fin 7)),
            (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
              (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
            ∀ p ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
                List (Fin 7 × Fin 7)),
              ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
                  ¬ ((p.1 = 6 ∧ p.2 ∈ ([1, 2, 4, 3, 5, 6] : List (Fin 7))) ∨
                    (p.2 = 6 ∧ p.1 ∈ ([1, 2, 4, 3, 5, 6] : List (Fin 7))))) →
                ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
    · intro _
      refine ⟨?_, ?_⟩
      · exact ⟨((3, 6) : Fin 7 × Fin 7), by decide⟩
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact False.elim hp
    · intro _
      refine ⟨?_, ?_⟩
      · exact ⟨((3, 6) : Fin 7 × Fin 7), by decide⟩
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact False.elim hp
    · intro h
      exact absurd rfl h.1.1
    · intro h
      exact absurd rfl h.1.1
    · intro h
      exact absurd rfl h.1.1
    · intro h
      exact absurd rfl h.1.1
    · intro h
      exact absurd rfl h.1.2.1
    · intro h
      exact absurd (Or.inr ⟨rfl, by decide⟩) h.2
    · intro h
      exact absurd (Or.inr ⟨rfl, by decide⟩) h.2
    · intro h
      exact absurd (Or.inr ⟨rfl, by decide⟩) h.2
    · exact False.elim he
theorem force_c1_b2 :
    (let q := ((1, 3) : Fin 7 × Fin 7);
      q ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
        List (Fin 7 × Fin 7)) ∧
      q.1 ∈ ([1, 2, 4, 3] : List (Fin 7)) ∧
      q.2 ∈ ([1, 2, 4, 3] : List (Fin 7)) ∧
      (6 : Fin 7) ∈ ([1, 2, 4, 5, 6] : List (Fin 7)) ∧
      q.1 ≠ 6 ∧
      q.2 ≠ 6 ∧
      ∀ e ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
          List (Fin 7 × Fin 7)),
        ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧
            ¬ ((e.1 = 6 ∧ e.2 ∈ ([1, 2, 4, 5, 6] : List (Fin 7))) ∨
              (e.2 = 6 ∧ e.1 ∈ ([1, 2, 4, 5, 6] : List (Fin 7))))) →
          (∃ p ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
              List (Fin 7 × Fin 7)),
            (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
              (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
            ∀ p ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
                List (Fin 7 × Fin 7)),
              ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
                  ¬ ((p.1 = 6 ∧ p.2 ∈ ([1, 2, 4, 5, 6] : List (Fin 7))) ∨
                    (p.2 = 6 ∧ p.1 ∈ ([1, 2, 4, 5, 6] : List (Fin 7))))) →
                ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro e he
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro _
      refine ⟨?_, ?_⟩
      · exact ⟨(2, 6), And.intro (by decide +kernel) (by decide +kernel)⟩
      · intro p hp h
        simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro hdisj
          exact hdisj.1 rfl
        · intro hdisj
          exact hdisj.1 rfl
        · exact False.elim (h.1.1 rfl)
        · exact False.elim (h.1.1 rfl)
        · exact False.elim (h.1.1 rfl)
        · exact False.elim (h.1.1 rfl)
        · exact False.elim (h.2 (Or.inr ⟨rfl, (by decide +kernel)⟩))
        · exact False.elim (h.1.2.1 rfl)
        · exact False.elim (h.2 (Or.inr ⟨rfl, (by decide +kernel)⟩))
        · exact False.elim (h.2 (Or.inr ⟨rfl, (by decide +kernel)⟩))
    · intro _
      refine ⟨?_, ?_⟩
      · exact ⟨(2, 6), And.intro (by decide +kernel) (by decide +kernel)⟩
      · intro p hp h
        simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro hdisj
          exact hdisj.1 rfl
        · intro hdisj
          exact hdisj.1 rfl
        · exact False.elim (h.1.1 rfl)
        · exact False.elim (h.1.1 rfl)
        · exact False.elim (h.1.1 rfl)
        · exact False.elim (h.1.1 rfl)
        · exact False.elim (h.2 (Or.inr ⟨rfl, (by decide +kernel)⟩))
        · exact False.elim (h.1.2.1 rfl)
        · exact False.elim (h.2 (Or.inr ⟨rfl, (by decide +kernel)⟩))
        · exact False.elim (h.2 (Or.inr ⟨rfl, (by decide +kernel)⟩))
    · intro h
      exact False.elim (h.1.1 rfl)
    · intro h
      exact False.elim (h.1.1 rfl)
    · intro h
      exact False.elim (h.1.1 rfl)
    · intro h
      exact False.elim (h.1.1 rfl)
    · intro h
      exact False.elim (h.2 (Or.inr ⟨rfl, (by decide +kernel)⟩))
    · intro h
      exact False.elim (h.1.2.1 rfl)
    · intro h
      exact False.elim (h.2 (Or.inr ⟨rfl, (by decide +kernel)⟩))
    · intro h
      exact False.elim (h.2 (Or.inr ⟨rfl, (by decide +kernel)⟩))
theorem force_c1_b3 :
    (let q := ((1, 2) : Fin 7 × Fin 7);
      q ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
        List (Fin 7 × Fin 7)) ∧
      q.1 ∈ ([1, 2, 4] : List (Fin 7)) ∧
      q.2 ∈ ([1, 2, 4] : List (Fin 7)) ∧
      (0 : Fin 7) ∈ ([1, 2, 4, 0, 5] : List (Fin 7)) ∧
      q.1 ≠ 0 ∧
      q.2 ≠ 0 ∧
      ∀ e ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
          List (Fin 7 × Fin 7)),
        ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧
            ¬ ((e.1 = 0 ∧ e.2 ∈ ([1, 2, 4, 0, 5] : List (Fin 7))) ∨
              (e.2 = 0 ∧ e.1 ∈ ([1, 2, 4, 0, 5] : List (Fin 7))))) →
          (∃ p ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
              List (Fin 7 × Fin 7)),
            (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
              (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
            ∀ p ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
                List (Fin 7 × Fin 7)),
              ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
                  ¬ ((p.1 = 0 ∧ p.2 ∈ ([1, 2, 4, 0, 5] : List (Fin 7))) ∨
                    (p.2 = 0 ∧ p.1 ∈ ([1, 2, 4, 0, 5] : List (Fin 7))))) →
                ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have hp_close :
        ∀ e : Fin 7 × Fin 7,
          e.2 = 6 →
          ∀ p ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
              List (Fin 7 × Fin 7)),
            ((p.1 ≠ 1 ∧ p.1 ≠ 2 ∧ p.2 ≠ 1 ∧ p.2 ≠ 2) ∧
                ¬ ((p.1 = 0 ∧ p.2 ∈ ([1, 2, 4, 0, 5] : List (Fin 7))) ∨
                  (p.2 = 0 ∧ p.1 ∈ ([1, 2, 4, 0, 5] : List (Fin 7))))) →
              ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) := by
      intro e he2 p hp hcond
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exfalso
        exact hcond.2 (Or.inl ⟨rfl, by decide⟩)
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exfalso
        exact hcond.2 (Or.inl ⟨rfl, by decide⟩)
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exfalso
        exact hcond.1.1 rfl
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exfalso
        exact hcond.1.1 rfl
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exfalso
        exact hcond.1.1 rfl
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exfalso
        exact hcond.1.1 rfl
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exfalso
        exact hcond.1.2.1 rfl
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro hd
        exact hd.2.2.2 he2.symm
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro hd
        exact hd.2.2.2 he2.symm
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro hd
        exact hd.2.2.2 he2.symm
      · cases hp
    intro e he
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      exfalso
      exact h.2 (Or.inl ⟨rfl, by decide⟩)
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      exfalso
      exact h.2 (Or.inl ⟨rfl, by decide⟩)
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      exfalso
      exact h.1.1 rfl
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      exfalso
      exact h.1.1 rfl
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      exfalso
      exact h.1.1 rfl
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      exfalso
      exact h.1.1 rfl
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      exfalso
      exact h.1.2.1 rfl
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro _
      refine ⟨?_, hp_close (3, 6) rfl⟩
      apply Exists.intro (0, 4)
      constructor
      · decide
      · constructor
        · decide
        · decide
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro _
      refine ⟨?_, hp_close (4, 6) rfl⟩
      apply Exists.intro (0, 5)
      constructor
      · decide
      · constructor
        · decide
        · decide
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · intro _
      refine ⟨?_, hp_close (5, 6) rfl⟩
      apply Exists.intro (0, 4)
      constructor
      · decide
      · constructor
        · decide
        · decide
    · cases he
theorem force_c1_b4 :
    (let q := ((1, 5) : Fin 7 × Fin 7);
      q ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
        List (Fin 7 × Fin 7)) ∧
      q.1 ∈ ([1, 2, 4, 5] : List (Fin 7)) ∧
      q.2 ∈ ([1, 2, 4, 5] : List (Fin 7)) ∧
      (4 : Fin 7) ∈ ([1, 2, 4, 0, 6] : List (Fin 7)) ∧
      q.1 ≠ 4 ∧
      q.2 ≠ 4 ∧
      ∀ e ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
          List (Fin 7 × Fin 7)),
        ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧
            ¬ ((e.1 = 4 ∧ e.2 ∈ ([1, 2, 4, 0, 6] : List (Fin 7))) ∨
              (e.2 = 4 ∧ e.1 ∈ ([1, 2, 4, 0, 6] : List (Fin 7))))) →
          (∃ p ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
              List (Fin 7 × Fin 7)),
            (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
              (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
            ∀ p ∈ ([(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
                List (Fin 7 × Fin 7)),
              ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
                  ¬ ((p.1 = 4 ∧ p.2 ∈ ([1, 2, 4, 0, 6] : List (Fin 7))) ∨
                    (p.2 = 4 ∧ p.1 ∈ ([1, 2, 4, 0, 6] : List (Fin 7))))) →
                ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  dsimp only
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
  · intro e he h
    simp only [List.mem_cons, List.mem_nil_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hnil
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)
    · refine And.intro ?_ ?_
      · refine ⟨(0, 4), And.intro ?_ (And.intro ?_ ?_)⟩
        · decide +kernel
        · decide +kernel
        · decide +kernel
      · intro p hp hq
        simp only [List.mem_cons, List.mem_nil_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hnil
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · decide +kernel
        · decide +kernel
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact False.elim hnil
    · refine And.intro ?_ ?_
      · refine ⟨(0, 4), And.intro ?_ (And.intro ?_ ?_)⟩
        · decide +kernel
        · decide +kernel
        · decide +kernel
      · intro p hp hq
        simp only [List.mem_cons, List.mem_nil_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hnil
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · decide +kernel
        · decide +kernel
        · exact absurd hq (by decide +kernel)
        · exact absurd hq (by decide +kernel)
        · exact False.elim hnil
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)
    · exact False.elim hnil
theorem force_c1 : (let q := ((1,2) : Fin 7 × Fin 7); q ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,2,4] : List (Fin 7)) ∧ q.2 ∈ ([1,2,4] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([1,2,4,3,5,6] : List (Fin 7)) ∧ q.1 ≠ 6 ∧ q.2 ≠ 6 ∧ ∀ e ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 6 ∧ e.2 ∈ ([1,2,4,3,5,6] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([1,2,4,3,5,6] : List (Fin 7))))) → (∃ p ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 6 ∧ p.2 ∈ ([1,2,4,3,5,6] : List (Fin 7))) ∨ (p.2 = 6 ∧ p.1 ∈ ([1,2,4,3,5,6] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
    (let q := ((1,3) : Fin 7 × Fin 7); q ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,2,4,3] : List (Fin 7)) ∧ q.2 ∈ ([1,2,4,3] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([1,2,4,5,6] : List (Fin 7)) ∧ q.1 ≠ 6 ∧ q.2 ≠ 6 ∧ ∀ e ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 6 ∧ e.2 ∈ ([1,2,4,5,6] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([1,2,4,5,6] : List (Fin 7))))) → (∃ p ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 6 ∧ p.2 ∈ ([1,2,4,5,6] : List (Fin 7))) ∨ (p.2 = 6 ∧ p.1 ∈ ([1,2,4,5,6] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
    (let q := ((1,2) : Fin 7 × Fin 7); q ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,2,4] : List (Fin 7)) ∧ q.2 ∈ ([1,2,4] : List (Fin 7)) ∧ (0 : Fin 7) ∈ ([1,2,4,0,5] : List (Fin 7)) ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ ∀ e ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 0 ∧ e.2 ∈ ([1,2,4,0,5] : List (Fin 7))) ∨ (e.2 = 0 ∧ e.1 ∈ ([1,2,4,0,5] : List (Fin 7))))) → (∃ p ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 0 ∧ p.2 ∈ ([1,2,4,0,5] : List (Fin 7))) ∨ (p.2 = 0 ∧ p.1 ∈ ([1,2,4,0,5] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
    (let q := ((1,5) : Fin 7 × Fin 7); q ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,2,4,5] : List (Fin 7)) ∧ q.2 ∈ ([1,2,4,5] : List (Fin 7)) ∧ (4 : Fin 7) ∈ ([1,2,4,0,6] : List (Fin 7)) ∧ q.1 ≠ 4 ∧ q.2 ≠ 4 ∧ ∀ e ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 4 ∧ e.2 ∈ ([1,2,4,0,6] : List (Fin 7))) ∨ (e.2 = 4 ∧ e.1 ∈ ([1,2,4,0,6] : List (Fin 7))))) → (∃ p ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 4 ∧ p.2 ∈ ([1,2,4,0,6] : List (Fin 7))) ∨ (p.2 = 4 ∧ p.1 ∈ ([1,2,4,0,6] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  exact And.intro force_c1_b1 (And.intro force_c1_b2 (And.intro force_c1_b3 force_c1_b4))

end PaperFour.ForceC1

#print axioms PaperFour.ForceC1.force_c1
