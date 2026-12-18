import PaperFour

namespace PaperFour.ForceC4
open C21 C21.Graph Finset
open scoped Classical
theorem force_c4_at_13_hub6 :
    (let q := ((1, 3) : Fin 7 × Fin 7);
      q ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
        List (Fin 7 × Fin 7)) ∧
      q.1 ∈ ([1, 2, 3] : List (Fin 7)) ∧
      q.2 ∈ ([1, 2, 3] : List (Fin 7)) ∧
      (6 : Fin 7) ∈ ([1, 2, 3, 4, 5, 6] : List (Fin 7)) ∧
      q.1 ≠ 6 ∧
      q.2 ≠ 6 ∧
      ∀ e ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
          List (Fin 7 × Fin 7)),
        ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧
            ¬ ((e.1 = 6 ∧ e.2 ∈ ([1, 2, 3, 4, 5, 6] : List (Fin 7))) ∨
              (e.2 = 6 ∧ e.1 ∈ ([1, 2, 3, 4, 5, 6] : List (Fin 7))))) →
          (∃ p ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
              List (Fin 7 × Fin 7)),
            (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
              (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
            ∀ p ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
                List (Fin 7 × Fin 7)),
              ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
                  ¬ ((p.1 = 6 ∧ p.2 ∈ ([1, 2, 3, 4, 5, 6] : List (Fin 7))) ∨
                    (p.2 = 6 ∧ p.1 ∈ ([1, 2, 3, 4, 5, 6] : List (Fin 7))))) →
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
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
    · intro _
      constructor
      · refine ⟨((4, 6) : Fin 7 × Fin 7), ?_⟩
        refine And.intro ?_ ?_
        · decide
        · refine And.intro ?_ ?_
          · refine And.intro ?_ ?_
            · decide
            · refine And.intro ?_ ?_
              · decide
              · refine And.intro ?_ ?_
                · decide
                · decide
          · refine And.intro ?_ ?_
            · decide
            · refine And.intro ?_ ?_
              · decide
              · refine And.intro ?_ ?_
                · decide
                · decide
      · intro p hp hpre
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
        · intro hd
          exact hd.1 rfl
        · intro hd
          exact hd.1 rfl
        · exact absurd rfl hpre.1.1
        · exact absurd rfl hpre.1.1
        · exact absurd rfl hpre.1.1
        · exact absurd (Or.inr ⟨rfl, by decide⟩) hpre.2
        · exact absurd rfl hpre.1.2.1
        · exact absurd (Or.inr ⟨rfl, by decide⟩) hpre.2
        · exact absurd (Or.inr ⟨rfl, by decide⟩) hpre.2
        · cases hp
    · intro _
      constructor
      · refine ⟨((4, 6) : Fin 7 × Fin 7), ?_⟩
        refine And.intro ?_ ?_
        · decide
        · refine And.intro ?_ ?_
          · refine And.intro ?_ ?_
            · decide
            · refine And.intro ?_ ?_
              · decide
              · refine And.intro ?_ ?_
                · decide
                · decide
          · refine And.intro ?_ ?_
            · decide
            · refine And.intro ?_ ?_
              · decide
              · refine And.intro ?_ ?_
                · decide
                · decide
      · intro p hp hpre
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
        · intro hd
          exact hd.1 rfl
        · intro hd
          exact hd.1 rfl
        · exact absurd rfl hpre.1.1
        · exact absurd rfl hpre.1.1
        · exact absurd rfl hpre.1.1
        · exact absurd (Or.inr ⟨rfl, by decide⟩) hpre.2
        · exact absurd rfl hpre.1.2.1
        · exact absurd (Or.inr ⟨rfl, by decide⟩) hpre.2
        · exact absurd (Or.inr ⟨rfl, by decide⟩) hpre.2
        · cases hp
    · intro h
      exact absurd rfl h.1.1
    · intro h
      exact absurd rfl h.1.1
    · intro h
      exact absurd rfl h.1.1
    · intro h
      exact absurd (Or.inr ⟨rfl, by decide⟩) h.2
    · intro h
      exact absurd rfl h.1.2.1
    · intro h
      exact absurd (Or.inr ⟨rfl, by decide⟩) h.2
    · intro h
      exact absurd (Or.inr ⟨rfl, by decide⟩) h.2
    · cases he
theorem force_c4_at_14_hub6 :
    (let q := ((1, 4) : Fin 7 × Fin 7);
      q ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
        List (Fin 7 × Fin 7)) ∧
      q.1 ∈ ([1, 2, 3, 4] : List (Fin 7)) ∧
      q.2 ∈ ([1, 2, 3, 4] : List (Fin 7)) ∧
      (6 : Fin 7) ∈ ([1, 2, 3, 5, 6] : List (Fin 7)) ∧
      q.1 ≠ 6 ∧
      q.2 ≠ 6 ∧
      ∀ e ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
          List (Fin 7 × Fin 7)),
        ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧
            ¬ ((e.1 = 6 ∧ e.2 ∈ ([1, 2, 3, 5, 6] : List (Fin 7))) ∨
              (e.2 = 6 ∧ e.1 ∈ ([1, 2, 3, 5, 6] : List (Fin 7))))) →
          (∃ p ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
              List (Fin 7 × Fin 7)),
            (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
              (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
            ∀ p ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
                List (Fin 7 × Fin 7)),
              ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
                  ¬ ((p.1 = 6 ∧ p.2 ∈ ([1, 2, 3, 5, 6] : List (Fin 7))) ∨
                    (p.2 = 6 ∧ p.1 ∈ ([1, 2, 3, 5, 6] : List (Fin 7))))) →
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
  · intro e he hpre
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd hpre (by decide +kernel)
    all_goals refine ⟨?_, ?_⟩
    · exact ⟨(3, 6), by decide +kernel⟩
    · intro p hp hpq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (first | decide +kernel | exact absurd hpq (by decide +kernel))
    · exact ⟨(3, 6), by decide +kernel⟩
    · intro p hp hpq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (first | decide +kernel | exact absurd hpq (by decide +kernel))
theorem force_c4_at_13_hub0 :
    (let q := ((1, 3) : Fin 7 × Fin 7);
      q ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
        List (Fin 7 × Fin 7)) ∧
      q.1 ∈ ([1, 2, 3] : List (Fin 7)) ∧
      q.2 ∈ ([1, 2, 3] : List (Fin 7)) ∧
      (0 : Fin 7) ∈ ([1, 2, 3, 0, 5] : List (Fin 7)) ∧
      q.1 ≠ 0 ∧
      q.2 ≠ 0 ∧
      ∀ e ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
          List (Fin 7 × Fin 7)),
        ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧
            ¬ ((e.1 = 0 ∧ e.2 ∈ ([1, 2, 3, 0, 5] : List (Fin 7))) ∨
              (e.2 = 0 ∧ e.1 ∈ ([1, 2, 3, 0, 5] : List (Fin 7))))) →
          (∃ p ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
              List (Fin 7 × Fin 7)),
            (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
              (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
            ∀ p ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
                List (Fin 7 × Fin 7)),
              ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
                  ¬ ((p.1 = 0 ∧ p.2 ∈ ([1, 2, 3, 0, 5] : List (Fin 7))) ∨
                    (p.2 = 0 ∧ p.1 ∈ ([1, 2, 3, 0, 5] : List (Fin 7))))) →
                ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro e he hante
    have hforced :
        ∀ p ∈ ([(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)] :
            List (Fin 7 × Fin 7)),
          ((p.1 ≠ (1 : Fin 7) ∧ p.1 ≠ 3 ∧ p.2 ≠ 1 ∧ p.2 ≠ 3) ∧
              ¬ ((p.1 = 0 ∧ p.2 ∈ ([1, 2, 3, 0, 5] : List (Fin 7))) ∨
                (p.2 = 0 ∧ p.1 ∈ ([1, 2, 3, 0, 5] : List (Fin 7))))) →
            p.2 = 6 := by
      intro p hp hantp
      simp only [List.mem_cons, List.mem_nil_iff] at hp
      rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      · subst hp
        revert hantp
        decide +kernel
      · subst hp
        revert hantp
        decide +kernel
      · subst hp
        revert hantp
        decide +kernel
      · subst hp
        revert hantp
        decide +kernel
      · subst hp
        revert hantp
        decide +kernel
      · subst hp
        revert hantp
        decide +kernel
      · subst hp
        revert hantp
        decide +kernel
      · subst hp
        revert hantp
        decide +kernel
      · subst hp
        revert hantp
        decide +kernel
      · exact False.elim hp
    simp only [List.mem_cons, List.mem_nil_iff] at he
    rcases he with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq
    · subst heq
      exfalso
      revert hante
      decide +kernel
    · subst heq
      exfalso
      revert hante
      decide +kernel
    · subst heq
      exfalso
      revert hante
      decide +kernel
    · subst heq
      exfalso
      revert hante
      decide +kernel
    · subst heq
      exfalso
      revert hante
      decide +kernel
    · subst heq
      refine ⟨?_, ?_⟩
      · refine ⟨(0, 5), ?_, ?_, ?_⟩
        · decide +kernel
        · decide +kernel
        · decide +kernel
      · intro p hp hantp hdisj
        exact hdisj.2.2.2 (hforced p hp hantp)
    · subst heq
      exfalso
      revert hante
      decide +kernel
    · subst heq
      refine ⟨?_, ?_⟩
      · refine ⟨(0, 2), ?_, ?_, ?_⟩
        · decide +kernel
        · decide +kernel
        · decide +kernel
      · intro p hp hantp hdisj
        exact hdisj.2.2.2 (hforced p hp hantp)
    · subst heq
      refine ⟨?_, ?_⟩
      · refine ⟨(0, 2), ?_, ?_, ?_⟩
        · decide +kernel
        · decide +kernel
        · decide +kernel
      · intro p hp hantp hdisj
        exact hdisj.2.2.2 (hforced p hp hantp)
    · exact False.elim heq
theorem force_c4 : (let q := ((1,3) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,2,3] : List (Fin 7)) ∧ q.2 ∈ ([1,2,3] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([1,2,3,4,5,6] : List (Fin 7)) ∧ q.1 ≠ 6 ∧ q.2 ≠ 6 ∧ ∀ e ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 6 ∧ e.2 ∈ ([1,2,3,4,5,6] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([1,2,3,4,5,6] : List (Fin 7))))) → (∃ p ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 6 ∧ p.2 ∈ ([1,2,3,4,5,6] : List (Fin 7))) ∨ (p.2 = 6 ∧ p.1 ∈ ([1,2,3,4,5,6] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
    (let q := ((1,4) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,2,3,4] : List (Fin 7)) ∧ q.2 ∈ ([1,2,3,4] : List (Fin 7)) ∧ (6 : Fin 7) ∈ ([1,2,3,5,6] : List (Fin 7)) ∧ q.1 ≠ 6 ∧ q.2 ≠ 6 ∧ ∀ e ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 6 ∧ e.2 ∈ ([1,2,3,5,6] : List (Fin 7))) ∨ (e.2 = 6 ∧ e.1 ∈ ([1,2,3,5,6] : List (Fin 7))))) → (∃ p ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 6 ∧ p.2 ∈ ([1,2,3,5,6] : List (Fin 7))) ∨ (p.2 = 6 ∧ p.1 ∈ ([1,2,3,5,6] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
    (let q := ((1,3) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,2,3] : List (Fin 7)) ∧ q.2 ∈ ([1,2,3] : List (Fin 7)) ∧ (0 : Fin 7) ∈ ([1,2,3,0,5] : List (Fin 7)) ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ ∀ e ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 0 ∧ e.2 ∈ ([1,2,3,0,5] : List (Fin 7))) ∨ (e.2 = 0 ∧ e.1 ∈ ([1,2,3,0,5] : List (Fin 7))))) → (∃ p ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 0 ∧ p.2 ∈ ([1,2,3,0,5] : List (Fin 7))) ∨ (p.2 = 0 ∧ p.1 ∈ ([1,2,3,0,5] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧
    (let q := ((1,5) : Fin 7 × Fin 7); q ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q.1 ∈ ([1,2,3,5] : List (Fin 7)) ∧ q.2 ∈ ([1,2,3,5] : List (Fin 7)) ∧ (2 : Fin 7) ∈ ([1,2,3,0,6] : List (Fin 7)) ∧ q.1 ≠ 2 ∧ q.2 ≠ 2 ∧ ∀ e ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) ∧ ¬ ((e.1 = 2 ∧ e.2 ∈ ([1,2,3,0,6] : List (Fin 7))) ∨ (e.2 = 2 ∧ e.1 ∈ ([1,2,3,0,6] : List (Fin 7))))) → (∃ p ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ∧ ∀ p ∈ ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), ((p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ ((p.1 = 2 ∧ p.2 ∈ ([1,2,3,0,6] : List (Fin 7))) ∨ (p.2 = 2 ∧ p.1 ∈ ([1,2,3,0,6] : List (Fin 7))))) → ¬ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) := by
  refine ⟨force_c4_at_13_hub6, force_c4_at_14_hub6, force_c4_at_13_hub0, ?_⟩
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro e he
  simp only [List.mem_cons] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)
  · intro h
    constructor
    · exact ⟨((0, 2) : Fin 7 × Fin 7), by decide, by decide, by decide⟩
    · intro p hp hp'
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
      all_goals try cases hp
      all_goals try decide
      all_goals exact absurd hp' (by decide)
  · intro h
    constructor
    · exact ⟨((0, 2) : Fin 7 × Fin 7), by decide, by decide, by decide⟩
    · intro p hp hp'
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
      all_goals try cases hp
      all_goals try decide
      all_goals exact absurd hp' (by decide)
  · intro h
    exact absurd h (by decide)
  · cases he

end PaperFour.ForceC4

#print axioms PaperFour.ForceC4.force_c4
