import PaperFour

namespace PaperFour.CompletionC7
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c7 : let E := ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ q ∈ ([(1,2),(1,3),(1,4)] : List (Fin 7 × Fin 7)), q ∈ E ∧ ∀ e ∈ E, (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ((∃ p ∈ E, (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ↔ e ∉ ([(5,6)] : List (Fin 7 × Fin 7)))) ∧ (∀ e ∈ E, ∀ p ∈ E, ∀ q ∈ E, (e.1 ≠ p.1 ∧ e.1 ≠ p.2 ∧ e.2 ≠ p.1 ∧ e.2 ≠ p.2) → (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) → (0,5) ∈ [e,p,q]) := by
  dsimp
  refine And.intro ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff] at hq
    rcases hq with rfl | rfl | rfl | hq
    <;> first
      | cases hq
      | refine And.intro (by decide +kernel) ?_
    all_goals (intro e he hdisj; simp only [List.mem_cons, List.mem_nil_iff] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
      <;> first
        | exact absurd rfl hdisj.1
        | exact absurd rfl hdisj.2.1
        | exact absurd rfl hdisj.2.2.1
        | exact absurd rfl hdisj.2.2.2
        | cases he
        | exact Iff.intro (fun _ => by decide +kernel) (fun _ => Exists.intro (0, 5) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))))
        | exact Iff.intro (fun _ => by decide +kernel) (fun _ => Exists.intro (3, 6) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))))
        | exact Iff.intro (fun _ => by decide +kernel) (fun _ => Exists.intro (4, 6) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))))
        | exact Iff.intro (fun _ => by decide +kernel) (fun _ => Exists.intro (2, 6) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))))
        | exact Iff.intro
            (fun hex => by
              rcases hex with ⟨p, hp, hdq, hde⟩
              simp only [List.mem_cons, List.mem_nil_iff] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
              <;> first
                | exact False.elim (hdq.1 rfl)
                | exact False.elim (hdq.2.1 rfl)
                | exact False.elim (hdq.2.2.1 rfl)
                | exact False.elim (hdq.2.2.2 rfl)
                | exact False.elim (hde.1 rfl)
                | exact False.elim (hde.2.1 rfl)
                | exact False.elim (hde.2.2.1 rfl)
                | exact False.elim (hde.2.2.2 rfl)
                | cases hp)
            (fun hnin => False.elim (hnin (by decide +kernel))))
  · intro e he p hp q hq hep heq hpq
    simp only [List.mem_cons, List.mem_nil_iff] at he hp hq
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
    <;> rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
    <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hq
    <;> (simp only [List.mem_cons, List.mem_nil_iff]; first
      | exact Or.inl trivial
      | exact Or.inr (Or.inl trivial)
      | exact Or.inr (Or.inr (Or.inl trivial))
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | decide +kernel
      | exact absurd rfl hep.1
      | exact absurd rfl hep.2.1
      | exact absurd rfl hep.2.2.1
      | exact absurd rfl hep.2.2.2
      | exact absurd rfl heq.1
      | exact absurd rfl heq.2.1
      | exact absurd rfl heq.2.2.1
      | exact absurd rfl heq.2.2.2
      | exact absurd rfl hpq.1
      | exact absurd rfl hpq.2.1
      | exact absurd rfl hpq.2.2.1
      | exact absurd rfl hpq.2.2.2
      | cases he
      | cases hp
      | cases hq)


end PaperFour.CompletionC7

#print axioms PaperFour.CompletionC7.completion_c7
