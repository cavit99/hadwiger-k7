import PaperFour

namespace PaperFour.HFive
open C21 C21.Graph Finset
open scoped Classical
lemma side_zero (A B : Fin 5 → Prop)
    (hcov : ∀ i, A i ∨ B i)
    (hA : ¬ (A 1 ∧ A 4) ∧ ¬ (A 2 ∧ A 3) ∧ ¬ (A 0 ∧ A 1 ∧ A 2) ∧ ¬ (A 0 ∧ A 3 ∧ A 4))
    (hB : ¬ (B 1 ∧ B 4) ∧ ¬ (B 2 ∧ B 3) ∧ ¬ (B 0 ∧ B 1 ∧ B 2) ∧ ¬ (B 0 ∧ B 3 ∧ B 4))
    (n013 : ¬ (A 0 ∧ A 1 ∧ A 3))
    (n024 : ¬ (A 0 ∧ A 2 ∧ A 4))
    (hA0 : A 0) : False := by
  have nA1 : ¬ A 1 := by
    intro h1
    have n2 : ¬ A 2 := fun h2 => hA.2.2.1 ⟨hA0, h1, h2⟩
    have n3 : ¬ A 3 := fun h3 => n013 ⟨hA0, h1, h3⟩
    rcases hcov 2 with h | h
    · exact n2 h
    rcases hcov 3 with h3 | h3
    · exact n3 h3
    exact hB.2.1 ⟨h, h3⟩
  have nA2 : ¬ A 2 := by
    intro h2
    have n4 : ¬ A 4 := fun h4 => n024 ⟨hA0, h2, h4⟩
    rcases hcov 1 with h | h
    · exact nA1 h
    rcases hcov 4 with h4 | h4
    · exact n4 h4
    exact hB.1 ⟨h, h4⟩
  rcases hcov 1 with h1 | h1
  · exact nA1 h1
  rcases hcov 2 with h2 | h2
  · exact nA2 h2
  have nB4 : ¬ B 4 := fun h4 => hB.1 ⟨h1, h4⟩
  have nB3 : ¬ B 3 := fun h3 => hB.2.1 ⟨h2, h3⟩
  rcases hcov 3 with h3 | h3
  · rcases hcov 4 with h4 | h4
    · exact hA.2.2.2 ⟨hA0, h3, h4⟩
    · exact nB4 h4
  · exact nB3 h3
theorem h_five : ∀ (A B : Fin 5 → Prop),
    (∀ i, A i ∨ B i) →
    (∀ F ∈ [A,B], ¬ (F 1 ∧ F 4) ∧ ¬ (F 2 ∧ F 3) ∧ ¬ (F 0 ∧ F 1 ∧ F 2) ∧ ¬ (F 0 ∧ F 3 ∧ F 4)) →
    ∃ F ∈ [A,B], (F 0 ∧ F 1 ∧ F 3) ∨ (F 0 ∧ F 2 ∧ F 4) := by
  intro A B hcov hF
  have hA := hF A (by simp)
  have hB := hF B (by simp)
  cases hcov 0 with
  | inl hA0 =>
    refine ⟨A, by simp, ?_⟩
    by_contra hn
    exact side_zero A B hcov hA hB (fun h013 => hn (Or.inl h013))
      (fun h024 => hn (Or.inr h024)) hA0
  | inr hB0 =>
    refine ⟨B, by simp, ?_⟩
    by_contra hn
    exact side_zero B A (fun i => (hcov i).symm) hB hA (fun h013 => hn (Or.inl h013))
      (fun h024 => hn (Or.inr h024)) hB0

end PaperFour.HFive

#print axioms PaperFour.HFive.h_five
