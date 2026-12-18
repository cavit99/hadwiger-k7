import PaperFour

namespace PaperFour.ExitBudget
open C21 C21.Graph Finset
open scoped Classical
theorem exit_budget : ∀ (n : ℕ) (N W : Finset (Fin n)), 7 ≤ N.card → W.card = 4 → 3 ≤ (N \ W).card ∧ ((N \ W).card ≤ 3 → N.card = 7 ∧ W ⊆ N) := by
  intro n N W hN hW
  have hsplit : (N \ W).card + (N ∩ W).card = N.card :=
    Finset.card_sdiff_add_card_inter N W
  have hsub : N ∩ W ⊆ W := by
    intro x hx
    exact (Finset.mem_inter.mp hx).2
  have hcard := Finset.card_le_card hsub
  refine ⟨by omega, ?_⟩
  intro hdiff
  have hinter : N ∩ W = W :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨by omega, ?_⟩
  intro x hx
  rw [← hinter] at hx
  exact (Finset.mem_inter.mp hx).1

end PaperFour.ExitBudget

#print axioms PaperFour.ExitBudget.exit_budget
