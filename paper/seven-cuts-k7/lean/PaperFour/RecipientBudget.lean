import PaperFour

namespace PaperFour.RecipientBudget
open C21 C21.Graph Finset
open scoped Classical
theorem recipient_budget : ∀ (G : Graph) (E C Z : Finset (Fin G.n)), Z ⊆ E → (∑ t ∈ C, (Z ∩ G.neighbours t).card) ≤ ∑ t ∈ C, (E ∩ G.neighbours t).card := by
  classical
  intro G E C Z hZE
  apply Finset.sum_le_sum
  intro t ht
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hvZ, hvN⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_inter.mpr ⟨hZE hvZ, hvN⟩

end PaperFour.RecipientBudget

#print axioms PaperFour.RecipientBudget.recipient_budget
