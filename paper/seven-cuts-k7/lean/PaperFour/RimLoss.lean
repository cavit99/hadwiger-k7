import PaperFour

namespace PaperFour.RimLoss
open C21 C21.Graph Finset
open scoped Classical
theorem rim_loss : ∀ (G : Graph) (I L W F : Finset (Fin G.n)) (p : Fin G.n → ℕ), W.card = 4 → F ⊆ W → F.card = 2 → (∀ v ∈ I, ∀ x ∈ F, ¬ G.graph.Adj v x) → (∀ v ∈ I ∪ L, 7 ≤ G.deg v) → (∀ v ∈ I ∪ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card) → (∀ v ∈ L, 3 ≤ p v ∧ G.deg v ≤ p v + 4 ∧ (p v = 3 → G.deg v = 7 ∧ W ⊆ G.neighbours v)) := by
  intro G I L W F p hW _ _ _ hmin hmax v hv
  have hvUnion : v ∈ I ∪ L := Finset.mem_union.mpr (Or.inr hv)
  have hlo := hmin v hvUnion
  have hhi := hmax v hvUnion
  have hsub : W ∩ G.neighbours v ⊆ W := by
    intro x hx
    exact (Finset.mem_inter.mp hx).1
  have hc : (W ∩ G.neighbours v).card ≤ 4 := by
    rw [← hW]
    exact Finset.card_le_card hsub
  refine ⟨by omega, by omega, ?_⟩
  intro hp
  have hfull : W ∩ G.neighbours v = W := by
    apply Finset.eq_of_subset_of_card_le hsub
    omega
  refine ⟨by omega, ?_⟩
  intro x hx
  have hxInter : x ∈ W ∩ G.neighbours v := by
    rwa [hfull]
  exact (Finset.mem_inter.mp hxInter).2

end PaperFour.RimLoss

#print axioms PaperFour.RimLoss.rim_loss
