import PaperFour

namespace PaperFour.InteriorLoss
open C21 C21.Graph Finset
open scoped Classical
theorem interior_loss : ∀ (G : Graph) (I L W F : Finset (Fin G.n)) (p : Fin G.n → ℕ), W.card = 4 → F ⊆ W → F.card = 2 → (∀ v ∈ I, ∀ x ∈ F, ¬ G.graph.Adj v x) → (∀ v ∈ I ∪ L, 7 ≤ G.deg v) → (∀ v ∈ I ∪ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card) → (∀ v ∈ I, 5 ≤ p v ∧ G.deg v ≤ p v + 2 ∧ (p v = 5 → G.deg v = 7 ∧ W \ F ⊆ G.neighbours v)) := by
  classical
  intro G I L W F p hW hFW hF hnonadj hmin hmax v hv
  have hvIL : v ∈ I ∪ L := Finset.mem_union.mpr (Or.inl hv)
  have hlower := hmin v hvIL
  have hupper := hmax v hvIL
  have hsub : W ∩ G.neighbours v ⊆ W \ F := by
    intro x hx
    obtain ⟨hxW, hxN⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr
      ⟨hxW, fun hxF => hnonadj v hv x hxF ((G.mem_neighbours v x).mp hxN)⟩
  have hdiff : (W \ F).card = 2 := by
    rw [Finset.card_sdiff_of_subset hFW, hW, hF]
  have hcap : (W ∩ G.neighbours v).card ≤ 2 := by
    rw [← hdiff]
    exact Finset.card_le_card hsub
  refine ⟨by omega, by omega, ?_⟩
  intro hp
  have heq : W ∩ G.neighbours v = W \ F :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨by omega, ?_⟩
  intro x hx
  rw [← heq] at hx
  exact (Finset.mem_inter.mp hx).2

end PaperFour.InteriorLoss

#print axioms PaperFour.InteriorLoss.interior_loss
