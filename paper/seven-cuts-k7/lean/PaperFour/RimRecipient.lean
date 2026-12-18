import PaperFour

namespace PaperFour.RimRecipient
open C21 C21.Graph Finset
open scoped Classical
theorem rim_recipient : ∀ (G : Graph) (I L W F Z : Finset (Fin G.n)) (p : Fin G.n → ℕ), W.card = 4 → F ⊆ W → F.card = 2 → (∀ v ∈ I, ∀ x ∈ F, ¬ G.graph.Adj v x) → (∀ v ∈ I ∪ L, 7 ≤ G.deg v) → (∀ v ∈ I ∪ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card) → (∀ v ∈ I ∪ L, 0 < (Z ∩ G.neighbours v).card → 8 ≤ G.deg v ∧ (Z ∩ G.neighbours v).card + 5 ≤ G.deg v ∧ (W \ F ⊆ G.neighbours v → 9 ≤ G.deg v)) → (∀ v ∈ L, 0 < (Z ∩ G.neighbours v).card → 8 ≤ G.deg v ∧ (Z ∩ G.neighbours v).card + 5 ≤ G.deg v ∧ (G.deg v = p v + 4 → 9 ≤ G.deg v)) := by
  intro G I L W F Z p hW _ _ _ _ hupper hrecipient v hv hz
  have hvUnion : v ∈ I ∪ L := Finset.mem_union.mpr (Or.inr hv)
  obtain ⟨height, hcount, hnine⟩ := hrecipient v hvUnion hz
  refine ⟨height, hcount, ?_⟩
  intro hfull
  have hbound := hupper v hvUnion
  have hcard : W.card ≤ (W ∩ G.neighbours v).card := by omega
  have hsub : W ∩ G.neighbours v ⊆ W := by
    intro x hx
    exact (Finset.mem_inter.mp hx).1
  have heq : W ∩ G.neighbours v = W :=
    Finset.eq_of_subset_of_card_le hsub hcard
  apply hnine
  intro x hx
  have hxInter : x ∈ W ∩ G.neighbours v := by
    rw [heq]
    exact (Finset.mem_sdiff.mp hx).1
  exact (Finset.mem_inter.mp hxInter).2

end PaperFour.RimRecipient

#print axioms PaperFour.RimRecipient.rim_recipient
