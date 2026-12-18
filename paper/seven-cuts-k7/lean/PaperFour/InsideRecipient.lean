import PaperFour

namespace PaperFour.InsideRecipient
open C21 C21.Graph Finset
open scoped Classical
theorem inside_recipient : ∀ (G : Graph) (I L W F Z : Finset (Fin G.n)) (p : Fin G.n → ℕ), W.card = 4 → F ⊆ W → F.card = 2 → (∀ v ∈ I, ∀ x ∈ F, ¬ G.graph.Adj v x) → (∀ v ∈ I ∪ L, 7 ≤ G.deg v) → (∀ v ∈ I ∪ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card) → (∀ v ∈ I ∪ L, 0 < (Z ∩ G.neighbours v).card → 8 ≤ G.deg v ∧ (Z ∩ G.neighbours v).card + 5 ≤ G.deg v ∧ (W \ F ⊆ G.neighbours v → 9 ≤ G.deg v)) → (∀ v ∈ I, 0 < (Z ∩ G.neighbours v).card → 8 ≤ G.deg v ∧ (Z ∩ G.neighbours v).card + 5 ≤ G.deg v ∧ (G.deg v = p v + 2 → 9 ≤ G.deg v)) := by
  intro G I L W F Z p hW hFW hF hnonadj _hmin hupper hZ v hv hz
  have hvIL : v ∈ I ∪ L := Finset.mem_union.mpr (Or.inl hv)
  obtain ⟨hdeg, hzdeg, hlast⟩ := hZ v hvIL hz
  refine ⟨hdeg, hzdeg, ?_⟩
  intro heq
  have hsub : W ∩ G.neighbours v ⊆ W \ F := by
    intro x hx
    obtain ⟨hxW, hxN⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr
      ⟨hxW, fun hxF => hnonadj v hv x hxF ((G.mem_neighbours v x).mp hxN)⟩
  have hcard : (W \ F).card = 2 := by
    have hdisj : Disjoint (W \ F) F :=
      Finset.disjoint_left.mpr fun _ hxD hxF => (Finset.mem_sdiff.mp hxD).2 hxF
    have hunion : (W \ F) ∪ F = W := by
      ext x
      by_cases hxF : x ∈ F
      · have hxW : x ∈ W := hFW hxF
        simp [hxF, hxW]
      · simp [hxF]
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, hW, hF] at hadd
    omega
  have hle : (W \ F).card ≤ (W ∩ G.neighbours v).card := by
    have hb := hupper v hvIL
    omega
  have he : W ∩ G.neighbours v = W \ F :=
    Finset.eq_of_subset_of_card_le hsub hle
  apply hlast
  intro x hx
  have hx' : x ∈ W ∩ G.neighbours v := by
    rw [he]
    exact hx
  exact (Finset.mem_inter.mp hx').2

end PaperFour.InsideRecipient

#print axioms PaperFour.InsideRecipient.inside_recipient
