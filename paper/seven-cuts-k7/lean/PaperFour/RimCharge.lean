import PaperFour.CliqueRim

namespace PaperFour.RimCharge
open C21 C21.Graph Finset
open scoped Classical
theorem rim_charge : ∀ (G : Graph) (W L : Finset (Fin G.n)) (p : Fin G.n → ℕ),
    W.card = 4 → (∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v) → Disjoint W L →
    (∀ v ∈ L, 7 ≤ G.deg v) → (∀ v ∈ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card) →
    (∀ X : Finset (Fin G.n), X.card = 3 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) →
      ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) →
    (∀ v ∈ L, 3 ≤ p v) ∧ (L.filter (fun v => p v = 3)).card ≤ 2 := by
  intro G W L p hW hclique hdis hmin hbound hK
  constructor
  · intro v hv
    have hcap : (W ∩ G.neighbours v).card ≤ 4 := by
      rw [← hW]
      exact card_le_card inter_subset_left
    have h7 : 7 ≤ p v + (W ∩ G.neighbours v).card := le_trans (hmin v hv) (hbound v hv)
    exact Nat.le_of_add_le_add_right (calc
      3 + 4 = 7 := rfl
      _ ≤ p v + (W ∩ G.neighbours v).card := h7
      _ ≤ p v + 4 := Nat.add_le_add_left hcap (p v))
  · apply CliqueRim.clique_rim G W (L.filter (fun v => p v = 3)) hW hclique
    · rw [Finset.disjoint_left] at hdis ⊢
      intro a ha hmem
      exact hdis ha (mem_of_mem_filter a hmem)
    · intro y hy x hx
      have hyL : y ∈ L := mem_of_mem_filter y hy
      have hp : p y = 3 := (mem_filter.mp hy).2
      have h7 : 7 ≤ 3 + (W ∩ G.neighbours y).card := by
        have h := le_trans (hmin y hyL) (hbound y hyL)
        rwa [hp] at h
      have h4 : 4 ≤ (W ∩ G.neighbours y).card :=
        Nat.le_of_add_le_add_left (calc
          3 + 4 = 7 := rfl
          _ ≤ 3 + (W ∩ G.neighbours y).card := h7)
      have hsub : W ∩ G.neighbours y ⊆ W := inter_subset_left
      have hcard : W.card ≤ (W ∩ G.neighbours y).card := by
        rw [hW]
        exact h4
      have heq : W ∩ G.neighbours y = W := eq_of_subset_of_card_le hsub hcard
      have hxI : x ∈ W ∩ G.neighbours y := by
        rw [heq]
        exact hx
      exact (G.mem_neighbours y x).mp (mem_of_mem_inter_right hxI)
    · exact hK

end PaperFour.RimCharge

#print axioms PaperFour.RimCharge.rim_charge
