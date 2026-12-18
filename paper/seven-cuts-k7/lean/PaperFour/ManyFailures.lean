import PaperFour

namespace PaperFour.ManyFailures
open C21 C21.Graph Finset
open scoped Classical
theorem inter_neighbours_subset_sdiff (G : Graph) (W F : Finset (Fin G.n)) (v : Fin G.n)
    (hno : ∀ x ∈ F, ¬ G.graph.Adj v x) : W ∩ G.neighbours v ⊆ W \ F := by
  intro x hx
  obtain ⟨hxW, hxN⟩ := mem_inter.mp hx
  refine mem_sdiff.mpr ⟨hxW, ?_⟩
  intro hxF
  exact hno x hxF ((G.mem_neighbours v x).mp hxN)

theorem card_sdiff_le_one {α : Type*} {W F : Finset α} (hW : W.card = 4) (hFW : F ⊆ W)
    (hF : 3 ≤ F.card) : (W \ F).card ≤ 1 := by
  rw [card_sdiff, inter_eq_left.mpr hFW, hW, Nat.sub_le_iff_le_add, Nat.add_comm]
  exact Nat.add_le_add_right hF 1
theorem many_failures : ∀ (G : Graph) (W I F : Finset (Fin G.n)) (p : Fin G.n → ℕ), W.card = 4 → F ⊆ W → 3 ≤ F.card →
    (∀ v ∈ I, 7 ≤ G.deg v) → (∀ v ∈ I, G.deg v ≤ p v + (W ∩ G.neighbours v).card) →
    (∀ v ∈ I, ∀ x ∈ F, ¬ G.graph.Adj v x) → ∀ v ∈ I, 6 ≤ p v := by
  intro G W I F p hW hFW hF hmin hbound hno v hv
  have h7 : 7 ≤ G.deg v := hmin v hv
  have hsub : W ∩ G.neighbours v ⊆ W \ F := by
    intro x hx
    rw [mem_sdiff]
    constructor
    · exact mem_of_mem_inter_left hx
    · intro hxF
      exact hno v hv x hxF ((G.mem_neighbours v x).mp (mem_of_mem_inter_right hx))
  have hEqF : W ∩ F = F := by
    ext x
    rw [mem_inter]
    constructor
    · intro h
      exact h.2
    · intro hx
      exact ⟨hFW hx, hx⟩
  have hsc : (W \ F).card = W.card - (W ∩ F).card := by rw [card_sdiff, inter_comm W F]
  have hdiff : (W \ F).card ≤ 1 := by
    rw [hsc, hEqF]
    omega
  have hcard : (W ∩ G.neighbours v).card ≤ 1 := (card_le_card hsub).trans hdiff
  have hdeg : G.deg v ≤ p v + 1 := (hbound v hv).trans (Nat.add_le_add_left hcard (p v))
  omega

end PaperFour.ManyFailures

#print axioms PaperFour.ManyFailures.many_failures
