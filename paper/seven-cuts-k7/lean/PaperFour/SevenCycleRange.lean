import PaperFour

namespace PaperFour.SevenCycleRange
open C21 C21.Graph Finset
open scoped Classical
theorem seven_cycle_range : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 → (∃ z : Fin 7 → Fin G.n, Function.Injective z ∧ (∀ i, z i ∈ T) ∧ (∀ i j : Fin 7, G.graph.Adj (z i) (z j) ↔ (i + 1 = j ∨ j + 1 = i))) → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ (∀ i j, G.graph.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) := by
  intro G T hT hCycle
  obtain ⟨z, hz, hzT, hAdj⟩ := hCycle
  have hsub : (Finset.univ.image z) ⊆ T := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    rw [← hi]
    exact hzT i
  have hcard : (Finset.univ.image z).card = 7 := by
    rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
  have hEq : Finset.univ.image z = T :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (hT.trans hcard.symm))
  refine ⟨z, hz, ?_, hAdj⟩
  intro x
  rw [← hEq]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

end PaperFour.SevenCycleRange

#print axioms PaperFour.SevenCycleRange.seven_cycle_range
