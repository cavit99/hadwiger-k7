import PaperFour

namespace PaperFour.TwoCharges
open C21 C21.Graph Finset
open scoped Classical
theorem two_charges : ∀ (V : Type) (H : Finset V) (D : V → V → Prop), 
    (∀ x ∈ H, ∃ y ∈ H, D x y) →
    (∀ x ∈ H, ∀ y ∈ H, D x y → ∃ z ∈ H, z ≠ y ∧ D x z) →
    ∀ x ∈ H, 2 ≤ (H.filter (fun y => D x y)).card := by
  intro V H D hEx hTwo x hx
  let S := H.filter (fun y => D x y)
  change 2 ≤ S.card
  have hS (y : V) : y ∈ S ↔ y ∈ H ∧ D x y := by
    simp [S]
  rcases hEx x hx with ⟨y, hy, hDy⟩
  have hyS : y ∈ S := (hS y).2 ⟨hy, hDy⟩
  rcases hTwo x hx y hy hDy with ⟨z, hz, hzne, hDz⟩
  have hzS : z ∈ S := (hS z).2 ⟨hz, hDz⟩
  have hsub : ({y, z} : Finset V) ⊆ S := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hyS
    · rw [Finset.mem_singleton.mp hw]
      exact hzS
  have hpair : ({y, z} : Finset V).card = 2 := Finset.card_pair hzne.symm
  exact (le_of_eq hpair.symm).trans (Finset.card_le_card hsub)

end PaperFour.TwoCharges

#print axioms PaperFour.TwoCharges.two_charges
