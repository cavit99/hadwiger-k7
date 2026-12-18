import PaperFour.Bundle

namespace PaperFour.ArmBoundary
open C21 C21.Graph Finset
open scoped Classical
theorem arm_boundary : ∀ (G : Graph) (A X Y S rSet : Finset (Fin G.n)), (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y ∨ z ∈ rSet) → ∀ C : Finset (Fin G.n), C ⊆ A \ S → (∀ x ∈ C, ∀ y ∈ A \ S, G.graph.Adj x y → y ∈ C) → ¬ (∃ u ∈ C, ∃ x ∈ Y \ S, G.graph.Adj u x) → G.boundary C ⊆ S ∪ rSet ∪ X := by
  intro G A X Y S rSet hAdj C hC hClosed hNoY z hz
  obtain ⟨hzC, a, haC, haz⟩ := PaperFour.Bundle.boundary_mem_iff.mp hz
  by_cases hzS : z ∈ S
  · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hzS)))
  have haA : a ∈ A := (mem_sdiff.mp (hC haC)).1
  rcases hAdj a haA z haz with hzA | hzX | hzY | hzR
  · exact (hzC (hClosed a haC z (mem_sdiff.mpr ⟨hzA, hzS⟩) haz)).elim
  · exact mem_union.mpr (Or.inr hzX)
  · exact (hNoY ⟨a, haC, z, mem_sdiff.mpr ⟨hzY, hzS⟩, haz⟩).elim
  · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hzR)))

end PaperFour.ArmBoundary

#print axioms PaperFour.ArmBoundary.arm_boundary
