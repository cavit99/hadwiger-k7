import PaperFour.Bundle

namespace PaperFour.InteriorExits
open C21 C21.Graph Finset
open scoped Classical
theorem interior_exits : ∀ (G : Graph) (E W Y : Finset (Fin G.n)), Y ⊆ E → let D := G.boundary E \ W; G.boundary Y \ W ⊆ E ∪ D := by
  intro G E W Y hYE
  change G.boundary Y \ W ⊆ E ∪ (G.boundary E \ W)
  intro v hv
  by_cases hvE : v ∈ E
  · exact Finset.mem_union.mpr (Or.inl hvE)
  · obtain ⟨hvY, hvW⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨_, a, haY, hav⟩ := PaperFour.Bundle.boundary_mem_iff.mp hvY
    have hvBoundary : v ∈ G.boundary E :=
      PaperFour.Bundle.boundary_mem_iff.mpr ⟨hvE, a, hYE haY, hav⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hvBoundary, hvW⟩))

end PaperFour.InteriorExits

#print axioms PaperFour.InteriorExits.interior_exits
