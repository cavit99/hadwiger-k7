import PaperFour.Bundle

namespace PaperFour.InteriorCut
open C21 C21.Graph Finset
open scoped Classical
theorem interior_cut : ∀ (G : Graph) (E B : Finset (Fin G.n)), G.Separated E B → E.Nonempty → B.Nonempty → PaperFour.Cut G (G.boundary E) := by
  intro G E B hsep hE hB
  rcases hB with ⟨b, hb⟩
  refine ⟨E, hE, ?_, ?_, b, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hvBoundary
    exact (PaperFour.Bundle.boundary_mem_iff.mp hvBoundary).1 hv
  · intro v hv
    exact hv
  · intro hbE
    exact Finset.disjoint_left.mp hsep.1 hbE hb
  · intro hbBoundary
    obtain ⟨_, a, ha, hab⟩ := PaperFour.Bundle.boundary_mem_iff.mp hbBoundary
    exact hsep.2 a ha b hb hab

end PaperFour.InteriorCut

#print axioms PaperFour.InteriorCut.interior_cut
