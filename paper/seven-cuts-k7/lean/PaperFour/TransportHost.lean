import PaperFour.Bundle
import C21.Linkage

namespace PaperFour.TransportHost
open C21 C21.Graph Finset
open scoped Classical
theorem transport_host : ∀ (G : Graph) (A E : Finset (Fin G.n)), E ⊆ A → (G.boundary A).card = 7 → (G.boundary E).card = 7 → G.boundary E ⊆ ((A \ E) ∪ G.boundary A) ∧ Disjoint E ((A \ E) ∪ G.boundary A) := by
  classical
  intro G A E hEA _ _
  constructor
  · intro v hv
    obtain ⟨hvE, e, he, hev⟩ := PaperFour.Bundle.boundary_mem_iff.mp hv
    by_cases hvA : v ∈ A
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hvA, hvE⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (PaperFour.Bundle.boundary_mem_iff.mpr ⟨hvA, e, hEA he, hev⟩))
  · apply Finset.disjoint_left.mpr
    intro v hvE hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (Finset.mem_sdiff.mp hv).2 hvE
    · exact (PaperFour.Bundle.boundary_mem_iff.mp hv).1 (hEA hvE)

end PaperFour.TransportHost

#print axioms PaperFour.TransportHost.transport_host
