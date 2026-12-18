import PaperFour.Bundle

namespace PaperFour.SideBoundary
open C21 C21.Graph Finset
open scoped Classical
theorem side_boundary : ∀ (G : Graph) (T A B : Finset (Fin G.n)), G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t) → G.boundary A = T ∧ G.boundary B = T := by
  intro G T A B h
  rcases h with ⟨hsep, _, _, hT, _, _, hA, hB⟩
  rcases hsep with ⟨_, hanti⟩
  constructor
  · ext v
    constructor
    · intro hv
      obtain ⟨hvA, a, ha, hav⟩ := Bundle.boundary_mem_iff.mp hv
      refine (hT v).mpr ⟨hvA, ?_⟩
      intro hvB
      exact hanti a ha v hvB hav
    · intro hv
      obtain ⟨hvA, _⟩ := (hT v).mp hv
      exact Bundle.boundary_mem_iff.mpr ⟨hvA, hA v hv⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨hvB, b, hb, hbv⟩ := Bundle.boundary_mem_iff.mp hv
      refine (hT v).mpr ⟨?_, hvB⟩
      intro hvA
      exact hanti v hvA b hb hbv.symm
    · intro hv
      obtain ⟨_, hvB⟩ := (hT v).mp hv
      exact Bundle.boundary_mem_iff.mpr ⟨hvB, hB v hv⟩

end PaperFour.SideBoundary

#print axioms PaperFour.SideBoundary.side_boundary
