import PaperFour.PaletteBoundOnConnectedCut
import PaperFour.Cuts
import PaperFour.Order

namespace PaperFour.PaletteCriticalSixBound
open C21 C21.Graph Finset
open scoped Classical
theorem palette_critical_six_bound : ∀ (G : Graph) (T U : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → PaperFour.Cut G T → T.card ≤ 7 → U ⊆ T → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → U.card + 4 ≤ T.card := by
  classical
  intro G T U hcrit hcut hT hUT hU
  have hnoncomplete : ∃ u v, u ≠ v ∧ ¬ G.graph.Adj u v := by
    obtain ⟨A, hA, _, hboundary, b, hbA, hbT⟩ := hcut
    obtain ⟨a, ha⟩ := hA
    refine ⟨a, b, ?_, ?_⟩
    · intro hab
      exact hbA (hab ▸ ha)
    · intro e
      apply hbT
      apply hboundary
      rw [C21.Graph.boundary]
      first
      | exact (mem_vertexBoundary G.graph A b).2 ⟨hbA, a, ha, e⟩
      | exact (PaperFour.mem_vertexBoundary G.graph A b).2 ⟨hbA, a, ha, e⟩
      | simpa [vertexBoundary, hbA] using
          (show ∃ x ∈ A, G.graph.Adj x b from ⟨a, ha, e⟩)
      | simpa [vertexBoundary, hbA] using
          (show ∃ x ∈ A, G.graph.Adj b x from ⟨a, ha, e.symm⟩)
  have hconn : KConnected 7 G :=
    (PaperFour.Order.noncomplete_order G hcrit hnoncomplete).1
  exact PaperFour.PaletteBoundOnConnectedCut.palette_bound_on_connected_cut
    G 6 T U (by decide) hcrit hconn hcut hT hUT hU

end PaperFour.PaletteCriticalSixBound

#print axioms PaperFour.PaletteCriticalSixBound.palette_critical_six_bound
