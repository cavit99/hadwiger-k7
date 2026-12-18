import PaperFour.PinnedMinimalInteriorWithoutComponentBound
import PaperFour.TripodSeparations

namespace PaperFour.CriticalSixPinnedInteriorRstSeparations
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_pinned_interior_rst_separations : ∀ (G : Graph) (A B W : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → B.Nonempty → 2 ≤ A.card → (G.boundary A).card = 7 → W ⊆ G.boundary A → W.card = 4 → ∃ E : Finset (Fin G.n), E ⊆ A ∧ 3 ≤ E.card ∧ (G.boundary E).card = 7 ∧ W ⊆ G.boundary E ∧ (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) ∧ (let D := G.boundary E \ W; ∀ P Q : Finset (Fin G.n), P ∪ Q = E ∪ D → D ⊆ P → (∀ u ∈ Q \ P, ∀ v ∈ P \ Q, ¬ G.graph.Adj u v) → ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧ (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card)) := by
  intro G A B W hcritical hconnected hseparated hB hA hboundary hW hWcard
  obtain ⟨E, hEA, hEcard, hEboundary, hWE, hpaths, hlower, hminimal, _⟩ :=
    PaperFour.PinnedMinimalInteriorWithoutComponentBound.pinned_minimal_interior_without_component_bound
      G A B W hcritical hconnected hseparated hB hA hboundary hW
  exact ⟨E, hEA, hEcard, hEboundary, hWE, hpaths,
    PaperFour.TripodSeparations.tripod_separations
      G E W hEboundary hWE hWcard hlower hminimal⟩

end PaperFour.CriticalSixPinnedInteriorRstSeparations

#print axioms PaperFour.CriticalSixPinnedInteriorRstSeparations.critical_six_pinned_interior_rst_separations
