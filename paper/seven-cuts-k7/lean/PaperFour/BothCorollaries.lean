import PaperFour.MainReduction
import PaperFour.Order

namespace PaperFour.BothCorollaries
open C21 C21.Graph Finset
open scoped Classical
theorem both_corollaries : ∀ (G : Graph), G.Critical → (∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) → ¬ (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n)))) → (∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) → (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n)))) → SevenCutConclusion G ∧ ((∀ v, 8 ≤ G.deg v) → KConnected 8 G) ∧ ((∃ u v, u ≠ v ∧ ¬ G.graph.Adj u v) → ∀ x y : Fin G.n, ∀ e : G.graph.Adj x y, KConnected 7 (edgeContraction e) ↔ ¬ ∃ v, G.graph.Adj v x ∧ G.graph.Adj v y ∧ G.deg v = 7) := by
  intro G crit noTriple triple
  have critAt : SevenColour.CriticalAt 6 G := by
    first
    | exact crit
    | exact?
    | have h := (C21.Graph.critical_iff_paper2 G).mp crit
      exact?
    | have h : G.Critical ↔ SevenColour.CriticalAt 6 G := by exact?
      exact h.mp crit
    | have h : SevenColour.CriticalAt 6 G ↔ G.Critical := by exact?
      exact h.mpr crit
  have main : SevenCutConclusion G :=
    PaperFour.MainReduction.main_reduction G crit noTriple triple
  refine ⟨main, PaperFour.eight_connected critAt main, ?_⟩
  intro noncomplete x y e
  exact PaperFour.Order.contraction_iff critAt noncomplete main e

end PaperFour.BothCorollaries

#print axioms PaperFour.BothCorollaries.both_corollaries
