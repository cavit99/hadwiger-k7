import PaperFour.DenseHasTriple
import Section6Pilot.StableNoTriple

namespace Section6Pilot.PaperFourMain
open C21 C21.Graph Finset
open scoped Classical

/-- Complete Paper 4 Main Theorem (`thm:main` — 7-cut theorem):
Every 7-cut of a 7-contraction-critical graph `G` is the neighbourhood of a vertex of degree 7,
conditional only on the explicit published literature premises in `PaperFour.DenseLiterature.Literature G`. -/
theorem paper4_seven_cut_theorem (G : Graph) (lit : PaperFour.DenseLiterature.Literature G)
    (crit : SevenColour.CriticalAt 6 G) :
    PaperFour.SevenCutConclusion G :=
  Section6Pilot.StableNoTriple.seven_cut_from_dense_branch G lit.route crit
    (PaperFour.DenseHasTriple.dense_has_triple G lit crit)

/-- Complete Paper 4 Main Theorem + Both Corollaries (`thm:main`, `cor:8conn`, `cor:contraction`):
1. Every 7-cut of a 7-contraction-critical graph `G` is a vertex neighbourhood.
2. If `δ(G) ≥ 8`, then `G` is 8-connected.
3. For noncomplete `G` and any edge `e = xy`, `G / e` is 7-connected iff `x, y` have no common neighbour of degree 7. -/
theorem paper4_both_corollaries (G : Graph) (lit : PaperFour.DenseLiterature.Literature G)
    (crit : G.Critical) :
    PaperFour.SevenCutConclusion G ∧
    ((∀ v, 8 ≤ G.deg v) → KConnected 8 G) ∧
    ((∃ u v, u ≠ v ∧ ¬ G.graph.Adj u v) →
      ∀ x y : Fin G.n, ∀ e : G.graph.Adj x y,
        KConnected 7 (edgeContraction e) ↔ ¬ ∃ v, G.graph.Adj v x ∧ G.graph.Adj v y ∧ G.deg v = 7) :=
  Section6Pilot.StableNoTriple.both_corollaries_from_dense_branch G lit.route crit
    (PaperFour.DenseHasTriple.dense_has_triple G lit crit)

#print axioms paper4_seven_cut_theorem
#print axioms paper4_both_corollaries
end Section6Pilot.PaperFourMain
