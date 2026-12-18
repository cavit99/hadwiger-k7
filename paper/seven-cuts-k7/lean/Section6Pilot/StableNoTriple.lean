import PaperFour.RouteLiterature
import PaperFour.CriticalSixTwoInteriorDataFromCertifiedWeb
import PaperFour.StableFourTriples
import PaperFour.StablePairTransfer
import PaperFour.StableNoIntersecting
import PaperFour.SevenCutAssembleCriticalAt
import PaperFour.BothCorollaries
import Section6Pilot.NoDisjointTriples

namespace Section6Pilot.StableNoTriple
open C21 C21.Graph Finset
open scoped Classical

/-- Complete Paper 4 Stable Branch (`cor:half1` / `noTriple`):
no nontrivial 7-cut `T` of a 7-contraction-critical graph `G` contains a stable triple.
Combines Section 5 (`StableFourTriples`, `StablePairTransfer`, `StableNoIntersecting`)
and Section 6 (`NoDisjointTriples`) under `PaperFour.RouteLiterature.Literature G`. -/
theorem stable_no_triple (G : Graph) (lit : PaperFour.RouteLiterature.Literature G)
    (crit : SevenColour.CriticalAt 6 G) :
    ∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
      (∀ v, G.neighbours v ≠ T) →
      ¬ (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) := by
  intro T conn card cut nontriv hex
  obtain ⟨A, B, sep, hA3, hB3, outside, _, _, _, _, _, _⟩ :=
    PaperFour.CriticalSixTwoInteriorDataFromCertifiedWeb.critical_six_two_interior_data_from_certified_web
      G T crit conn card cut nontriv lit.web lit.four
  have hA2 : 2 ≤ A.card := by omega
  have hB2 : 2 ≤ B.card := by omega
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  let slit : Section6Pilot.Route.Literature G := ⟨lit.web, lit.euler, lit.four, lit.rst⟩
  have hinter : ∀ U V : Finset (Fin G.n), U ⊆ T → V ⊆ T → U.card = 3 → V.card = 3 →
      G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑V : Set (Fin G.n)) →
      ¬ Disjoint U V := by
    intro U V hu hv cu cv su sv hdis
    exact Section6Pilot.CutCensus.no_disjoint_triples
      slit crit conn cut sep outside hA2 hB2 card U V hu hv cu cv hdis su sv
  have hsquare : PaperFour.RouteLiterature.NoComplementSquare G T :=
    PaperFour.StableFourTriples.stable_four_triples_no_square
      G T A B lit crit conn card sep hA2 hB2 outside hinter
  have htransfer : PaperFour.RouteLiterature.PairTransfer G T A B :=
    PaperFour.StablePairTransfer.stable_pair_transfer
      G T A B crit conn card sep hAne hBne outside hinter hsquare
  exact PaperFour.StableNoIntersecting.stable_no_intersecting
    G T A B lit crit conn card sep hA2 hB2 outside hinter hsquare htransfer hex

/-- Paper 4 main 7-cut theorem with the Stable Branch completely discharged
(only the Dense Branch `hasTriple` remains). -/
theorem seven_cut_from_dense_branch (G : Graph) (lit : PaperFour.RouteLiterature.Literature G)
    (crit : SevenColour.CriticalAt 6 G)
    (hasTriple : ∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
      (∀ v, G.neighbours v ≠ T) →
      ∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) :
    PaperFour.SevenCutConclusion G :=
  PaperFour.SevenCutAssembleCriticalAt.seven_cut_assemble_critical_at
    G crit (stable_no_triple G lit crit) hasTriple

/-- Paper 4 main 7-cut theorem and both corollaries with the Stable Branch completely discharged
(only the Dense Branch `hasTriple` remains). -/
theorem both_corollaries_from_dense_branch (G : Graph) (lit : PaperFour.RouteLiterature.Literature G)
    (crit : G.Critical)
    (hasTriple : ∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
      (∀ x, G.neighbours x ≠ T) →
      ∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) :
    PaperFour.SevenCutConclusion G ∧
    ((∀ v, 8 ≤ G.deg v) → KConnected 8 G) ∧
    ((∃ u v, u ≠ v ∧ ¬ G.graph.Adj u v) →
      ∀ x y : Fin G.n, ∀ e : G.graph.Adj x y,
        KConnected 7 (edgeContraction e) ↔ ¬ ∃ v, G.graph.Adj v x ∧ G.graph.Adj v y ∧ G.deg v = 7) :=
  PaperFour.BothCorollaries.both_corollaries
    G crit (stable_no_triple G lit crit) hasTriple

#print axioms stable_no_triple
#print axioms seven_cut_from_dense_branch
#print axioms both_corollaries_from_dense_branch
end Section6Pilot.StableNoTriple
