import PaperFour.SideComponent
import PaperFour.NoFive
import PaperFour.ComplementCut

namespace PaperFour.DenseReduction
open C21 C21.Graph Finset
open scoped Classical
theorem dense_reduction : ∀ (G : Graph) (T : Finset (Fin G.n)), G.Critical → KConnected 7 G → T.card = 7 →
    PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) →
    (∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T, Within G.graph (fun z => z ∉ T) a b ∨
      Within G.graph (fun z => z ∉ T) a c ∨ Within G.graph (fun z => z ∉ T) b c) →
    (∀ U ⊆ T, G.graph.IsIndepSet (↑U : Set (Fin G.n)) → U.card ≤ 2) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, G.graphᶜ.Adj x y → G.graphᶜ.Adj y z → ¬ G.graphᶜ.Adj z x) ∧
    (∀ I ⊆ T, G.graphᶜ.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 4) := by
  intro G T hCritical hKConnected hCard hCut hNeighbours hWithin hIndep
  rcases PaperFour.SideComponent.component_sides G T hCritical hKConnected hCard hCut
      hNeighbours hWithin with ⟨A, B, hSides⟩
  exact PaperFour.ComplementCut.complement_cut G T hIndep
    (PaperFour.NoFive.no_five_clique G T A B hCritical hKConnected hCard hSides)

end PaperFour.DenseReduction

#print axioms PaperFour.DenseReduction.dense_reduction
