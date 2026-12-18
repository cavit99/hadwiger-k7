import PaperFour.DenseReduction
import PaperFour.AlphaSplit

namespace PaperFour.DenseBranch
open C21 C21.Graph Finset
open scoped Classical
theorem dense_branch : ∀ (G : Graph) (T : Finset (Fin G.n)), G.Critical → KConnected 7 G → T.card = 7 →
    PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) →
    (∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T, Within G.graph (fun z => z ∉ T) a b ∨
      Within G.graph (fun z => z ∉ T) a c ∨ Within G.graph (fun z => z ∉ T) b c) →
    ¬ (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, G.graphᶜ.Adj x y → G.graphᶜ.Adj y z → ¬ G.graphᶜ.Adj z x) ∧
    (∀ I ⊆ T, G.graphᶜ.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 4) := by
  intro G T hCritical hConnected hCard hCut hNeighbours hWithin hNoTriple
  exact PaperFour.DenseReduction.dense_reduction G T
    hCritical hConnected hCard hCut hNeighbours hWithin
    ((PaperFour.AlphaSplit.alpha_split G T).mp hNoTriple)

end PaperFour.DenseBranch

#print axioms PaperFour.DenseBranch.dense_branch
