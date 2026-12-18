import PaperFour.SmallCutOrder

namespace PaperFour.MainReduction
open C21 C21.Graph Finset
open scoped Classical
theorem main_reduction : ∀ (G : Graph), G.Critical → (∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) → ¬ (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n)))) → (∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) → (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n)))) → SevenCutConclusion G := by
  intro G hCrit hNone hSome T hcard hcut
  by_contra hmiss
  have hnot : ∀ x, G.neighbours x ≠ T := by
    intro x hx
    exact hmiss ⟨x, hx⟩
  have hK : KConnected 7 G := PaperFour.SmallCutOrder.cut_connected G T hCrit hcut
  exact hNone T hK hcard hcut hnot (hSome T hK hcard hcut hnot)

end PaperFour.MainReduction

#print axioms PaperFour.MainReduction.main_reduction
