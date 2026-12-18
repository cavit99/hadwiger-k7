import PaperFour.SideDegrees

namespace PaperFour.SixFull
open C21 C21.Graph Finset
open scoped Classical
theorem six_full : ∀ (G : Graph) (X : Finset (Fin G.n)), KConnected 7 G → X.card = 6 → (∀ x ∈ X, ∃ z ∈ Xᶜ, G.graph.Adj x z) := by
  classical
  intro G X hK hX x hx
  by_contra h
  have hsub : G.neighbours x ⊆ X := by
    intro z hz
    by_contra hzX
    refine h ⟨z, Finset.mem_compl.mpr hzX, ?_⟩
    first
    | simpa [C21.Graph.neighbours] using hz
    | simpa [C21.Graph.neighbours, C21.Graph.graph] using hz
    | apply G.graph.symm
      simpa [C21.Graph.neighbours, C21.Graph.graph] using hz
    | exact?
  have hle := Finset.card_le_card hsub
  have hdeg := PaperFour.SideDegrees.deg_ge_seven G hK x
  have hcard : 7 ≤ (G.neighbours x).card := by
    first
    | exact hdeg
    | simpa [C21.Graph.deg, C21.Graph.neighbours] using hdeg
    | exact?
  omega

end PaperFour.SixFull

#print axioms PaperFour.SixFull.six_full
