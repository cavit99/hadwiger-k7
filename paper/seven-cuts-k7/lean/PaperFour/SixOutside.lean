import PaperFour

namespace PaperFour.SixOutside
open C21 C21.Graph Finset
open scoped Classical
theorem six_outside : ∀ (G : Graph) (X : Finset (Fin G.n)), KConnected 7 G → X.card = 6 → (Xᶜ : Finset (Fin G.n)).Nonempty := by
  intro G X hG hX
  have hn : 7 < G.n := hG.1
  apply Finset.card_pos.mp
  rw [Finset.card_compl, Fintype.card_fin, hX]
  omega

end PaperFour.SixOutside

#print axioms PaperFour.SixOutside.six_outside
