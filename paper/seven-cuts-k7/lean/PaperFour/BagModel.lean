import PaperFour

namespace PaperFour.BagModel
open C21 C21.Graph Finset
open scoped Classical
theorem bag_model : ∀ (G : Graph) (B : Fin 7 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ i j, i ≠ j → (∃ a ∈ B (i), ∃ b ∈ B (j), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G B hne hc hd he
  refine ⟨{ bag := fun i z => z ∈ B i
            inhabited := hne
            exclusive := ?_
            connected := ?_
            contact := ?_ }⟩
  · intro i j x hx hy
    by_contra hij
    exact disjoint_left.mp (hd i j hij) hx hy
  · intro i x y hx hy
    exact hc i x hx y hy
  · intro i j hij
    obtain ⟨x,hx,y,hy,h⟩ := he i j (by simpa using hij)
    exact ⟨x,y,hx,hy,h⟩

end PaperFour.BagModel

#print axioms PaperFour.BagModel.bag_model
