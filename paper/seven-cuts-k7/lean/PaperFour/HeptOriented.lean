import PaperFour.HeptSwap
import PaperFour.HeptDiagonal

namespace PaperFour.HeptOriented
open C21 C21.Graph Finset
open scoped Classical
theorem hept_oriented : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z W : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → split Z W → Disjoint (X ∪ Y) (Z ∪ W) → ((((∃ a ∈ X, G.graph.Adj (t 2) a) ∧ (∃ a ∈ X, G.graph.Adj (t 5) a)) ∧ ((∃ a ∈ Y, G.graph.Adj (t 3) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 6) a))) ∨ (((∃ a ∈ Y, G.graph.Adj (t 2) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 5) a)) ∧ ((∃ a ∈ X, G.graph.Adj (t 3) a) ∧ (∃ a ∈ X, G.graph.Adj (t 6) a)))) → ((((∃ a ∈ Z, G.graph.Adj (t 2) a) ∧ (∃ a ∈ Z, G.graph.Adj (t 5) a)) ∧ ((∃ a ∈ W, G.graph.Adj (t 3) a) ∧ (∃ a ∈ W, G.graph.Adj (t 6) a))) ∨ (((∃ a ∈ W, G.graph.Adj (t 2) a) ∧ (∃ a ∈ W, G.graph.Adj (t 5) a)) ∧ ((∃ a ∈ Z, G.graph.Adj (t 3) a) ∧ (∃ a ∈ Z, G.graph.Adj (t 6) a)))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y Z W ht hc
  dsimp only
  intro hXY hZW hd hleft hright
  rcases hleft with hl | hl <;> rcases hright with hr | hr
  · exact PaperFour.HeptDiagonal.hept_diagonal G t X Y Z W ht hc hXY hZW hd hl hr
  · have hWZ := PaperFour.HeptSwap.hept_swap G t Z W hZW
    have hd' : Disjoint (X ∪ Y) (W ∪ Z) := by
      rw [Finset.union_comm W Z]
      exact hd
    exact PaperFour.HeptDiagonal.hept_diagonal G t X Y W Z ht hc hXY hWZ hd' hl hr
  · have hYX := PaperFour.HeptSwap.hept_swap G t X Y hXY
    have hd' : Disjoint (Y ∪ X) (Z ∪ W) := by
      rw [Finset.union_comm Y X]
      exact hd
    exact PaperFour.HeptDiagonal.hept_diagonal G t Y X Z W ht hc hYX hZW hd' hl hr
  · have hYX := PaperFour.HeptSwap.hept_swap G t X Y hXY
    have hWZ := PaperFour.HeptSwap.hept_swap G t Z W hZW
    have hd' : Disjoint (Y ∪ X) (W ∪ Z) := by
      rw [Finset.union_comm Y X, Finset.union_comm W Z]
      exact hd
    exact PaperFour.HeptDiagonal.hept_diagonal G t Y X W Z ht hc hYX hWZ hd' hl hr

end PaperFour.HeptOriented

#print axioms PaperFour.HeptOriented.hept_oriented
