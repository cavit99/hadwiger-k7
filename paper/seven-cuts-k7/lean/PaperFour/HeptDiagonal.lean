import PaperFour.HeptHost2

namespace PaperFour.HeptDiagonal
open C21 C21.Graph Finset
open scoped Classical
theorem hept_diagonal : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z W : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → split Z W → Disjoint (X ∪ Y) (Z ∪ W) → (((∃ a ∈ X, G.graph.Adj (t 2) a) ∧ (∃ a ∈ X, G.graph.Adj (t 5) a)) ∧ ((∃ a ∈ Y, G.graph.Adj (t 3) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 6) a))) → (((∃ a ∈ Z, G.graph.Adj (t 2) a) ∧ (∃ a ∈ Z, G.graph.Adj (t 5) a)) ∧ ((∃ a ∈ W, G.graph.Adj (t 3) a) ∧ (∃ a ∈ W, G.graph.Adj (t 6) a))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y Z W ht hc
  dsimp only
  rintro ⟨hX, hY, hdXY, heXY, hbXY, _⟩ ⟨hZ, hW, hdZW, heZW, hbZW, _⟩
    hcross ⟨⟨hX2, hX5⟩, ⟨hY3, hY6⟩⟩ ⟨⟨hZ2, hZ5⟩, ⟨hW3, hW6⟩⟩
  obtain ⟨hdX, hdY⟩ := Finset.disjoint_union_left.mp hcross
  obtain ⟨hdXZ, hdXW⟩ := Finset.disjoint_union_right.mp hdX
  obtain ⟨hdYZ, hdYW⟩ := Finset.disjoint_union_right.mp hdY
  obtain ⟨hX0, hY0⟩ := hbXY 0 (by simp)
  obtain ⟨hZ0, hW0⟩ := hbZW 0 (by simp)
  obtain ⟨hX1, hY1⟩ := hbXY 1 (by simp)
  obtain ⟨hZ1, hW1⟩ := hbZW 1 (by simp)
  obtain ⟨hX4, hY4⟩ := hbXY 4 (by simp)
  obtain ⟨hZ4, hW4⟩ := hbZW 4 (by simp)
  exact PaperFour.HeptHost2.hept_host_2 G t X Y Z W ht hX hY hZ hW
    hdXY hdXZ hdXW hdYZ hdYW hdZW hc heXY heZW
    hX0 hY0 hZ0 hW0 hX1 hY1 hZ1 hW1 hX4 hY4 hZ4 hW4
    hX2 hZ2 hY3 hW3 hX5 hZ5 hY6 hW6

end PaperFour.HeptDiagonal

#print axioms PaperFour.HeptDiagonal.hept_diagonal
