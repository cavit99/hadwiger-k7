import PaperFour

namespace PaperFour.SpareNonedges
open C21 C21.Graph Finset
open scoped Classical
theorem spare_nonedges : ∀ (G : Graph) (T A B X Y : Finset (Fin G.n)) (r : Fin G.n), KConnected 7 G → (G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t)) → (X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ r ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = r) → ∀ (x y : Fin 3 → Fin G.n) (C : Fin 3 → Finset (Fin G.n)), (Function.Injective x ∧ Function.Injective y ∧ (∀ u, u ∈ X ↔ ∃ i, x i = u) ∧ (∀ u, u ∈ Y.erase r ↔ ∃ i, y i = u) ∧ (∀ i, (C i) ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v) ∧ (∃ a ∈ (C i), G.graph.Adj (x i) a) ∧ (∃ a ∈ (C i), G.graph.Adj (y i) a)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∃ i, (∃ a ∈ (C i), G.graph.Adj r a)) → ∀ i j, ¬ G.graph.Adj (x i) (y j) := by
  intro G T A B X Y r _ _ hXY x y C hranges i j hadj
  rcases hXY with ⟨_, _, _, _, _, _, _, hcross⟩
  rcases hranges with ⟨_, _, hx, hy, _⟩
  have hxi : x i ∈ X := (hx (x i)).2 ⟨i, rfl⟩
  have hyj : y j ∈ Y.erase r := (hy (y j)).2 ⟨j, rfl⟩
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hyj
  exact hne (hcross (x i) hxi (y j) hmem hadj)

end PaperFour.SpareNonedges

#print axioms PaperFour.SpareNonedges.spare_nonedges
