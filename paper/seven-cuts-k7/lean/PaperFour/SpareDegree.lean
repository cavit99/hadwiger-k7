import PaperFour.SideBoundary
import PaperFour.Bundle

namespace PaperFour.SpareDegree
open C21 C21.Graph Finset
open scoped Classical
theorem spare_degree : ∀ (G : Graph) (T A B X Y : Finset (Fin G.n)) (r : Fin G.n), KConnected 7 G → (G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t)) → (X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ r ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = r) → (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y.erase r ∨ z ∈ ({r} : Finset (Fin G.n))) ∧ Disjoint A X ∧ Disjoint A (Y.erase r) ∧ (Y.erase r).card = 3 := by
  classical
  intro G T A B X Y r hK hSides hSplit
  have hBoundary := (PaperFour.SideBoundary.side_boundary G T A B hSides).1
  have hOutside := hSides.2.2.2.1
  rcases hSplit with ⟨_, hY, _, hUnion, _, _, hr, _⟩
  have hXT : X ⊆ T := by
    intro x hx
    rw [← hUnion]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hYT : Y ⊆ T := by
    intro y hy
    rw [← hUnion]
    exact Finset.mem_union.mpr (Or.inr hy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha z haz
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · have hzT : z ∈ T := by
        rw [← hBoundary]
        exact PaperFour.Bundle.boundary_mem_iff.mpr ⟨hzA, a, ha, haz⟩
      rw [← hUnion] at hzT
      rcases Finset.mem_union.mp hzT with hzX | hzY
      · exact Or.inr (Or.inl hzX)
      · by_cases hzr : z = r
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr hzr)))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hzr, hzY⟩)))
  · apply Finset.disjoint_left.mpr
    intro x hxA hxX
    exact ((hOutside x).mp (hXT hxX)).1 hxA
  · apply Finset.disjoint_left.mpr
    intro y hyA hyErase
    exact ((hOutside y).mp (hYT (Finset.mem_erase.mp hyErase).2)).1 hyA
  · rw [Finset.card_erase_of_mem hr, hY]

end PaperFour.SpareDegree

#print axioms PaperFour.SpareDegree.spare_degree
