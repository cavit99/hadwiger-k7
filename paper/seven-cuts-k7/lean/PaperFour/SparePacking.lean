import PaperFour.SpareDegree
import PaperFour.ArmThreePlus

namespace PaperFour.SparePacking
open C21 C21.Graph Finset
open scoped Classical
theorem spare_packing : ∀ (G : Graph) (T A B X Y : Finset (Fin G.n)) (r : Fin G.n), KConnected 7 G → (G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t)) → (X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ r ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = r) → ∃ (x y : Fin 3 → Fin G.n) (C : Fin 3 → Finset (Fin G.n)), Function.Injective x ∧ Function.Injective y ∧ (∀ u, u ∈ X ↔ ∃ i, x i = u) ∧ (∀ u, u ∈ Y.erase r ↔ ∃ i, y i = u) ∧ (∀ i, (C i) ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v) ∧ (∃ a ∈ (C i), G.graph.Adj (x i) a) ∧ (∃ a ∈ (C i), G.graph.Adj (y i) a)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∃ i, (∃ a ∈ (C i), G.graph.Adj r a) := by
  classical
  intro G T A B X Y r hG hSides hSplit
  obtain ⟨hNbr, hAX, hAY, hErase⟩ :=
    PaperFour.SpareDegree.spare_degree G T A B X Y r hG hSides hSplit
  obtain ⟨_, hA, _, _, hConnA, _, hSeesA, _⟩ := hSides
  obtain ⟨hX, _, hXY, hUnion, _, _, hrY, _⟩ := hSplit
  have hDisj : Disjoint X (Y.erase r) := by
    apply Finset.disjoint_left.mpr
    intro v hvX hvY
    exact Finset.disjoint_left.mp hXY hvX (Finset.mem_of_mem_erase hvY)
  have hrT : r ∈ T := by
    rw [← hUnion]
    exact Finset.mem_union.mpr (Or.inr hrY)
  obtain ⟨a, ha, har⟩ := hSeesA r hrT
  exact PaperFour.ArmThreePlus.arm_three_plus G A X (Y.erase r) {r}
    hG hA hX hErase (by simp) hAX hAY hNbr hDisj hConnA r ⟨a, ha, har.symm⟩

end PaperFour.SparePacking

#print axioms PaperFour.SparePacking.spare_packing
