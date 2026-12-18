import PaperFour.ArmExtend
import PaperFour.ArmThreeHost

namespace PaperFour.ArmThreePlus
open C21 C21.Graph Finset
open scoped Classical
theorem arm_three_plus : ∀ (G : Graph) (A X Y rSet : Finset (Fin G.n)), KConnected 7 G → 3 ≤ A.card → X.card = 3 → Y.card = 3 → rSet.card ≤ 1 → Disjoint A X → Disjoint A Y → (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y ∨ z ∈ rSet) → Disjoint X Y → (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → ∀ r : Fin G.n, (∃ a ∈ A, G.graph.Adj r a) → ∃ (x y : Fin 3 → Fin G.n) (C : Fin 3 → Finset (Fin G.n)), Function.Injective x ∧ Function.Injective y ∧ (∀ u, u ∈ X ↔ ∃ i, x i = u) ∧ (∀ u, u ∈ Y ↔ ∃ i, y i = u) ∧ (∀ i, (C i) ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v) ∧ (∃ a ∈ (C i), G.graph.Adj (x i) a) ∧ (∃ a ∈ (C i), G.graph.Adj (y i) a)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∃ i, (∃ a ∈ (C i), G.graph.Adj r a) := by
  intro G A X Y rSet hconn hAcard hXcard hYcard hrCard hAX hAY hboundary hXY hA r hr
  obtain ⟨x, y, C, hx, hy, hxRange, hyRange, hC, hCdisj⟩ :=
    PaperFour.ArmThreeHost.arm_three_host G A X Y rSet
      hconn hAcard hXcard hYcard hrCard hAX hAY hboundary hXY
  obtain ⟨D, hD, hDdisj, hrD⟩ :=
    PaperFour.ArmExtend.arm_extend G A x y C hA ⟨hC, hCdisj⟩ r hr
  exact ⟨x, y, D, hx, hy, hxRange, hyRange, hD, hDdisj, hrD⟩

end PaperFour.ArmThreePlus

#print axioms PaperFour.ArmThreePlus.arm_three_plus
