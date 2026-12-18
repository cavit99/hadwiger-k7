import PaperFour.PackingCut
import PaperFour.ArmMengerInput
import C21.Linkage

namespace PaperFour.ArmPacking
open C21 C21.Graph Finset
open scoped Classical
theorem arm_packing : ∀ (G : Graph) (A X Y rSet : Finset (Fin G.n)), KConnected 7 G → 3 ≤ A.card → X.card = 3 → Y.card = 3 → rSet.card ≤ 1 → Disjoint A X → Disjoint A Y → (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y ∨ z ∈ rSet) → ∀ H : SimpleGraph (Fin G.n), (∀ u v, H.Adj u v ↔ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) → ∃ P : C21.Linkage.Packing H (A ∪ X ∪ Y) X Y 3, (∀ i, C21.Linkage.Trimmed (P.route i) X Y) := by
  intro G A X Y rSet hconn hA hX hY hr hAX hAY hAdj H hH
  refine C21.Linkage.menger_paths H (A ∪ X ∪ Y) X Y 3 ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
  · intro y hy
    exact Finset.mem_union.mpr (Or.inr hy)
  · apply PaperFour.PackingCut.packing_cut G (A ∪ X ∪ Y) X Y 3 H
    intro S hS
    have hSle : S.card ≤ 2 := Nat.le_of_lt_succ hS
    exact PaperFour.ArmMengerInput.arm_menger_input G A X Y S rSet
      hconn hA hX hY hr hAX hAY hSle hAdj H hH

end PaperFour.ArmPacking

#print axioms PaperFour.ArmPacking.arm_packing
