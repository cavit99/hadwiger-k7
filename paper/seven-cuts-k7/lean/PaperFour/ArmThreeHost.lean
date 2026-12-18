import PaperFour.ArmThree

namespace PaperFour.ArmThreeHost
open C21 C21.Graph Finset
open scoped Classical
theorem arm_three_host : ∀ (G : Graph) (A X Y rSet : Finset (Fin G.n)), KConnected 7 G → 3 ≤ A.card → X.card = 3 → Y.card = 3 → rSet.card ≤ 1 → Disjoint A X → Disjoint A Y → (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y ∨ z ∈ rSet) → Disjoint X Y → ∃ (x y : Fin 3 → Fin G.n) (C : Fin 3 → Finset (Fin G.n)), Function.Injective x ∧ Function.Injective y ∧ (∀ u, u ∈ X ↔ ∃ i, x i = u) ∧ (∀ u, u ∈ Y ↔ ∃ i, y i = u) ∧ (∀ i, (C i) ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v) ∧ (∃ a ∈ (C i), G.graph.Adj (x i) a) ∧ (∃ a ∈ (C i), G.graph.Adj (y i) a)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) := by
  intro G A X Y rSet hconn hA hX hY hr hAX hAY hAdj hXY
  let H : SimpleGraph (Fin G.n) :=
    { Adj := fun u v => G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)
      symm := by
        constructor
        intro u v h
        exact ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩
      loopless := by
        constructor
        intro u h
        have huu : ¬ G.graph.Adj u u := by simp
        exact huu h.1 }
  have hH (u v : Fin G.n) :
      H.Adj u v ↔ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A) := Iff.rfl
  exact PaperFour.ArmThree.arm_three G A X Y rSet
    hconn hA hX hY hr hAX hAY hAdj H hH hXY

end PaperFour.ArmThreeHost

#print axioms PaperFour.ArmThreeHost.arm_three_host
