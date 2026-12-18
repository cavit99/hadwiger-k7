import PaperFour.HeptBags10
import PaperFour.HeptEdges0
import PaperFour.HeptLift0

namespace PaperFour.HeptHost0
open C21 C21.Graph Finset
open scoped Classical
theorem hept_host_0 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z : Finset (Fin G.n)), Function.Injective t → (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) → (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) → (Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ i, t i ∉ Z)) → Disjoint X Y → Disjoint X Z → Disjoint Y Z → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) → (∃ a ∈ X, G.graph.Adj (t 0) a) → (∃ a ∈ Y, G.graph.Adj (t 0) a) → (∃ a ∈ Z, G.graph.Adj (t 0) a) → (∃ a ∈ X, G.graph.Adj (t 1) a) → (∃ a ∈ Y, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 2) a) → (∃ a ∈ Z, G.graph.Adj (t 3) a) → (∃ a ∈ X, G.graph.Adj (t 4) a) → (∃ a ∈ Y, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 5) a) → (∃ a ∈ Z, G.graph.Adj (t 6) a) → (∃ a ∈ X, G.graph.Adj (t 2) a) → (∃ a ∈ Y, G.graph.Adj (t 5) a) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y Z ht hX hY hZ hXY hXZ hYZ hcycle hxy
    h0x h0y h0z h1x h1y h1z h2z h3z h4x h4y h4z h5z h6z h2x h5y
  let B : Fin 10 → Finset (Fin G.n) := fun i =>
    if h : i.val < 7 then {t ⟨i.val, h⟩}
    else if i.val = 7 then X else if i.val = 8 then Y else Z
  have hBags :
      (∀ i, (B i).Nonempty) ∧
      (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) :=
    PaperFour.HeptBags10.hept_bags_10 G t X Y Z ht hX hY hZ hXY hXZ hYZ
  have hEdges := PaperFour.HeptEdges0.hept_edges_0 G t X Y Z ht hcycle hxy
    h0x h0y h0z h1x h1y h1z h2z h3z h4x h4y h4z h5z h6z h2x h5y
  first
  | exact PaperFour.HeptLift0.hept_lift_0 G B hBags.1 hBags.2.1 hBags.2.2 hEdges
  | exact PaperFour.HeptLift0.hept_lift_0 G B hBags hEdges
  | have hNonempty := hBags.1
    have hWithin := hBags.2.1
    have hDisjoint := hBags.2.2
    have hPairs := hEdges
    rcases hPairs with
      ⟨e78, e02, e03, e04, e05, e07, e08, e09,
        e13, e14, e15, e16, e17, e18, e19, e24, e25, e26, e29,
        e35, e36, e39, e46, e47, e48, e49, e59, e69, e27, e58⟩
    first
    | apply PaperFour.HeptLift0.hept_lift_0 (B := B)
    | apply PaperFour.HeptLift0.hept_lift_0 G B
    | apply PaperFour.HeptLift0.hept_lift_0 G.graph B
    | apply PaperFour.HeptLift0.hept_lift_0
    all_goals
      repeat' first | assumption | apply And.intro

end PaperFour.HeptHost0

#print axioms PaperFour.HeptHost0.hept_host_0
