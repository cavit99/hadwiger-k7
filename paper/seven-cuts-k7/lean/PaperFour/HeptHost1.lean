import PaperFour.HeptBags10
import PaperFour.HeptEdges1
import PaperFour.HeptLift1

namespace PaperFour.HeptHost1
open C21 C21.Graph Finset
open scoped Classical
theorem hept_host_1 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z : Finset (Fin G.n)), Function.Injective t → (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) → (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) → (Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ i, t i ∉ Z)) → Disjoint X Y → Disjoint X Z → Disjoint Y Z → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) → (∃ a ∈ X, G.graph.Adj (t 0) a) → (∃ a ∈ Y, G.graph.Adj (t 0) a) → (∃ a ∈ Z, G.graph.Adj (t 0) a) → (∃ a ∈ X, G.graph.Adj (t 1) a) → (∃ a ∈ Y, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 2) a) → (∃ a ∈ Z, G.graph.Adj (t 3) a) → (∃ a ∈ X, G.graph.Adj (t 4) a) → (∃ a ∈ Y, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 5) a) → (∃ a ∈ Z, G.graph.Adj (t 6) a) → (∃ a ∈ X, G.graph.Adj (t 2) a) → (∃ a ∈ X, G.graph.Adj (t 3) a) → (∃ a ∈ X, G.graph.Adj (t 5) a) → (∃ a ∈ X, G.graph.Adj (t 6) a) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y Z ht hX hY hZ hXY hXZ hYZ hcycle hxy
    h0X h0Y h0Z h1X h1Y h1Z h2Z h3Z h4X h4Y h4Z h5Z h6Z h2X h3X h5X h6X
  let B : Fin 10 → Finset (Fin G.n) := fun i =>
    if h : i.val < 7 then {t ⟨i.val, h⟩}
    else if i.val = 7 then X else if i.val = 8 then Y else Z
  have hbags :
      (∀ i, (B i).Nonempty) ∧
      (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) :=
    PaperFour.HeptBags10.hept_bags_10 G t X Y Z ht hX hY hZ hXY hXZ hYZ
  have hnonempty := hbags.1
  have hconnected := hbags.2.1
  have hdisjoint := hbags.2.2
  have hedges := PaperFour.HeptEdges1.hept_edges_1 G t X Y Z ht hcycle hxy
    h0X h0Y h0Z h1X h1Y h1Z h2Z h3Z h4X h4Y h4Z h5Z h6Z h2X h3X h5X h6X
  have hs := hedges
  rcases hs with ⟨e78, e02, e03, e04, e05, e07, e08, e09, e13, e14, e15, e16,
    e17, e18, e19, e24, e25, e26, e29, e35, e36, e39, e46, e47, e48, e49,
    e59, e69, e27, hrest⟩
  first
  | apply PaperFour.HeptLift1.hept_lift_1 G B
  | apply PaperFour.HeptLift1.hept_lift_1 G.graph B
  | apply PaperFour.HeptLift1.hept_lift_1 (G := G) (B := B)
  | apply PaperFour.HeptLift1.hept_lift_1 (G := G.graph) (B := B)
  | apply PaperFour.HeptLift1.hept_lift_1 G t X Y Z
  | apply PaperFour.HeptLift1.hept_lift_1
  all_goals
    first
    | assumption
    | exact B
    | tauto
    | grind

end PaperFour.HeptHost1

#print axioms PaperFour.HeptHost1.hept_host_1
