import PaperFour.HeptBags11
import PaperFour.HeptEdges2
import PaperFour.HeptLift2

namespace PaperFour.HeptHost2
open C21 C21.Graph Finset
open scoped Classical
theorem hept_host_2 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z W : Finset (Fin G.n)), Function.Injective t → (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) → (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) → (Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ i, t i ∉ Z)) → (W.Nonempty ∧ (∀ u ∈ W, ∀ v ∈ W, Within G.graph (fun z => z ∈ W) u v) ∧ (∀ i, t i ∉ W)) → Disjoint X Y → Disjoint X Z → Disjoint X W → Disjoint Y Z → Disjoint Y W → Disjoint Z W → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) → (∃ a ∈ Z, ∃ b ∈ W, G.graph.Adj a b) → (∃ a ∈ X, G.graph.Adj (t 0) a) → (∃ a ∈ Y, G.graph.Adj (t 0) a) → (∃ a ∈ Z, G.graph.Adj (t 0) a) → (∃ a ∈ W, G.graph.Adj (t 0) a) → (∃ a ∈ X, G.graph.Adj (t 1) a) → (∃ a ∈ Y, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 1) a) → (∃ a ∈ W, G.graph.Adj (t 1) a) → (∃ a ∈ X, G.graph.Adj (t 4) a) → (∃ a ∈ Y, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 4) a) → (∃ a ∈ W, G.graph.Adj (t 4) a) → (∃ a ∈ X, G.graph.Adj (t 2) a) → (∃ a ∈ Z, G.graph.Adj (t 2) a) → (∃ a ∈ Y, G.graph.Adj (t 3) a) → (∃ a ∈ W, G.graph.Adj (t 3) a) → (∃ a ∈ X, G.graph.Adj (t 5) a) → (∃ a ∈ Z, G.graph.Adj (t 5) a) → (∃ a ∈ Y, G.graph.Adj (t 6) a) → (∃ a ∈ W, G.graph.Adj (t 6) a) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y Z W ht hX hY hZ hW dXY dXZ dXW dYZ dYW dZW hc
    hXY hZW h0X h0Y h0Z h0W h1X h1Y h1Z h1W h4X h4Y h4Z h4W
    h2X h2Z h3Y h3W h5X h5Z h6Y h6W
  let B : Fin 11 → Finset (Fin G.n) := fun i =>
    if h : i.val < 7 then {t ⟨i.val, h⟩}
    else if i.val = 7 then X else if i.val = 8 then Y else if i.val = 9 then Z else W
  have hB := PaperFour.HeptBags11.hept_bags_11 G t X Y Z W ht hX hY hZ hW
    dXY dXZ dXW dYZ dYW dZW
  refine PaperFour.HeptLift2.hept_lift_2 G B hB.1 hB.2.1 hB.2.2 ?_
  first
  | apply (PaperFour.HeptEdges2.hept_edges_2 G t X Y Z W) <;>
      repeat' (first | assumption | rfl | apply And.intro)
    done
  | apply (PaperFour.HeptEdges2.hept_edges_2 G t X Y Z W B) <;>
      repeat' (first | assumption | rfl | apply And.intro)
    done
  | apply PaperFour.HeptEdges2.hept_edges_2 <;>
      repeat' (first | assumption | rfl | apply And.intro)
    done

end PaperFour.HeptHost2

#print axioms PaperFour.HeptHost2.hept_host_2
