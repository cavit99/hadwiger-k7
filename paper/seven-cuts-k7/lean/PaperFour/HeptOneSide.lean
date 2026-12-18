import PaperFour.HeptSwap
import PaperFour.HeptReflect
import PaperFour.HeptReverse
import PaperFour.HeptSeparate
import PaperFour.HeptTogether

namespace PaperFour.HeptOneSide
open C21 C21.Graph Finset
open scoped Classical
theorem hept_one_side : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z W : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → split Z W → Disjoint (X ∪ Y) (Z ∪ W) → (((∃ a ∈ X, G.graph.Adj (t 2) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 5) a)) ∨ ((∃ a ∈ Y, G.graph.Adj (t 2) a) ∧ (∃ a ∈ X, G.graph.Adj (t 5) a)) ∨ ((∃ a ∈ X, G.graph.Adj (t 3) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 6) a)) ∨ ((∃ a ∈ Y, G.graph.Adj (t 3) a) ∧ (∃ a ∈ X, G.graph.Adj (t 6) a)) ∨ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a)) ∨ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ Y, G.graph.Adj (t i) a))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y Z W ht hc
  dsimp only
  intro hXY hZW hd hcases
  have hYX := PaperFour.HeptSwap.hept_swap G t X Y hXY
  have hd' : Disjoint (Y ∪ X) (Z ∪ W) := by
    rw [union_comm Y X]
    exact hd
  let s : Fin 7 → Fin G.n := fun i => t (1 - i)
  obtain ⟨hs, hsc⟩ := PaperFour.HeptReverse.hept_reverse G t ht hc
  have hsZW := PaperFour.HeptReflect.hept_reflect G t Z W hZW
  have hs2 : s 2 = t 6 :=
    congrArg t (show (1 : Fin 7) - 2 = 6 by decide)
  have hs5 : s 5 = t 3 :=
    congrArg t (show (1 : Fin 7) - 5 = 3 by decide)
  rcases hcases with h | h | h | h | h | h
  · exact PaperFour.HeptSeparate.hept_separate G t X Y Z W ht hc hXY hZW hd h
  · exact PaperFour.HeptSeparate.hept_separate G t Y X Z W ht hc hYX hZW hd' h
  · have hsYX := PaperFour.HeptReflect.hept_reflect G t Y X hYX
    refine PaperFour.HeptSeparate.hept_separate G s Y X Z W hs hsc hsYX hsZW hd' ?_
    rw [hs2, hs5]
    exact ⟨h.2, h.1⟩
  · have hsXY := PaperFour.HeptReflect.hept_reflect G t X Y hXY
    refine PaperFour.HeptSeparate.hept_separate G s X Y Z W hs hsc hsXY hsZW hd ?_
    rw [hs2, hs5]
    exact ⟨h.2, h.1⟩
  · exact PaperFour.HeptTogether.hept_together G t X Y Z W ht hc hXY hZW hd h
  · exact PaperFour.HeptTogether.hept_together G t Y X Z W ht hc hYX hZW hd' h

end PaperFour.HeptOneSide

#print axioms PaperFour.HeptOneSide.hept_one_side
