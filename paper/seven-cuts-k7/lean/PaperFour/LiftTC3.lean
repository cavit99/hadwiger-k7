import PaperFour.ListModel
import PaperFour.ModelTC3

namespace PaperFour.LiftTC3
open C21 C21.Graph Finset
open scoped Classical
theorem lift_tc3 : ∀ (G : Graph) (B : Fin 9 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ((∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(3,8),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(3,8),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(3,8),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) := by
  intro G B hNonempty hWithin hDisjoint
  let S : Fin 7 → List (Fin 9) := fun i =>
    ([[2], [3], [4], [5], [7], [0, 1], [6, 8]] : List (List (Fin 9))).getD i.val []
  let r : Fin 7 → Fin 9 := fun i =>
    ([2, 3, 4, 5, 7, 0, 6] : List (Fin 9)).getD i.val 0
  refine ⟨?_, ?_, ?_⟩
  · intro hEdges
    exact PaperFour.ListModel.list_model G 9 B _ S r
      hNonempty hWithin hDisjoint hEdges PaperFour.ModelTC3.model_tc3.1
  · intro hEdges
    exact PaperFour.ListModel.list_model G 9 B _ S r
      hNonempty hWithin hDisjoint hEdges PaperFour.ModelTC3.model_tc3.2.1
  · intro hEdges
    exact PaperFour.ListModel.list_model G 9 B _ S r
      hNonempty hWithin hDisjoint hEdges PaperFour.ModelTC3.model_tc3.2.2

end PaperFour.LiftTC3

#print axioms PaperFour.LiftTC3.lift_tc3
