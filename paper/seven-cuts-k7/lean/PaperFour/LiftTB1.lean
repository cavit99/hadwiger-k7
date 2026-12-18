import PaperFour.ListModel
import PaperFour.ModelTB1

namespace PaperFour.LiftTB1
open C21 C21.Graph Finset
open scoped Classical
theorem lift_tb1 : ∀ (G : Graph) (B : Fin 9 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ((∀ e ∈ ([(7,8),(0,1),(0,2),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,2),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,8),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,2),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) := by
  intro G B hNonempty hWithin hDisjoint
  let S : Fin 7 → List (Fin 9) :=
    fun i => [[0], [2], [4], [6], [7], [1, 3], [5, 8]].getD i.val []
  let r : Fin 7 → Fin 9 :=
    fun i => [0, 2, 4, 6, 7, 1, 5].getD i.val 0
  refine ⟨?_, ?_, ?_⟩
  · intro hEdges
    exact PaperFour.ListModel.list_model G 9 B _ S r
      hNonempty hWithin hDisjoint hEdges PaperFour.ModelTB1.model_tb1.1
  · intro hEdges
    exact PaperFour.ListModel.list_model G 9 B _ S r
      hNonempty hWithin hDisjoint hEdges PaperFour.ModelTB1.model_tb1.2.1
  · intro hEdges
    exact PaperFour.ListModel.list_model G 9 B _ S r
      hNonempty hWithin hDisjoint hEdges PaperFour.ModelTB1.model_tb1.2.2

end PaperFour.LiftTB1

#print axioms PaperFour.LiftTB1.lift_tb1
