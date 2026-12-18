import PaperFour.ListModel
import PaperFour.ModelTA4

namespace PaperFour.LiftTA4
open C21 C21.Graph Finset
open scoped Classical
theorem lift_ta4 : ∀ (G : Graph) (B : Fin 9 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ((∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,5),(2,6),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,7),(4,8),(5,6),(5,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,5),(2,6),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) := by
  intro G B hNonempty hConnected hDisjoint
  let S : Fin 7 → List (Fin 9) := fun i =>
    ([[0], [1], [2], [3], [6], [4, 8], [5, 7]] : List (List (Fin 9))).getD i.val []
  let r : Fin 7 → Fin 9 := fun i =>
    ([0, 1, 2, 3, 6, 4, 5] : List (Fin 9)).getD i.val 0
  constructor
  · intro hEdges
    exact PaperFour.ListModel.list_model G 9 B _ S r
      hNonempty hConnected hDisjoint hEdges PaperFour.ModelTA4.model_ta4.1
  · intro hEdges
    exact PaperFour.ListModel.list_model G 9 B _ S r
      hNonempty hConnected hDisjoint hEdges PaperFour.ModelTA4.model_ta4.2

end PaperFour.LiftTA4

#print axioms PaperFour.LiftTA4.lift_ta4
