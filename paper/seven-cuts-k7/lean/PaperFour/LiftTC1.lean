import PaperFour.ListModel
import PaperFour.ModelTC1

namespace PaperFour.LiftTC1
open C21 C21.Graph Finset
open scoped Classical
theorem lift_tc1 : ∀ (G : Graph) (B : Fin 9 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ((∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) := by
  intro G B hne hconn hdisj
  let S : Fin 7 → List (Fin 9) :=
    fun i => ([[0], [1], [2], [3], [6], [7], [4, 5, 8]] : List (List (Fin 9))).getD i.val []
  refine ⟨?_, ?_, ?_⟩
  · intro hedges
    exact PaperFour.ListModel.list_model G 9 B _ S
      (fun i => ([0, 1, 2, 3, 6, 7, 4] : List (Fin 9)).getD i.val 0)
      hne hconn hdisj hedges PaperFour.ModelTC1.model_tc1.1
  · intro hedges
    exact PaperFour.ListModel.list_model G 9 B _ S
      (fun i => ([0, 1, 2, 3, 6, 7, 5] : List (Fin 9)).getD i.val 0)
      hne hconn hdisj hedges PaperFour.ModelTC1.model_tc1.2.1
  · intro hedges
    exact PaperFour.ListModel.list_model G 9 B _ S
      (fun i => ([0, 1, 2, 3, 6, 7, 4] : List (Fin 9)).getD i.val 0)
      hne hconn hdisj hedges PaperFour.ModelTC1.model_tc1.2.2

end PaperFour.LiftTC1

#print axioms PaperFour.LiftTC1.lift_tc1
