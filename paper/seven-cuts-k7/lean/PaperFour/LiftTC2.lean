import PaperFour.ListModel
import PaperFour.ModelTC2

namespace PaperFour.LiftTC2
open C21 C21.Graph Finset
open scoped Classical
theorem lift_tc2 : ∀ (G : Graph) (B : Fin 9 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ((∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(5,6),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(5,6),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) ∧
    ((∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) := by
  intro G B hNonempty hWithin hDisjoint
  have lift : ∀ (M : List (Fin 9 × Fin 9)),
      (∀ e ∈ M, ∃ a ∈ B e.1, ∃ b ∈ B e.2, G.graph.Adj a b) →
      (∃ (S : Fin 7 → List (Fin 9)) (r : Fin 7 → Fin 9),
        let adj := fun x y : Fin 9 => M.contains (x, y) || M.contains (y, x)
        (∀ i : Fin 7, r i ∈ S i ∧
          ((S i).all fun j => j == r i || adj (r i) j) = true) ∧
        ∀ i j : Fin 7, i ≠ j →
          ((S i).all fun u => !(S j).contains u) = true ∧
          ((S i).any fun u => (S j).any (adj u)) = true) →
      C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    intro M hEdges hModel
    obtain ⟨S, r, hCertificate⟩ := hModel
    exact PaperFour.ListModel.list_model G 9 B M S r
      hNonempty hWithin hDisjoint hEdges hCertificate
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hEdges
    refine lift _ hEdges ?_
    first
    | exact PaperFour.ModelTC2.model_tc2.1
    | exact ⟨_, _, PaperFour.ModelTC2.model_tc2.1⟩
  · intro hEdges
    refine lift _ hEdges ?_
    first
    | exact PaperFour.ModelTC2.model_tc2.2.1
    | exact ⟨_, _, PaperFour.ModelTC2.model_tc2.2.1⟩
  · intro hEdges
    refine lift _ hEdges ?_
    first
    | exact PaperFour.ModelTC2.model_tc2.2.2.1
    | exact ⟨_, _, PaperFour.ModelTC2.model_tc2.2.2.1⟩
  · intro hEdges
    refine lift _ hEdges ?_
    first
    | exact PaperFour.ModelTC2.model_tc2.2.2.2
    | exact ⟨_, _, PaperFour.ModelTC2.model_tc2.2.2.2⟩

end PaperFour.LiftTC2

#print axioms PaperFour.LiftTC2.lift_tc2
