import PaperFour.LiftTA1
import PaperFour.LiftTA2
import PaperFour.LiftTA3
import PaperFour.LiftTA4

namespace PaperFour.AssembleTA
open C21 C21.Graph Finset
open scoped Classical
theorem assemble_ta : ∀ (G : Graph) (B : Fin 9 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ∀ (f : Fin 7 → Bool) (c : Bool), (((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,6),(2,8),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,8),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([5,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,6),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,5),(1,6),(1,7),(1,8),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,5,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,5),(1,6),(1,7),(1,8),(2,6),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,7),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,8),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,5,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,6),(2,7),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(4,8),(5,7),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,5,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,7),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,5),(2,6),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,7),(4,8),(5,6),(5,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,5),(2,6),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G B hne hconn hdisj f c h
  have ta1 := PaperFour.LiftTA1.lift_ta1 G B hne hconn hdisj
  have ta2 := PaperFour.LiftTA2.lift_ta2 G B hne hconn hdisj
  have ta3 := PaperFour.LiftTA3.lift_ta3 G B hne hconn hdisj
  have ta4 := PaperFour.LiftTA4.lift_ta4 G B hne hconn hdisj
  rcases h with h | h | h | h | h | h | h | h | h
  · exact ta1.1 h.2
  · exact ta1.2 h.2
  · exact ta2.1 h.2
  · exact ta2.2 h.2
  · exact ta3.1 h.2
  · exact ta3.2.1 h.2
  · exact ta3.2.2 h.2
  · exact ta4.1 h.2
  · exact ta4.2 h.2

end PaperFour.AssembleTA

#print axioms PaperFour.AssembleTA.assemble_ta
