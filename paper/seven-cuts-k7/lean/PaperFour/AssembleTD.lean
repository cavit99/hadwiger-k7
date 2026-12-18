import PaperFour.LiftTD1
import PaperFour.LiftTD2
import PaperFour.LiftTD3
import PaperFour.LiftTD4

namespace PaperFour.AssembleTD
open C21 C21.Graph Finset
open scoped Classical
theorem assemble_td : ∀ (G : Graph) (B : Fin 9 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ∀ (f : Fin 7 → Bool) (c : Bool), (((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,6),(2,7),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,8),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,6),(2,8),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,8),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,5),(2,6),(2,7),(3,4),(3,5),(3,7),(4,5),(4,7),(4,8),(5,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,5,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,5),(2,6),(2,8),(3,4),(3,5),(3,7),(4,5),(4,7),(4,8),(5,7),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,8),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,5,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,5,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,8),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,6] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,8),(6,7)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G B hne hconn hdis f c h
  have td1 := PaperFour.LiftTD1.lift_td1 G B hne hconn hdis
  have td2 := PaperFour.LiftTD2.lift_td2 G B hne hconn hdis
  have td3 := PaperFour.LiftTD3.lift_td3 G B hne hconn hdis
  have td4 := PaperFour.LiftTD4.lift_td4 G B hne hconn hdis
  rcases h with h₁ | h₂ | h₃ | h₄ | h₅ | h₆ | h₇ | h₈ | h₉
  · exact td1.1 h₁.2
  · exact td1.2 h₂.2
  · exact td2.1 h₃.2
  · exact td2.2 h₄.2
  · exact td3.1 h₅.2
  · exact td3.2.1 h₆.2
  · exact td3.2.2 h₇.2
  · exact td4.1 h₈.2
  · exact td4.2 h₉.2

end PaperFour.AssembleTD

#print axioms PaperFour.AssembleTD.assemble_td
