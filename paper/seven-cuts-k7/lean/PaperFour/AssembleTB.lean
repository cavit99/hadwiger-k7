import PaperFour.LiftTB1
import PaperFour.LiftTB2
import PaperFour.LiftTB3

namespace PaperFour.AssembleTB
open C21 C21.Graph Finset
open scoped Classical
theorem assemble_tb : ∀ (G : Graph) (B : Fin 9 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ∀ (f : Fin 7 → Bool) (c : Bool), (((∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,3] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,8),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,3] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,3,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,8),(2,3),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,3,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,4),(0,5),(0,6),(0,8),(1,2),(1,3),(1,6),(1,7),(2,3),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,3,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,4),(0,5),(0,6),(0,8),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G B hnonempty hconnected hdisjoint f c hrows
  have lift₁ := PaperFour.LiftTB1.lift_tb1 G B hnonempty hconnected hdisjoint
  have lift₂ := PaperFour.LiftTB2.lift_tb2 G B hnonempty hconnected hdisjoint
  have lift₃ := PaperFour.LiftTB3.lift_tb3 G B hnonempty hconnected hdisjoint
  rcases hrows with h₁ | h₂ | h₃ | h₄ | h₅ | h₆ | h₇ | h₈ | h₉
  · exact lift₁.1 h₁.2
  · exact lift₁.2.1 h₂.2
  · exact lift₁.2.2 h₃.2
  · exact lift₂.1 h₄.2
  · exact lift₂.2.1 h₅.2
  · exact lift₂.2.2 h₆.2
  · exact lift₃.1 h₇.2
  · exact lift₃.2.1 h₈.2
  · exact lift₃.2.2 h₉.2

end PaperFour.AssembleTB

#print axioms PaperFour.AssembleTB.assemble_tb
