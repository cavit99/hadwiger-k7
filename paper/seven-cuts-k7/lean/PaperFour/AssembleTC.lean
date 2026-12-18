import PaperFour.LiftTC1
import PaperFour.LiftTC2
import PaperFour.LiftTC3

namespace PaperFour.AssembleTC
open C21 C21.Graph Finset
open scoped Classical
theorem assemble_tc : ∀ (G : Graph) (B : Fin 9 → Finset (Fin G.n)) , (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ∀ (f : Fin 7 → Bool) (c : Bool), (((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,4] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,4] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(5,6),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,4] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(5,6),(5,8),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,4,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(3,8),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,4,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(3,8),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) ∨
    ((∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,4,5] : List (Fin 7))) ∧ ∀ e ∈ ([(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,7),(3,8),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(6,8)] : List (Fin 9 × Fin 9)), (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G B hnonempty hconnected hdisjoint f c hcases
  have tc1 := PaperFour.LiftTC1.lift_tc1 G B hnonempty hconnected hdisjoint
  have tc2 := PaperFour.LiftTC2.lift_tc2 G B hnonempty hconnected hdisjoint
  have tc3 := PaperFour.LiftTC3.lift_tc3 G B hnonempty hconnected hdisjoint
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact tc1.1 h1.2
  · exact tc1.2.1 h2.2
  · exact tc1.2.2 h3.2
  · exact tc2.1 h4.2
  · exact tc2.2.1 h5.2
  · exact tc2.2.2.1 h6.2
  · exact tc2.2.2.2 h7.2
  · exact tc3.1 h8.2
  · exact tc3.2.1 h9.2
  · exact tc3.2.2 h10.2

end PaperFour.AssembleTC

#print axioms PaperFour.AssembleTC.assemble_tc
