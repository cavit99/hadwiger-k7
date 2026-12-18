import PaperFour.RelabelCut
import PaperFour.ClassPerm7

namespace PaperFour.RelabelRows7
open C21 C21.Graph Finset
open scoped Classical
theorem relabel_rows_7 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) := by
  intro G T t ht hT
  rcases PaperFour.ClassPerm7.class_perm_7 with ⟨⟨hi₁, he₁⟩, ⟨hi₂, he₂⟩⟩
  constructor
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([0, 2, 6, 4, 1, 3, 5] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hi₁ i j hij) he₁ h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([1, 4, 2, 3, 0, 5, 6] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hi₂ i j hij) he₂ h

end PaperFour.RelabelRows7

#print axioms PaperFour.RelabelRows7.relabel_rows_7
