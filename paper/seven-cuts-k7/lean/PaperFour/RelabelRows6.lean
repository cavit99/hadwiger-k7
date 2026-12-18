import PaperFour.RelabelCut
import PaperFour.ClassPerm6

namespace PaperFour.RelabelRows6
open C21 C21.Graph Finset
open scoped Classical
theorem relabel_rows_6 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) := by
  intro G T t ht hT
  rcases PaperFour.ClassPerm6.class_perm_6 with
    ⟨⟨hi₁, he₁⟩, ⟨hi₂, he₂⟩, ⟨hi₃, he₃⟩, ⟨hi₄, he₄⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([1, 5, 2, 4, 0, 3, 6] : List (Fin 7)).getD i.val 0)
      (fun i j hij => hi₁ i j hij) he₁ h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([4, 2, 0, 3, 6, 1, 5] : List (Fin 7)).getD i.val 0)
      (fun i j hij => hi₂ i j hij) he₂ h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([6, 3, 1, 0, 2, 4, 5] : List (Fin 7)).getD i.val 0)
      (fun i j hij => hi₃ i j hij) he₃ h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([1, 5, 6, 4, 0, 3, 2] : List (Fin 7)).getD i.val 0)
      (fun i j hij => hi₄ i j hij) he₄ h

end PaperFour.RelabelRows6

#print axioms PaperFour.RelabelRows6.relabel_rows_6
