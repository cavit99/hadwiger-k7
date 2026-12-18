import PaperFour.RelabelCut
import PaperFour.ClassPerm2

namespace PaperFour.RelabelRows2
open C21 C21.Graph Finset
open scoped Classical
theorem relabel_rows_2 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ((∀ i j, i ≠ j → ((([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) := by
  intro G T t ht hT
  rcases PaperFour.ClassPerm2.class_perm_2 with
    ⟨⟨hp₁, he₁⟩, ⟨hp₂, he₂⟩, ⟨hp₃, he₃⟩, ⟨hp₄, he₄⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)]
      [(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)]
      (fun i => ([0, 3, 4, 5, 1, 2, 6] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hp₁ i j hij) he₁ h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)]
      [(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
      (fun i => ([5, 2, 3, 4, 0, 1, 6] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hp₂ i j hij) he₂ h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)]
      [(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)]
      (fun i => ([2, 6, 1, 0, 3, 4, 5] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hp₃ i j hij) he₃ h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)]
      [(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
      (fun i => ([4, 5, 3, 2, 0, 1, 6] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hp₄ i j hij) he₄ h

end PaperFour.RelabelRows2

#print axioms PaperFour.RelabelRows2.relabel_rows_2
