import PaperFour.RelabelCut
import PaperFour.ClassPerm5

namespace PaperFour.RelabelRows5
open C21 C21.Graph Finset
open scoped Classical
theorem relabel_rows_5 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) := by
  intro G T t ht hT
  obtain ⟨⟨hp₁, he₁⟩, ⟨hp₂, he₂⟩, ⟨hp₃, he₃⟩, ⟨hp₄, he₄⟩⟩ :=
    PaperFour.ClassPerm5.class_perm_5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    refine PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([5, 6, 3, 0, 2, 1, 4] : List (Fin 7)).getD i.val 0) ?_ he₁ h
    intro i j hij
    exact hp₁ i j hij
  · intro h
    refine PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([6, 4, 0, 1, 5, 3, 2] : List (Fin 7)).getD i.val 0) ?_ he₂ h
    intro i j hij
    exact hp₂ i j hij
  · intro h
    refine PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([6, 5, 1, 0, 3, 4, 2] : List (Fin 7)).getD i.val 0) ?_ he₃ h
    intro i j hij
    exact hp₃ i j hij
  · intro h
    refine PaperFour.RelabelCut.relabel_cut G T t ht hT _ _
      (fun i => ([6, 5, 2, 0, 3, 4, 1] : List (Fin 7)).getD i.val 0) ?_ he₄ h
    intro i j hij
    exact hp₄ i j hij

end PaperFour.RelabelRows5

#print axioms PaperFour.RelabelRows5.relabel_rows_5
