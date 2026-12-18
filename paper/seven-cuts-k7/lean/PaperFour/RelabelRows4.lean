import PaperFour.RelabelCut
import PaperFour.ClassPerm4

namespace PaperFour.RelabelRows4
open C21 C21.Graph Finset
open scoped Classical
theorem relabel_rows_4 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6),(2,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6),(2,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) := by
  intro G T t ht hT
  rcases PaperFour.ClassPerm4.class_perm_4 with
    ⟨⟨hi1, he1⟩, ⟨hi2, he2⟩, ⟨hi3, he3⟩, hi4, he4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,1),(1,2),(2,3),(3,4),(0,4),(0,6),(2,6)]
      [(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)]
      (fun i => ([6,4,2,1,3,0,5] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hi1 i j hij) he1 h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)]
      [(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
      (fun i => ([5,2,4,0,1,3,6] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hi2 i j hij) he2 h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)]
      [(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)]
      (fun i => ([6,5,2,0,4,3,1] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hi3 i j hij) he3 h
  · intro h
    exact PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)]
      [(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)]
      (fun i => ([6,4,1,0,3,2,5] : List (Fin 7)).getD i.val 0)
      (fun {i j} hij => hi4 i j hij) he4 h

end PaperFour.RelabelRows4

#print axioms PaperFour.RelabelRows4.relabel_rows_4
