import PaperFour.RelabelCut
import PaperFour.ClassPerm3

namespace PaperFour.RelabelRows3
open C21 C21.Graph Finset
open scoped Classical
theorem relabel_rows_3 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ((∀ i j, i ≠ j → ((([(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) := by
  intro G T t ht hT
  obtain ⟨⟨hp₁, he₁⟩, ⟨hp₂, he₂⟩, ⟨hp₃, he₃⟩, ⟨hp₄, he₄⟩⟩ :=
    PaperFour.ClassPerm3.class_perm_3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    refine PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)]
      [(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
      (fun i => [4,5,2,3,0,1,6].getD i.val 0) ?_ he₁ h
    intro i j hij
    exact hp₁ i j hij
  · intro h
    refine PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)]
      [(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)]
      (fun i => [4,3,2,1,0,5,6].getD i.val 0) ?_ he₂ h
    intro i j hij
    exact hp₂ i j hij
  · intro h
    refine PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)]
      [(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
      (fun i => [4,5,2,3,0,1,6].getD i.val 0) ?_ he₃ h
    intro i j hij
    exact hp₃ i j hij
  · intro h
    refine PaperFour.RelabelCut.relabel_cut G T t ht hT
      [(0,1),(1,2),(2,3),(3,4),(0,4)]
      [(2,3),(3,5),(5,6),(4,6),(2,4)]
      (fun i => [2,3,5,6,4,0,1].getD i.val 0) ?_ he₄ h
    intro i j hij
    exact hp₄ i j hij

end PaperFour.RelabelRows3

#print axioms PaperFour.RelabelRows3.relabel_rows_3
