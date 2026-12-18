import PaperFour.RelabelCut
import PaperFour.ClassPerm1

namespace PaperFour.RelabelRows1
open C21 C21.Graph Finset
open scoped Classical
theorem relabel_rows_1 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ((∀ i j, i ≠ j → ((([(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) ∧
    ((∀ i j, i ≠ j → ((([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))))) := by
  intro G T t ht hT
  have transfer (E M : List (Fin 7 × Fin 7)) (p : Fin 7 → Fin 7)
      (hp : ∀ i j, p i = p j → i = j)
      (heq : ∀ i j, (E.contains (i, j) || E.contains (j, i)) =
        (M.contains (p i, p j) || M.contains (p j, p i))) :=
    PaperFour.RelabelCut.relabel_cut G T t ht hT E M p (by
      intro i j hij
      exact hp i j hij) heq
  rcases PaperFour.ClassPerm1.class_perm_1 with
    ⟨⟨hinj1, heq1⟩, ⟨hinj2, heq2⟩, ⟨hinj3, heq3⟩, ⟨hinj4, heq4⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact transfer
      [(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)]
      [(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
      (fun i => [2,3,4,5,0,1,6].getD i.val 0) hinj1 heq1
  · exact transfer
      [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)]
      [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)]
      (fun i => [5,3,4,2,0,1,6].getD i.val 0) hinj2 heq2
  · exact transfer
      [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)]
      [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
      (fun i => [5,2,3,4,0,1,6].getD i.val 0) hinj3 heq3
  · exact transfer
      [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)]
      [(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
      (fun i => [5,3,4,2,0,1,6].getD i.val 0) hinj4 heq4

end PaperFour.RelabelRows1

#print axioms PaperFour.RelabelRows1.relabel_rows_1
