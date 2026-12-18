import PaperFour.ClassSpare1
import PaperFour.SpareLabels

namespace PaperFour.SpareRows
open C21 C21.Graph Finset
open scoped Classical
theorem spare_rows : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ((∀ i j, i ≠ j → ((([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) ∨ (∀ i j, i ≠ j → ((([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) ∨ (∀ i j, i ≠ j → ((([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) ∨ (∀ i j, i ≠ j → ((([(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (i,j) || ([(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)).contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j)))) → ∃ X Y : Finset (Fin G.n), X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ t 3 ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = t 3 := by
  intro G T t ht hT hrows
  have useRow (E : List (Fin 7 × Fin 7))
      (hrow : ∀ i j : Fin 7, i ≠ j →
        ((E.contains (i, j) || E.contains (j, i)) = true ↔
          ¬ G.graph.Adj (t i) (t j)))
      (hclass :
        (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) →
          (E.contains (i, j) || E.contains (j, i)) = false) ∧
        ∀ i j : Fin 7, 4 ≤ i.val → j.val < 3 →
          (E.contains (i, j) || E.contains (j, i)) = true) :
      ∃ X Y : Finset (Fin G.n),
        X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧
          (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧
          (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧
          t 3 ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = t 3 := by
    refine PaperFour.SpareLabels.spare_labels G T t ht hT ?_ ?_
    · intro i j hij hsame
      apply Classical.byContradiction
      intro hnot
      have hb := (hrow i j hij).2 hnot
      have hbad : false = true := (hclass.1 i j hsame).symm.trans hb
      cases hbad
    · intro i j hi hj
      have hij : i ≠ j := by
        intro heq
        rw [heq] at hi
        omega
      exact (hrow i j hij).1 (hclass.2 i j hi hj)
  have hc := PaperFour.ClassSpare1.class_spare_1
  rcases hrows with h | h | h | h
  · exact useRow _ h hc.1
  · exact useRow _ h hc.2.1
  · exact useRow _ h hc.2.2.1
  · exact useRow _ h hc.2.2.2

end PaperFour.SpareRows

#print axioms PaperFour.SpareRows.spare_rows
