import PaperFour.FirstTwo
import PaperFour.ColumnBlock1
import PaperFour.ColumnBlock2
import PaperFour.ColumnBlock3
import PaperFour.ColumnBlock4

namespace PaperFour.BipartiteRows
open C21 C21.Graph Finset
open scoped Classical
theorem bipartite_rows : ∀ (A B C : Finset (Fin 4)), A.Nonempty → A.card ≤ B.card → 2 ≤ (A ∪ B).card → (∀ i j : Fin 4, i < j → j ∈ A → i ∈ A) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → j ∈ B → i ∈ B) → B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → (A,B,C) ∈ ([(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))]) := by
  intro A B C hA hAB hUnionAB hDownA hDownB hBC hUnionABC hTieAB hTieBC hDownC
  have hp :
      (A, B) ∈
        ([({0}, {1}), ({0}, {1, 2}), ({0}, {0, 1}), ({0}, {1, 2, 3})] ++
         [({0}, {0, 1, 2}), ({0}, {0, 1, 2, 3}), ({0, 1}, {2, 3}), ({0, 1}, {0, 2})] ++
         [({0, 1}, {0, 1}), ({0, 1}, {0, 2, 3}), ({0, 1}, {0, 1, 2}),
          ({0, 1}, {0, 1, 2, 3})] ++
         [({0, 1, 2}, {0, 1, 3}), ({0, 1, 2}, {0, 1, 2}), ({0, 1, 2}, {0, 1, 2, 3}),
          ({0, 1, 2, 3}, {0, 1, 2, 3})] : List (Finset (Fin 4) × Finset (Fin 4))) :=
    PaperFour.FirstTwo.first_two A B hA hAB hUnionAB hDownA hDownB
  simp only [List.append_assoc, List.mem_append] at hp ⊢
  rcases hp with h | h | h | h
  · exact Or.inl
      (PaperFour.ColumnBlock1.column_block_1 A B C h hBC hUnionABC hTieAB hTieBC hDownC)
  · exact Or.inr (Or.inl
      (PaperFour.ColumnBlock2.column_block_2 A B C h hBC hUnionABC hTieAB hTieBC hDownC))
  · exact Or.inr (Or.inr (Or.inl
      (PaperFour.ColumnBlock3.column_block_3 A B C h hBC hUnionABC hTieAB hTieBC hDownC)))
  · exact Or.inr (Or.inr (Or.inr
      (PaperFour.ColumnBlock4.column_block_4 A B C h hBC hUnionABC hTieAB hTieBC hDownC)))

end PaperFour.BipartiteRows

#print axioms PaperFour.BipartiteRows.bipartite_rows
