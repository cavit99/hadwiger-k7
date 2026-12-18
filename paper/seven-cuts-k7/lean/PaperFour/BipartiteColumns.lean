import PaperFour.BipartiteRows
import PaperFour.NormalizeColumns

namespace PaperFour.BipartiteColumns
open C21 C21.Graph Finset
open scoped Classical
theorem bipartite_columns : ∀ (A B C : Finset (Fin 4)), A.Nonempty → A.card ≤ B.card → B.card ≤ C.card → 2 ≤ (A ∪ B).card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → ∃ p : Fin 4 ≃ Fin 4, let X := A.image p; let Y := B.image p; let Z := C.image p; (X,Y,Z) ∈ ([(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))]) := by
  intro A B C hA hAB hBC huAB huABC htAB htBC
  have hnorm :
      ∃ p : Fin 4 ≃ Fin 4,
        let X := A.image p
        let Y := B.image p
        let Z := C.image p
        (∀ i j : Fin 4, i < j → j ∈ X → i ∈ X) ∧
        (∀ i j : Fin 4, i < j → (i ∈ X ↔ j ∈ X) → j ∈ Y → i ∈ Y) ∧
        (∀ i j : Fin 4, i < j → (i ∈ X ↔ j ∈ X) →
          (i ∈ Y ↔ j ∈ Y) → j ∈ Z → i ∈ Z) := by
    first
    | apply PaperFour.NormalizeColumns.normalize_columns <;> assumption
    | apply PaperFour.normalize_columns <;> assumption
    | apply PaperFour.NormalizeColumns.normalizeColumns <;> assumption
    | obtain ⟨p, hp⟩ := PaperFour.NormalizeColumns.normalize_columns A B C
      refine ⟨p, ?_⟩
      try dsimp only at hp ⊢
      tauto
    | exact?
  obtain ⟨p, hX, hY, hZ⟩ := hnorm
  obtain ⟨hiAB, hcAB, hcABC, hcA⟩ := PaperFour.MoveColumns.move_columns A B C p
  obtain ⟨hiBC, _, _, hcB⟩ := PaperFour.MoveColumns.move_columns B C A p
  have hiAC := (PaperFour.MoveColumns.move_columns A C B p).1
  have hcC := (PaperFour.MoveColumns.move_columns C A B p).2.2.2
  refine ⟨p, ?_⟩
  apply PaperFour.BipartiteRows.bipartite_rows
  · obtain ⟨a, ha⟩ := hA
    exact ⟨p a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  · rwa [hcA, hcB]
  · rwa [hcAB]
  · exact hX
  · exact hY
  · rwa [hcB, hcC]
  · rwa [hcABC]
  · rwa [hcA, hcB, hiBC, hiAC]
  · rwa [hcB, hcC, hiAC, hiAB]
  · exact hZ

end PaperFour.BipartiteColumns

#print axioms PaperFour.BipartiteColumns.bipartite_columns
