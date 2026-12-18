import PaperFour.MoveColumns
import PaperFour.ColumnSort

namespace PaperFour.NormalizeColumns
open C21 C21.Graph Finset
open scoped Classical
theorem normalize_columns : ∀ (A B C : Finset (Fin 4)), A.Nonempty → A.card ≤ B.card → B.card ≤ C.card → 2 ≤ (A ∪ B).card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → ∃ p : Fin 4 ≃ Fin 4, let X := A.image p; let Y := B.image p; let Z := C.image p; X.Nonempty ∧ X.card ≤ Y.card ∧ Y.card ≤ Z.card ∧ 2 ≤ (X ∪ Y).card ∧ 3 ≤ (X ∪ Y ∪ Z).card ∧ (X.card = Y.card → (Y ∩ Z).card ≤ (X ∩ Z).card) ∧ (Y.card = Z.card → (X ∩ Z).card ≤ (X ∩ Y).card) ∧ (∀ i j : Fin 4, i < j → j ∈ X → i ∈ X) ∧ (∀ i j : Fin 4, i < j → (i ∈ X ↔ j ∈ X) → j ∈ Y → i ∈ Y) ∧ (∀ i j : Fin 4, i < j → (i ∈ X ↔ j ∈ X) → (i ∈ Y ↔ j ∈ Y) → j ∈ Z → i ∈ Z) := by
  intro A B C hA hAB hBC hUnion hUnionAll hTieAB hTieBC
  obtain ⟨p, hp⟩ := PaperFour.ColumnSort.column_sort A B C
  dsimp only at hp
  obtain ⟨hSortX, hSortY, hSortZ⟩ := hp
  obtain ⟨hXY, hUnionXY, hUnionXYZ, hX⟩ :=
    PaperFour.MoveColumns.move_columns A B C p
  obtain ⟨hXZ, _, _, _⟩ :=
    PaperFour.MoveColumns.move_columns A C B p
  obtain ⟨hYZ, _, _, hY⟩ :=
    PaperFour.MoveColumns.move_columns B C A p
  obtain ⟨_, _, _, hZ⟩ :=
    PaperFour.MoveColumns.move_columns C A B p
  refine ⟨p, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hSortX, hSortY, hSortZ⟩
  · apply Finset.card_pos.mp
    rw [hX]
    exact Finset.card_pos.mpr hA
  · simpa only [hX, hY] using hAB
  · simpa only [hY, hZ] using hBC
  · simpa only [hUnionXY] using hUnion
  · simpa only [hUnionXYZ] using hUnionAll
  · intro h
    rw [hX, hY] at h
    simpa only [hYZ, hXZ] using hTieAB h
  · intro h
    rw [hY, hZ] at h
    simpa only [hXZ, hXY] using hTieBC h

end PaperFour.NormalizeColumns

#print axioms PaperFour.NormalizeColumns.normalize_columns
