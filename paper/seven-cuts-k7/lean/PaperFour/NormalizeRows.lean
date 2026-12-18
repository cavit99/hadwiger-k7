import PaperFour.HallThree
import PaperFour.OrderRows
import PaperFour.RowTies

namespace PaperFour.NormalizeRows
open C21 C21.Graph Finset
open scoped Classical
theorem normalize_rows : ∀ N : Fin 3 → Finset (Fin 4), (∀ S : Finset (Fin 3), S.card ≤ (S.biUnion N).card) → ∃ p : Fin 3 ≃ Fin 3, let A := N (p 0); let B := N (p 1); let C := N (p 2); A.Nonempty ∧ A.card ≤ B.card ∧ B.card ≤ C.card ∧ 2 ≤ (A ∪ B).card ∧ 3 ≤ (A ∪ B ∪ C).card ∧ (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) ∧ (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) := by
  intro N hHall
  obtain ⟨hne, hpair, htriple⟩ := PaperFour.HallThree.hall_three N hHall
  obtain ⟨p, hp⟩ := PaperFour.OrderRows.order_rows N
  obtain ⟨htieAB, htieBC⟩ := PaperFour.RowTies.row_ties N p hp
  have hlt01 : (0 : Fin 3) < 1 := by decide
  have hlt12 : (1 : Fin 3) < 2 := by decide
  have hne01 : p 0 ≠ p 1 := fun h => (ne_of_lt hlt01) (p.injective h)
  have hne02 : p 0 ≠ p 2 := fun h => (ne_of_lt (hlt01.trans hlt12)) (p.injective h)
  have hne12 : p 1 ≠ p 2 := fun h => (ne_of_lt hlt12) (p.injective h)
  exact ⟨p, hne (p 0), (hp 0 1 hlt01).1, (hp 1 2 hlt12).1,
    hpair (p 0) (p 1) hne01, htriple (p 0) (p 1) (p 2) hne01 hne02 hne12,
    htieAB, htieBC⟩

end PaperFour.NormalizeRows

#print axioms PaperFour.NormalizeRows.normalize_rows
