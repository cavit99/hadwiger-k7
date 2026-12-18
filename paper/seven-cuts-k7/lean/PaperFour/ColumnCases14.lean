import PaperFour.FourSubsets

namespace PaperFour.ColumnCases14
open C21 C21.Graph Finset
open scoped Classical
theorem column_cases_14 : ∀ C : Finset (Fin 4), let A := ({0,1,2} : Finset (Fin 4)); let B := ({0,1,2} : Finset (Fin 4)); B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → C ∈ [({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))] := by
  intro C
  have h := FourSubsets.four_subsets C
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    intro hcard _ _ _ horder
  all_goals
    first
    | exact List.mem_cons.mpr (Or.inl rfl)
    | exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    | exact List.mem_cons.mpr
        (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
    | (exfalso; revert hcard; decide +kernel)
    | skip
  · have hm := horder (1 : Fin 4) (2 : Fin 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hn : (1 : Fin 4) ∉ ({0,2,3} : Finset (Fin 4)) := by decide +kernel
    exact (hn hm).elim
  · have hm := horder (0 : Fin 4) (1 : Fin 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hn : (0 : Fin 4) ∉ ({1,2,3} : Finset (Fin 4)) := by decide +kernel
    exact (hn hm).elim

end PaperFour.ColumnCases14

#print axioms PaperFour.ColumnCases14.column_cases_14
