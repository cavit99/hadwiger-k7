import PaperFour.ColumnCases5
import PaperFour.ColumnCases6
import PaperFour.ColumnCases7
import PaperFour.ColumnCases8

namespace PaperFour.ColumnBlock2
open C21 C21.Graph Finset
open scoped Classical
theorem column_block_2 : ∀ (A B C : Finset (Fin 4)), (A,B) ∈ [(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)))] → B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → (A,B,C) ∈ [(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] := by
  intro A B C hp hcard hunion hab hbc horder
  simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hp
  rcases hp with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    subst A <;> subst B
  · have h := PaperFour.ColumnCases5.column_cases_5 C hcard hunion hab hbc horder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h <;> rw [h] <;>
      simp only [List.mem_cons, Prod.mk.injEq, eq_self, true_and, true_or, or_true]
  · have h := PaperFour.ColumnCases6.column_cases_6 C hcard hunion hab hbc horder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rw [h]
    simp only [List.mem_cons, Prod.mk.injEq, eq_self, true_and, true_or, or_true]
  · have h := PaperFour.ColumnCases7.column_cases_7 C hcard hunion hab hbc horder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h <;> rw [h] <;>
      simp only [List.mem_cons, Prod.mk.injEq, eq_self, true_and, true_or, or_true]
  · have h := PaperFour.ColumnCases8.column_cases_8 C hcard hunion hab hbc horder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h | h | h | h <;> rw [h] <;>
      simp only [List.mem_cons, Prod.mk.injEq, eq_self, true_and, true_or, or_true]

end PaperFour.ColumnBlock2

#print axioms PaperFour.ColumnBlock2.column_block_2
