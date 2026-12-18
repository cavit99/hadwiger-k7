import PaperFour.ColumnCases1
import PaperFour.ColumnCases2
import PaperFour.ColumnCases3
import PaperFour.ColumnCases4

namespace PaperFour.ColumnBlock1
open C21 C21.Graph Finset
open scoped Classical
theorem column_block_1 : ∀ (A B C : Finset (Fin 4)), (A,B) ∈ [(({0} : Finset (Fin 4)),({1} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)))] → B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → (A,B,C) ∈ [(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] := by
  intro A B C hp hcard hunion hab hbc hrow
  simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hp
  rcases hp with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    subst A <;> subst B
  · have hc := PaperFour.ColumnCases1.column_cases_1 C hcard hunion hab hbc hrow
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with h | h | h | h | h | h <;>
      subst C <;> simp only [List.mem_cons, eq_self, true_or, or_true]
  · have hc := PaperFour.ColumnCases2.column_cases_2 C hcard hunion hab hbc hrow
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with h | h | h | h | h | h <;>
      subst C <;> simp only [List.mem_cons, eq_self, true_or, or_true]
  · have hc := PaperFour.ColumnCases3.column_cases_3 C hcard hunion hab hbc hrow
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with h | h | h | h | h | h | h <;>
      subst C <;> simp only [List.mem_cons, eq_self, true_or, or_true]
  · have hc := PaperFour.ColumnCases4.column_cases_4 C hcard hunion hab hbc hrow
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with h | h <;>
      subst C <;> simp only [List.mem_cons, eq_self, true_or, or_true]

end PaperFour.ColumnBlock1

#print axioms PaperFour.ColumnBlock1.column_block_1
