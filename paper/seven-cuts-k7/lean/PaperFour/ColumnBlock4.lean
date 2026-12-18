import PaperFour.ColumnCases13
import PaperFour.ColumnCases14
import PaperFour.ColumnCases15
import PaperFour.ColumnCases16

namespace PaperFour.ColumnBlock4
open C21 C21.Graph Finset
open scoped Classical
theorem column_block_4 : ∀ (A B C : Finset (Fin 4)), (A,B) ∈ [(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] → B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → (A,B,C) ∈ [(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] := by
  intro A B C hPair hCard hUnion hAB hBC hOrder
  simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hPair
  rcases hPair with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  all_goals subst A
  all_goals subst B
  · have hC := PaperFour.ColumnCases13.column_cases_13 C hCard hUnion hAB hBC hOrder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
    rcases hC with hC | hC <;> simp only [hC, List.mem_cons, eq_self, true_or, or_true]
  · have hC := PaperFour.ColumnCases14.column_cases_14 C hCard hUnion hAB hBC hOrder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
    rcases hC with hC | hC | hC <;> simp only [hC, List.mem_cons, eq_self, true_or, or_true]
  · have hC := PaperFour.ColumnCases15.column_cases_15 C hCard hUnion hAB hBC hOrder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
    simp only [hC, List.mem_cons, eq_self, true_or, or_true]
  · have hC := PaperFour.ColumnCases16.column_cases_16 C hCard hUnion hAB hBC hOrder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
    simp only [hC, List.mem_cons, eq_self, true_or, or_true]

end PaperFour.ColumnBlock4

#print axioms PaperFour.ColumnBlock4.column_block_4
