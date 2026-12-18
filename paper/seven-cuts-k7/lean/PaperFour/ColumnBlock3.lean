import PaperFour.ColumnCases9
import PaperFour.ColumnCases10
import PaperFour.ColumnCases11
import PaperFour.ColumnCases12

namespace PaperFour.ColumnBlock3
open C21 C21.Graph Finset
open scoped Classical
theorem column_block_3 : ∀ (A B C : Finset (Fin 4)), (A,B) ∈ [(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] → B.card ≤ C.card → 3 ≤ (A ∪ B ∪ C).card → (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) → (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → (i ∈ B ↔ j ∈ B) → j ∈ C → i ∈ C) → (A,B,C) ∈ [(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] := by
  intro A B C hp hcard hunion htieAB htieBC horder
  simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hp
  rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    subst A <;> subst B
  · have hc := PaperFour.ColumnCases9.column_cases_9 C hcard hunion htieAB htieBC horder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with e | e | e | e | e <;> rw [e] <;> simp [List.mem_cons]
  · have hc := PaperFour.ColumnCases10.column_cases_10 C hcard hunion htieAB htieBC horder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with e | e | e <;> rw [e] <;> simp [List.mem_cons]
  · have hc := PaperFour.ColumnCases11.column_cases_11 C hcard hunion htieAB htieBC horder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with e | e | e | e <;> rw [e] <;> simp [List.mem_cons]
  · have hc := PaperFour.ColumnCases12.column_cases_12 C hcard hunion htieAB htieBC horder
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rw [hc]
    simp [List.mem_cons]

end PaperFour.ColumnBlock3

#print axioms PaperFour.ColumnBlock3.column_block_3
