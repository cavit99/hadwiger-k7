import PaperFour.FirstRow
import PaperFour.SecondRow1
import PaperFour.SecondRow2
import PaperFour.SecondRow3
import PaperFour.SecondRow4

namespace PaperFour.FirstTwo
open C21 C21.Graph Finset
open scoped Classical
theorem first_two : ∀ A B : Finset (Fin 4), A.Nonempty → A.card ≤ B.card → 2 ≤ (A ∪ B).card → (∀ i j : Fin 4, i < j → j ∈ A → i ∈ A) → (∀ i j : Fin 4, i < j → (i ∈ A ↔ j ∈ A) → j ∈ B → i ∈ B) → (A,B) ∈ [(({0} : Finset (Fin 4)),({1} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] := by
  intro A B hne hcard hunion hfirst hsecond
  have hA := PaperFour.FirstRow.first_row A hne hfirst
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
  rcases hA with hA | hA | hA | hA
  · subst A
    have hB := PaperFour.SecondRow1.second_row_1 B hne hcard hunion hfirst hsecond
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with hB | hB | hB | hB | hB | hB <;> subst B <;> simp [List.mem_cons]
  · subst A
    have hB := PaperFour.SecondRow2.second_row_2 B hne hcard hunion hfirst hsecond
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with hB | hB | hB | hB | hB | hB <;> subst B <;> simp [List.mem_cons]
  · subst A
    have hB := PaperFour.SecondRow3.second_row_3 B hne hcard hunion hfirst hsecond
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with hB | hB | hB <;> subst B <;> simp [List.mem_cons]
  · subst A
    have hB := PaperFour.SecondRow4.second_row_4 B hne hcard hunion hfirst hsecond
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    subst B
    simp [List.mem_cons]

end PaperFour.FirstTwo

#print axioms PaperFour.FirstTwo.first_two
