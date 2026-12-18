import PaperFour

namespace PaperFour.ClassSpare1
open C21 C21.Graph Finset
open scoped Classical
theorem class_spare_1 : (let E := ([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → f i j = false) ∧ (∀ i j : Fin 7, 4 ≤ i.val → j.val < 3 → f i j = true)) ∧
    (let E := ([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → f i j = false) ∧ (∀ i j : Fin 7, 4 ≤ i.val → j.val < 3 → f i j = true)) ∧
    (let E := ([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → f i j = false) ∧ (∀ i j : Fin 7, 4 ≤ i.val → j.val < 3 → f i j = true)) ∧
    (let E := ([(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → f i j = false) ∧ (∀ i j : Fin 7, 4 ≤ i.val → j.val < 3 → f i j = true)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

end PaperFour.ClassSpare1

#print axioms PaperFour.ClassSpare1.class_spare_1
