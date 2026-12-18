import PaperFour

namespace PaperFour.PentagonMaps
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_maps : ∀ k : Fin 5, (∃ p : Fin 5 ≃ Fin 5, (∀ x, p x = x + k) ∧ (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x)))) ∧ (∃ p : Fin 5 ≃ Fin 5, (∀ x, p x = k - x) ∧ (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x)))) := by
  have rotLeft : ∀ k x : Fin 5, (x + k) - k = x := by
    first
    | decide
    | intro k x
      fin_cases k <;> fin_cases x <;> decide
  have rotRight : ∀ k x : Fin 5, (x - k) + k = x := by
    first
    | decide
    | intro k x
      fin_cases k <;> fin_cases x <;> decide
  have refInv : ∀ k x : Fin 5, k - (k - x) = x := by
    first
    | decide
    | intro k x
      fin_cases k <;> fin_cases x <;> decide
  have rotAdj : ∀ k x y : Fin 5,
      (x + 1 = y ∨ y + 1 = x) ↔
        ((x + k) + 1 = y + k ∨ (y + k) + 1 = x + k) := by
    first
    | decide
    | intro k x y
      fin_cases k <;> fin_cases x <;> fin_cases y <;> decide
  have refAdj : ∀ k x y : Fin 5,
      (x + 1 = y ∨ y + 1 = x) ↔
        ((k - x) + 1 = k - y ∨ (k - y) + 1 = k - x) := by
    first
    | decide
    | intro k x y
      fin_cases k <;> fin_cases x <;> fin_cases y <;> decide
  intro k
  let r : Fin 5 ≃ Fin 5 :=
    { toFun := fun x => x + k
      invFun := fun x => x - k
      left_inv := rotLeft k
      right_inv := rotRight k }
  let s : Fin 5 ≃ Fin 5 :=
    { toFun := fun x => k - x
      invFun := fun x => k - x
      left_inv := refInv k
      right_inv := refInv k }
  exact ⟨⟨r, fun _ => rfl, rotAdj k⟩, ⟨s, fun _ => rfl, refAdj k⟩⟩

end PaperFour.PentagonMaps

#print axioms PaperFour.PentagonMaps.pentagon_maps
