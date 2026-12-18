import PaperFour.PentagonMaps
import PaperFour.PentagonFirst

namespace PaperFour.PentagonOrbit0
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_orbit_0 : ∀ (B : Finset (Fin 5)) (e : Bool), let A := (∅ : Finset (Fin 5)); B ∈ [(∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),({2} : Finset (Fin 5)),({3} : Finset (Fin 5)),({4} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),({0,3} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),({2,4} : Finset (Fin 5))] → A.card ≤ B.card → (e = true → Disjoint A B) → ∃ p : Fin 5 ≃ Fin 5, (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x))) ∧ A.image p = A ∧ (B.image p,e) ∈ [((∅ : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),true),(({0,2} : Finset (Fin 5)),true)] := by
  intro B e
  dsimp only
  intro hB _ _
  obtain ⟨p, hp, himage⟩ := PaperFour.PentagonFirst.pentagon_first B hB
  refine ⟨p, hp, Finset.image_empty _, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at himage
  rcases himage with h | h | h <;> cases e <;> rw [h] <;> decide +kernel

end PaperFour.PentagonOrbit0

#print axioms PaperFour.PentagonOrbit0.pentagon_orbit_0
