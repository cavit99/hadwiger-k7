import PaperFour.PentagonMaps
import PaperFour.PentagonFirst

namespace PaperFour.PentagonOrbit1
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_orbit_1 : ∀ (B : Finset (Fin 5)) (e : Bool), let A := ({0} : Finset (Fin 5)); B ∈ [(∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),({2} : Finset (Fin 5)),({3} : Finset (Fin 5)),({4} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),({0,3} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),({2,4} : Finset (Fin 5))] → A.card ≤ B.card → (e = true → Disjoint A B) → ∃ p : Fin 5 ≃ Fin 5, (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x))) ∧ A.image p = A ∧ (B.image p,e) ∈ [(({0} : Finset (Fin 5)),false),(({1} : Finset (Fin 5)),false),(({2} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),false),(({1,3} : Finset (Fin 5)),false),(({1,4} : Finset (Fin 5)),false),(({1} : Finset (Fin 5)),true),(({2} : Finset (Fin 5)),true),(({1,3} : Finset (Fin 5)),true),(({1,4} : Finset (Fin 5)),true)] := by
  have hinv : ∀ x : Fin 5, 0 - (0 - x) = x := by decide
  let r : Fin 5 ≃ Fin 5 :=
    { toFun := fun x => 0 - x
      invFun := fun x => 0 - x
      left_inv := hinv
      right_inv := hinv }
  have hradj (x y : Fin 5) :
      (x + 1 = y ∨ y + 1 = x) ↔ (r x + 1 = r y ∨ r y + 1 = r x) := by
    obtain ⟨f, hf, ha⟩ := (PaperFour.PentagonMaps.pentagon_maps (0 : Fin 5)).2
    change (x + 1 = y ∨ y + 1 = x) ↔
      ((0 - x) + 1 = 0 - y ∨ (0 - y) + 1 = 0 - x)
    simpa only [hf] using ha x y
  have hrimage (S : Finset (Fin 5)) :
      S.image r = S.image (fun x => 0 - x) := rfl
  have hrfix : ({0} : Finset (Fin 5)).image r = {0} := by
    rw [hrimage] <;> decide
  intro B e
  dsimp only
  intro hB hcard hdis
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with h | h | h | h | h | h | h | h | h | h | h <;>
    subst B <;> cases e
  all_goals
    first
    | refine ⟨Equiv.refl (Fin 5), (fun _ _ => Iff.rfl), ?_, ?_⟩ <;> decide
    | refine ⟨r, hradj, hrfix, ?_⟩
      rw [hrimage] <;> decide
    | exfalso
      revert hcard
      decide
    | exfalso
      have hzero : (0 : Fin 5) ∈ ({0} : Finset (Fin 5)) := by simp
      exact (Finset.disjoint_left.mp (hdis rfl)) hzero (by simp)

end PaperFour.PentagonOrbit1

#print axioms PaperFour.PentagonOrbit1.pentagon_orbit_1
