import PaperFour.PentagonMaps
import PaperFour.PentagonFirst

namespace PaperFour.PentagonOrbit2
open C21 C21.Graph Finset
open scoped Classical
private def orbitTwoReflection : Fin 5 ≃ Fin 5 where
  toFun x := 2 - x
  invFun x := 2 - x
  left_inv := by
    change ∀ x : Fin 5, 2 - (2 - x) = x
    decide +kernel
  right_inv := by
    change ∀ x : Fin 5, 2 - (2 - x) = x
    decide +kernel

theorem pentagon_orbit_2 : ∀ (B : Finset (Fin 5)) (e : Bool), let A := ({0,2} : Finset (Fin 5)); B ∈ [(∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),({2} : Finset (Fin 5)),({3} : Finset (Fin 5)),({4} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),({0,3} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),({2,4} : Finset (Fin 5))] → A.card ≤ B.card → (e = true → Disjoint A B) → ∃ p : Fin 5 ≃ Fin 5, (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x))) ∧ A.image p = A ∧ (B.image p,e) ∈ [(({0,2} : Finset (Fin 5)),false),(({1,3} : Finset (Fin 5)),false),(({2,4} : Finset (Fin 5)),false),(({1,3} : Finset (Fin 5)),true)] := by
  intro B e
  dsimp only
  intro hB hcard he
  let R : List (Finset (Fin 5) × Bool) :=
    [({0,2}, false), ({1,3}, false), ({2,4}, false), ({1,3}, true)]
  have horbit : (B, e) ∈ R ∨ (B.image orbitTwoReflection, e) ∈ R := by
    have hA : ({0,2} : Finset (Fin 5)).card = 2 := by decide +kernel
    have hsmall : B.card < 2 → False := by
      rw [hA] at hcard
      exact not_lt_of_ge hcard
    have hshared (x : Fin 5) (hx : x ∈ ({0,2} : Finset (Fin 5)))
        (hy : x ∈ B) (ht : e = true) : False :=
      (Finset.disjoint_left.mp (he ht)) hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with h | h | h | h | h | h | h | h | h | h | h
    · subst B
      exact (hsmall (by decide +kernel)).elim
    · subst B
      exact (hsmall (by decide +kernel)).elim
    · subst B
      exact (hsmall (by decide +kernel)).elim
    · subst B
      exact (hsmall (by decide +kernel)).elim
    · subst B
      exact (hsmall (by decide +kernel)).elim
    · subst B
      exact (hsmall (by decide +kernel)).elim
    · subst B
      cases e
      · left
        decide +kernel
      · exact (hshared 0 (by decide +kernel) (by decide +kernel) rfl).elim
    · subst B
      cases e
      · right
        decide +kernel
      · exact (hshared 0 (by decide +kernel) (by decide +kernel) rfl).elim
    · subst B
      cases e <;> left <;> decide +kernel
    · subst B
      cases e <;> right <;> decide +kernel
    · subst B
      cases e
      · left
        decide +kernel
      · exact (hshared 2 (by decide +kernel) (by decide +kernel) rfl).elim
  rcases horbit with h | h
  · refine ⟨Equiv.refl (Fin 5), ?_, ?_, ?_⟩
    · intro x y
      rfl
    · change ({0,2} : Finset (Fin 5)).image id = {0,2}
      simp only [Finset.image_id]
    · change (B.image id, e) ∈ R
      simpa only [Finset.image_id] using h
  · refine ⟨orbitTwoReflection, ?_, ?_, h⟩
    · intro x y
      obtain ⟨q, hq, hadj⟩ := (PaperFour.PentagonMaps.pentagon_maps (2 : Fin 5)).2
      change (x + 1 = y ∨ y + 1 = x) ↔
        ((2 - x) + 1 = 2 - y ∨ (2 - y) + 1 = 2 - x)
      simpa only [hq] using hadj x y
    · decide +kernel

end PaperFour.PentagonOrbit2

#print axioms PaperFour.PentagonOrbit2.pentagon_orbit_2
