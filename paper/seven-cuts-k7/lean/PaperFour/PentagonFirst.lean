import PaperFour.PentagonMaps

namespace PaperFour.PentagonFirst
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_first : ∀ A : Finset (Fin 5), A ∈ [(∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),({2} : Finset (Fin 5)),({3} : Finset (Fin 5)),({4} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),({0,3} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),({2,4} : Finset (Fin 5))] → ∃ p : Fin 5 ≃ Fin 5, (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x))) ∧ A.image p ∈ [(∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),({0,2} : Finset (Fin 5))] := by
  intro A hA
  suffices hrot : ∃ k : Fin 5,
      A.image (fun x => x + k) ∈ [(∅ : Finset (Fin 5)), {0}, {0, 2}] by
    obtain ⟨k, hk⟩ := hrot
    obtain ⟨p, hp, hadj⟩ := (PaperFour.PentagonMaps.pentagon_maps k).1
    have hleft : ∀ a b : Fin 5, a + b - b = a := by decide
    have hright : ∀ a b : Fin 5, a - b + b = a := by decide
    let e : Fin 5 ≃ Fin 5 :=
      { toFun := fun x => x + k
        invFun := fun x => x - k
        left_inv := fun x => hleft x k
        right_inv := fun x => hright x k }
    simp only [hp] at hadj
    exact ⟨e, hadj, hk⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with h | h | h | h | h | h | h | h | h | h | h
  · subst A
    exact ⟨0, by decide⟩
  · subst A
    exact ⟨0, by decide⟩
  · subst A
    exact ⟨4, by decide⟩
  · subst A
    exact ⟨3, by decide⟩
  · subst A
    exact ⟨2, by decide⟩
  · subst A
    exact ⟨1, by decide⟩
  · subst A
    exact ⟨0, by decide⟩
  · subst A
    exact ⟨2, by decide⟩
  · subst A
    exact ⟨4, by decide⟩
  · subst A
    exact ⟨1, by decide⟩
  · subst A
    exact ⟨3, by decide⟩

end PaperFour.PentagonFirst

#print axioms PaperFour.PentagonFirst.pentagon_first
