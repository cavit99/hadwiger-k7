import PaperFour.OnePin

namespace PaperFour.MonoNormalize
open C21 C21.Graph Finset
open scoped Classical
theorem mono_normalize : ∀ (G : Graph) (q : ℕ) (U : Finset (Fin G.n)) (f : Fin G.n → Fin q) (a i j : Fin q), U.card + 2 ≤ q →
    (∀ x ∈ U, f x ≠ a) →
    ∃ e : Equiv.Perm (Fin q), e a = i ∧ ∀ x ∈ U, e (f x) ≠ i ∧ e (f x) ≠ j := by
  intro G q U f a i j hU ha
  let S : Finset (Fin q) := Finset.image f U
  let F : Finset (Fin q) := insert i (insert j (∅ : Finset (Fin q)))
  have haS : a ∉ S := by
    intro hmem
    obtain ⟨x, hxU, hfx⟩ := (Finset.mem_image).1 hmem
    exact ha x hxU hfx
  have hiF : i ∈ F := Finset.mem_insert_self i (insert j (∅ : Finset (Fin q)))
  have hjF : j ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self j (∅ : Finset (Fin q)))
  have hSF : S.card + F.card ≤ q := by
    have hScard : S.card ≤ U.card := Finset.card_image_le
    have hFcard : F.card ≤ 2 := by
      calc
        F.card ≤ (insert j (∅ : Finset (Fin q))).card + 1 :=
          Finset.card_insert_le i (insert j (∅ : Finset (Fin q)))
        _ ≤ (∅ : Finset (Fin q)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le j (∅ : Finset (Fin q))) 1
        _ = 2 := by rw [Finset.card_empty]
    exact le_trans (Nat.add_le_add hScard hFcard) hU
  obtain ⟨e, hea, heS⟩ := PaperFour.OnePin.rename_one_pin q S F a i haS hiF hSF
  refine ⟨e, hea, ?_⟩
  intro x hxU
  have hxF : e (f x) ∉ F := heS (f x) (Finset.mem_image_of_mem f hxU)
  refine ⟨?_, ?_⟩
  · intro h
    exact hxF (by rw [h]; exact hiF)
  · intro h
    exact hxF (by rw [h]; exact hjF)

end PaperFour.MonoNormalize

#print axioms PaperFour.MonoNormalize.mono_normalize
