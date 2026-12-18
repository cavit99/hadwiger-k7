import PaperFour.SpareExtend

namespace PaperFour.OnePin
open C21 C21.Graph Finset
open scoped Classical
theorem rename_one_pin : ∀ (q : ℕ) (S F : Finset (Fin q)) (a i : Fin q),
    a ∉ S → i ∈ F → S.card + F.card ≤ q →
    ∃ e : Equiv.Perm (Fin q), e a = i ∧ ∀ x ∈ S, e x ∉ F := by
  intro q S F a i ha hi hcard
  obtain ⟨e, he⟩ := PaperFour.SpareExtend.prescribe_colours q S F hcard
  refine ⟨e.trans (Equiv.swap i (e a)), ?_, ?_⟩
  · rw [Equiv.trans_apply]
    exact Equiv.swap_apply_right i (e a)
  · intro x hx
    rw [Equiv.trans_apply]
    have hxi : e x ≠ i := by
      intro h
      apply he x hx
      rw [h]
      exact hi
    have hxa : e x ≠ e a := by
      intro h
      exact ha (e.injective h ▸ hx)
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxa]
    exact he x hx

end PaperFour.OnePin

#print axioms PaperFour.OnePin.rename_one_pin
