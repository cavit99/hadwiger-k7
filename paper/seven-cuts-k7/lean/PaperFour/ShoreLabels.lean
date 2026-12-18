import PaperFour

namespace PaperFour.ShoreLabels
open C21 C21.Graph Finset
open scoped Classical
theorem shore_labels : ∀ (n k : ℕ) (R : Finset (Fin n)), R.card = k → ∃ r : Fin k → Fin n, Function.Injective r ∧ (∀ x, x ∈ R ↔ ∃ i, r i = x) := by
  intro n k R hR
  have hcard : Fintype.card ↥R = k := by
    simpa only [Fintype.card_coe] using hR
  let e : ↥R ≃ Fin k := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => (e.symm i).val, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro x
    constructor
    · intro hx
      let a : ↥R := ⟨x, hx⟩
      refine ⟨e a, ?_⟩
      change (e.symm (e a)).val = a.val
      rw [e.symm_apply_apply]
    · rintro ⟨i, hi⟩
      change (e.symm i).val = x at hi
      rw [← hi]
      exact (e.symm i).property

end PaperFour.ShoreLabels

#print axioms PaperFour.ShoreLabels.shore_labels
