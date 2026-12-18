import PaperFour

namespace PaperFour.OppositeDoubles
open C21 C21.Graph Finset
open scoped Classical
theorem opposite_doubles : ∀ (V : Type) (T : Finset (Finset V)) (A B : Finset V → Prop), (∀ x ∈ T, A x) → (∀ x, A x → ¬ B x) → (∀ q : Finset V, q.card = 2 → (∃ x ∈ T, q ⊆ x) → B q ∨ ∃ x ∈ T, q ⊆ x ∧ B x) → ∀ q : Finset V, q.card = 2 → (∃ x ∈ T, q ⊆ x) → B q ∧ ¬ A q := by
  intro V T A B hA hdisjoint hext q hcard hsub
  have hB : B q := by
    rcases hext q hcard hsub with hq | ⟨x, hx, _, hxB⟩
    · exact hq
    · exact (hdisjoint x (hA x hx) hxB).elim
  exact ⟨hB, fun hqA => hdisjoint q hqA hB⟩

end PaperFour.OppositeDoubles

#print axioms PaperFour.OppositeDoubles.opposite_doubles
