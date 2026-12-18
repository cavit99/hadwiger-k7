import PaperFour

namespace PaperFour.MaskedComplement
open C21 C21.Graph Finset
open scoped Classical
theorem masked_complement : ∀ (G : Graph) (T : Finset (Fin G.n)), ∃ F : SimpleGraph (Fin G.n), (∀ x y, F.Adj x y ↔ x ∈ T ∧ y ∈ T ∧ G.graphᶜ.Adj x y) := by
  intro G T
  refine ⟨{ Adj := fun x y => x ∈ T ∧ y ∈ T ∧ G.graphᶜ.Adj x y
            symm := ?_
            loopless := ?_ }, ?_⟩
  · first | intro x y h | constructor <;> intro x y h
    exact ⟨h.2.1, h.1, h.2.2.symm⟩
  · first | intro x h | constructor <;> intro x h
    exact (G.graphᶜ).ne_of_adj h.2.2 rfl
  · intro x y
    rfl

end PaperFour.MaskedComplement

#print axioms PaperFour.MaskedComplement.masked_complement
