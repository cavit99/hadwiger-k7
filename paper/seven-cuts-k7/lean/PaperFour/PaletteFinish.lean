import PaperFour.Glue

namespace PaperFour.PaletteFinish
open C21 C21.Graph Finset
open scoped Classical
theorem palette_finish : ∀ (G : Graph) (q : ℕ) (A B U W : Finset (Fin G.n)) (f g : Fin G.n → Fin q),
    SevenColour.CriticalAt q G → G.Separated A B →
    (∀ x, x ∈ U ∪ W ↔ x ∉ A ∧ x ∉ B) →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) →
    (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) →
    Set.InjOn f (↑U : Set (Fin G.n)) → Set.InjOn g (↑U : Set (Fin G.n)) →
    (∀ x ∈ U, ∀ y ∈ W, f x ≠ f y ∧ g x ≠ g y) →
    (∀ x ∈ W, ∀ y ∈ W, f x = f y ↔ g x = g y) → False := by
  intro G q A B U W f g hcrit hsep hcov hf hg hfInj hgInj hdisj hW
  apply hcrit.1
  apply Glue.partition_glue G q A B f g hsep hf hg
  intro x hxA hxB y hyA hyB
  have hx : x ∈ U ∪ W := (hcov x).2 ⟨hxA, hxB⟩
  have hy : y ∈ U ∪ W := (hcov y).2 ⟨hyA, hyB⟩
  rw [mem_union] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hxS : x ∈ (↑U : Set (Fin G.n)) := mem_coe.mpr hx
    have hyS : y ∈ (↑U : Set (Fin G.n)) := mem_coe.mpr hy
    constructor
    · intro h
      exact congrArg g (hfInj hxS hyS h)
    · intro h
      exact congrArg f (hgInj hxS hyS h)
  · have hne := hdisj x hx y hy
    constructor
    · intro h
      exact absurd h hne.1
    · intro h
      exact absurd h hne.2
  · have hne := hdisj y hy x hx
    constructor
    · intro h
      exact absurd h.symm hne.1
    · intro h
      exact absurd h.symm hne.2
  · exact hW x hx y hy

end PaperFour.PaletteFinish

#print axioms PaperFour.PaletteFinish.palette_finish
