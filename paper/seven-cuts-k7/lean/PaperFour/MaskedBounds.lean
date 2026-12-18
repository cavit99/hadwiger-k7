import PaperFour

namespace PaperFour.MaskedBounds
open C21 C21.Graph Finset
open scoped Classical
theorem masked_bounds : ∀ (G : Graph) (T : Finset (Fin G.n)), (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, G.graphᶜ.Adj a b → G.graphᶜ.Adj b c → ¬ G.graphᶜ.Adj c a) → (∀ I ⊆ T, G.graphᶜ.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 4) → ∀ F : SimpleGraph (Fin G.n), (∀ x y, F.Adj x y ↔ x ∈ T ∧ y ∈ T ∧ G.graphᶜ.Adj x y) → (∀ a b c : Fin G.n, F.Adj a b → F.Adj b c → ¬ F.Adj c a) ∧ (∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) → U.card ≤ 4) := by
  intro G T hTriangle hBound F hMask
  constructor
  · intro a b c hab hbc hca
    obtain ⟨ha, hb, hab'⟩ := (hMask a b).mp hab
    obtain ⟨_, hc, hbc'⟩ := (hMask b c).mp hbc
    exact hTriangle a ha b hb c hc hab' hbc' ((hMask c a).mp hca).2.2
  · intro U hUT hU
    apply hBound U hUT
    change (↑U : Set (Fin G.n)).Pairwise (fun x y => ¬ G.graphᶜ.Adj x y)
    intro x hx y hy _ hxy
    have hxU : x ∈ U := hx
    have hyU : y ∈ U := hy
    exact hU x hxU y hyU ((hMask x y).mpr ⟨hUT hxU, hUT hyU, hxy⟩)

end PaperFour.MaskedBounds

#print axioms PaperFour.MaskedBounds.masked_bounds
