module

public import Paper2.ExtLinkages.LargeSociety

@[expose] public section

namespace Paper2.ExtLinkages

open GraphMinor.GM09

/-- A subsequence of the rings uses the same presentation. -/
theorem isNest_subsequence {V E : Type} {N : Neighborhood V E} {D : Presentation N}
    {a b : ℕ} {C : Fin b → Graph V E} (hC : N.IsNest D C)
    {index : Fin a → Fin b} (hindex : StrictMono index) : N.IsNest D (C ∘ index) := by
  obtain ⟨hc, hd, K, hK, hKD, hm⟩ := hC
  exact ⟨fun i => hc (index i), fun i j h => hd (hindex.injective.ne h), K ∘ index,
    fun i => hK (index i), fun i => hKD (index i), fun i j h => hm _ _ (hindex.monotone h)⟩

/-- A nested society keeps its nesting at every smaller depth. -/
theorem IsNestedSociety.of_le {V E : Type} {S : Society V E} {a b : ℕ}
    (h : IsNestedSociety S b) (hab : a ≤ b) : IsNestedSociety S a := by
  obtain ⟨T, N, htr, D, C, hD, hC⟩ := h
  let index (i : Fin a) : Fin b := i.castLE hab
  exact ⟨T, N, htr, D, C ∘ index, hD, isNest_subsequence hC (fun _ _ h => h)⟩

end Paper2.ExtLinkages
