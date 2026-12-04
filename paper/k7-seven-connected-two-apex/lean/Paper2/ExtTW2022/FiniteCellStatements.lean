module

public import Paper2.Surfaces.TWRendition

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Surface

/-- The requested closed-surface, finite-cell statement of Lemma 28. -/
@[expose] def TWLemma28_finiteCells : Prop :=
  ∀ {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V}
    {Ω : CyclicPerm V} {θ n : ℕ} (_hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (C : R.Nest n),
    R.rendition.dec.cells.Finite → 2 ≤ θ → 0 < n → n ≤ θ / 2 → C.IsRendition →
    R.rendition.dec.VortexDepthAtMost R.vortex θ → R.IsTight θ ∨ ∃ D : R.Nest n, D.Smaller C

/-- The requested closed-surface, finite-cell statement of Lemma 31. -/
@[expose] def TWLemma31_finiteCells : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {θ t n : ℕ} (_hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (C : R.Nest n),
    R.rendition.dec.cells.Finite → 0 < t → t ≤ θ → 12 * t ^ 2 + c ≤ n →
    C.IsRendition → R.IsTight θ → R.rendition.dec.VortexDepthAtMost R.vortex θ →
    TWVortexFreeSide S G Ω (12 * θ * (t - 1)) ∨ IsMinor (shallowVortexGrid t) G

end Paper2.ExtTW2022
