module

public import Paper2.ExtTW2022.Lemma28DrawnFull
public import Paper2.ExtTW2022.Lemma31Drawn

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

/-- A globally minimal grounded nest gives the drawn vortex-removal
alternative at each fixed grid order. The depth constant may depend on
the grid order. -/
theorem tw_killing_vortex_of_minimal_nest_at_fixed_order (t : ℕ) (ht : 0 < t) :
    ∃ c : ℕ, 0 < c ∧ ∀ {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
      {G : SimpleGraph V} {Ω : CyclicPerm V} (_ : IsClosedSurface S)
      (R : TWCylindricalRendition (S := S) G Ω) (_ : HasCleanCells R)
      (_ : R.rendition.dec.cells.Finite) {n θ : ℕ} (N : R.Nest n) (_ : N.IsRendition)
      (_ : t ≤ θ) (_ : 12 * t ^ 2 + c ≤ n) (_ : n ≤ θ / 2)
      (_ : R.rendition.dec.VortexDepthAtMost R.vortex θ) (_ : ∀ N' : R.Nest n, ¬ N'.Smaller N),
      TWVortexFreeSide S G Ω (12 * θ * (t - 1)) ∨ IsMinor (shallowVortexGrid t) G := by
  obtain ⟨c, hc, hRemove⟩ := twLemma31_drawn_at_fixed_order t ht
  refine ⟨c, hc, ?_⟩
  intro S V _ _ _ G Ω hS R hClean hFinite n θ N hN htθ hn hSize hDepth hMin
  have hTwo : 2 ≤ n := by
    have hPower : 0 < t ^ 2 := pow_pos ht _
    omega
  have hθ : 2 ≤ θ := by omega
  rcases twLemma28_drawn hS R hClean hFinite N hN hTwo hθ hSize hDepth with hTight | ⟨N', hLess⟩
  · exact hRemove hS R hClean N hN htθ hn hTight
  · exact (hMin N' hLess).elim

end Paper2.ExtTW2022
