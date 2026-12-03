module

public import Paper2.HighTangle.CleanDiscThreshold
public import Paper2.HighTangle.CleanWallFanPacking

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface Set

/-- The absolute order bound from Theorem 4.9, with the remaining
one-apex dispersion and packed-fan conclusions as explicit premises. -/
theorem high_tangle_of_receiver_and_packed_fans (D : ArrangementProjection)
    (ext : HighTangleExternalInputs D) (sphere : SphereOnlyTangle D) (surgery : VortexSurgery D)
    (one : OneDispersedInClearedCut)
    (ladder : ∀ {n a₁ u₁ b₁ h b guards width : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G}
      {A₀ : Set (Fin n)} (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
      {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
      (S : cut.CleanWallSystem C (20 + (33 * ((104 - 1) ^ 2 + 1) * 3 + 5)) guards width),
      IsSevenConnected G → ¬ HasK7Minor G → cut.HasPackedWallFans S (33 * ((104 - 1) ^ 2 + 1)) → IsTwoApex G) :
    HighTangleConclusion := by
  let u : ℕ := 33 * ((104 - 1) ^ 2 + 1)
  obtain ⟨a₁, u₁, b₁, makeCut⟩ := spherical_cut_of_high_tangle D ext.DT2014 sphere surgery
  choose g pack using fun a => SphericalCut.pack_clean_wall_fans (a₁ := a₁ a) (u₁ := u₁ a) ext.LT2019 ext.FMW2013 u
  let w (a : ℕ) := shortStarGridWidth (a₁ a) (u₁ a) (g a)
  choose order horder clean using fun a => clean_wall_system_of_one_dispersed ext (b₁ a) (20 + (u * 3 + 5)) (g a + 1) (w a) one
  obtain ⟨Θ, hΘ, cutOf⟩ := makeCut order horder
  refine ⟨Θ, hΘ, ?_⟩
  intro n G hc hfree ht
  obtain ⟨A₀, T, _, ⟨cut⟩⟩ := cutOf G hc hfree ht
  rcases clean A₀.ncard cut hc hfree le_rfl with htwo | ⟨_, C, ⟨S⟩⟩
  · exact htwo
  · exact ladder cut S hc hfree (pack A₀.ncard cut S hc hfree)

end Paper2.HighTangle
