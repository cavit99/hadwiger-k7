module

public import Paper2.HighTangle.CleanDiscWallSystem
public import Paper2.HighTangle.WheelTwoDispersed

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface Set

/-- The one-dispersed-apex implication in the drawing that remains after
clearing any other major apex. -/
abbrev OneDispersedInClearedCut : Prop :=
  ∀ faces : ℕ, ∃ r m : ℕ,
      ∀ {n a₁ u₁ b h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
        (cut : SphericalCut T A₀ a₁ u₁ b h), IsSevenConnected G → ¬ HasK7Minor G →
        ∀ (C : TrackedClearing cut.coreDrawing.drawing cut.designated faces)
          {θ : ℕ} {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
          {d : Set SphereSpace → Set SphereSpace → ℕ}, GM14.HasTangleMetric C.drawing θ t d →
          r ≤ θ → ∀ a ∈ cut.major, (∀ c ∈ cut.major, c ≠ a → cut.apexNeighbours C.drawing c = ∅) →
          cut.ApexDispersed C.drawing d r m a → IsTwoApex G

/-- The wall-based clean-disc reduction uses the two-dispersed theorem at
its original face budget and the remaining dispersion test at the
increased face budget. -/
theorem clean_wall_system_of_one_dispersed {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) (faceBound rings guards width : ℕ)
    (one : OneDispersedInClearedCut) :
    ∃ order : ℕ, 1 ≤ order ∧ ∀ {n a₁ u₁ h : ℕ} {G : SimpleGraph (Fin n)}
      {T : HostTangle G} {A₀ : Set (Fin n)} (cut : SphericalCut T A₀ a₁ u₁ faceBound h),
      IsSevenConnected G → ¬ HasK7Minor G → order ≤ h →
      IsTwoApex G ∨ ∃ (b : ℕ) (C : TrackedClearing cut.coreDrawing.drawing cut.designated b),
        Nonempty (cut.CleanWallSystem C rings guards width) := by
  let m₁ := (faceBound + 1) * 12
  obtain ⟨r₁, hr₁, two⟩ := two_dispersed_apices ext.DT2014_rooted ext.Yu2003 faceBound
  obtain ⟨r₂, m₂, one'⟩ := one (faceBound + (m₁ - 1))
  obtain ⟨reserve, _, clean⟩ := SphericalCut.clean_wall_system_or_two_apex ext.DT2014_rooted
    ext.DT2014_zones ext.DT2014_clearing faceBound rings guards width r₁ m₁ r₂ m₂
  let budget := apexClearingCost r₁ m₁ + max r₂ (apexClearingCost r₂ m₂ + reserve)
  let order := max r₁ budget
  refine ⟨order, hr₁.trans (le_max_left _ _), ?_⟩
  intro n a₁ u₁ h G T A₀ cut hc hfree hh
  have horder : order ≤ cut.respectfulOrder := hh.trans cut.order_bound
  rcases clean cut ((le_max_left _ _).trans horder) ((le_max_right _ _).trans horder)
      (fun hMetric => two cut hc hfree hMetric) (one' cut hc hfree) with htwo | ⟨C, hC⟩
  · exact Or.inl htwo
  · exact Or.inr ⟨_, C, hC⟩

end Paper2.HighTangle
