module

public import Paper2.Integration.SectionThreeInputs
public import Paper2.Integration.PlacedSurgery

@[expose] public section

namespace Paper2.Integration

open SimpleGraph Surfaces

theorem theorem_3_8_of_arrangements (hHT2018 : HT2018SurfaceInput)
    (hDT : DT2014_28Placed) (h32 : DT2014_32Statement)
    (hTW28 : TWLemma28) (hTW31 : TWLemma31) (hAnnulus : AnnulusRerouting) :
    ∃ θ : ℕ, 1 ≤ θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V)
      (C : ArrangementSkeleton G), IsSevenConnected G → ¬ HasK7Minor G →
      θ ≤ C.respectful.order → C.surface = .sphere :=
  Surfaces.theorem_3_8 (surfaceExternalInputs_of_HT2018 hHT2018)
    hDT h32 hTW28 hTW31 dt2014RootedMinor projectiveEuler hAnnulus

theorem placedSphereOnly_of_arrangements (hHT2018 : HT2018SurfaceInput)
    (hDT : DT2014_28Placed) (h32 : DT2014_32Statement)
    (hTW28 : TWLemma28) (hTW31 : TWLemma31) (hAnnulus : AnnulusRerouting) :
    HighTangle.SphereOnlyTangle placedArrangementProjection :=
  placedSphereOnly_of_theorem_3_8
    (theorem_3_8_of_arrangements hHT2018 hDT h32 hTW28 hTW31 hAnnulus)

end Paper2.Integration
