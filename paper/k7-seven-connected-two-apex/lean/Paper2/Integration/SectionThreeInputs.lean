module

public import Paper2.Integration.SurfaceLiterature
public import Paper2.Integration.SectionThreeSkeleton
public import Paper2.Integration.Koman

@[expose] public section

namespace Paper2.Integration

open GraphMinor Surface Surfaces SimpleGraph Set

/-- The enlargement conclusion required by the Section 3 surface proof. -/
def HT2018SurfaceInput : Prop :=
  ∀ {U V : Type} [Finite U] [Finite V] {F : SimpleGraph U} {G : SimpleGraph V}
    {D : HegdeThomas.Disks F}, WeaklyFourConnected F → WeaklyFourConnected G →
    IsMinor F G → HegdeThomas.IsDiskSystem D →
    ¬ HegdeThomas.HasLocallyPlanarExtension D G →
    ∃ (W : Type) (E : SimpleGraph W), HegdeThomas.Enlargement D E ∧ IsMinor E G

theorem surfaceExternalInputs_of_HT2018 (hHT2018 : HT2018SurfaceInput) :
    SurfaceExternalInputs where
  DT2014_23 := dt2014_23_surface
  DT2014_28_skeleton := dt2014_28_skeleton_of_models surfaceKind_of_model
  HT2018_2_1 := hHT2018
  Koman1969 := ⟨Koman.kleinMissing_drawing, Koman.koman1969⟩
  TW2022_K7 := tw2022_surface_k7
  kleinEuler := kleinSurfaceEuler

end Paper2.Integration
