module

public import Paper2.Surfaces.ProjectiveExclusion
import Paper2.Surfaces.KleinSplitIntegration

/-! The sphere-only conclusion for high-order arrangements. -/

public section

namespace Paper2.Surfaces

open SimpleGraph

/-- Theorem 3.8. A sufficiently high-order linked skeleton in a
seven-connected \(K_7\)-minor-free host is spherical. -/
theorem theorem_3_8 (ext : SurfaceExternalInputs)
    (hDT : DT2014_28Placed) (h32 : DT2014_32Statement) (h28 : TWLemma28) (h31 : TWLemma31)
    (hRootedMinor : DT2014RootedMinor)
    (hEuler : ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      SimpleDrawing .projective G → edgeCount G ≤ 3 * order V)
    (hAnnulus : AnnulusRerouting) :
    ∃ θ : ℕ, 1 ≤ θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V)
      (C : ArrangementSkeleton G), IsSevenConnected G → ¬ HasK7Minor G →
      θ ≤ C.respectful.order → C.surface = .sphere :=
  theorem_3_8_of_triangulations ext (klein_triangulation_exclusion ext)
    (projective_triangulation_exclusion ext hDT h32 h28 h31 hRootedMinor hEuler hAnnulus)

end Paper2.Surfaces
