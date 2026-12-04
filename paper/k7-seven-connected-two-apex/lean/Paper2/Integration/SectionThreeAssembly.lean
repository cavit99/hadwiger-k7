module

public import Paper2.Integration.SectionThreeInputs
public import Paper2.Integration.PlacedSurgery
public import Paper2.Integration.PlacedArrangements
public import Paper2.Integration.DT2014DiscClustering
import Paper2.Integration.TangleLinkages
import Paper2.HighTangle.AnnulusDrawing
import Paper2.Surfaces.KleinSplitIntegration

@[expose] public section

namespace Paper2.Integration

open SimpleGraph Surfaces

theorem placedDT2014_28_projection : HighTangle.DT2014_28_projection placedArrangementProjection :=
  placedProjection_of_DT2014 dt2014_28Placed

/-- Lemma 2.2 for the six paths and six working rings in Section 3. -/
theorem annulusRerouting : AnnulusRerouting := by
  intro S _ _ _ hS H Δ Δ₀ hΔ hH R hNest hRim hCard hInner X Y hX hY P hP hDisjoint
  exact HighTangle.annulus dkw2012_5_1 hS hΔ hH (t := 6) (s := 6) (by decide)
    R hNest hRim hCard hInner X Y hX hY P hP hDisjoint

theorem klein_triangulation_exclusion_unconditional : KleinTriangulationExclusion :=
  klein_triangulation_exclusion surfaceExternalInputs

/-- Theorem 3.2, including the minimum-degree consequence for the same triangulation. -/
theorem theorem_3_2_unconditional :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (D : SimpleDrawing .klein T),
      Triangulates D ∧ IsKConnected 4 T ∧
      (∀ {V : Type} [Finite V] (G : SimpleGraph V), WeaklyFourConnected G →
        IsMinor T G → HasSurfaceEmbedding .klein G ∨ HasK7Minor G) ∧
      (∀ {V : Type} [Finite V] (G : SimpleGraph V), WeaklyFourConnected G →
        ¬ HasK7Minor G → MinDegree G 7 → ¬ IsMinor T G) := by
  obtain ⟨n, T, D, hTriangulates, hConnected, hExclusion⟩ :=
    klein_triangulation_exclusion_unconditional
  refine ⟨n, T, D, hTriangulates, hConnected, hExclusion, ?_⟩
  intro V _ G hconn hfree hDegree hminor
  exact hfree (klein_obstruction_of_minDegree surfaceExternalInputs hconn hDegree
    (hExclusion G hconn) hminor)

theorem corollary_3_3_unconditional :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {U V E : Type} [Finite V] (G : SimpleGraph V)
      (C : LooplessMultigraph U E) (D : MultigraphDrawing .klein C),
      IsSevenConnected G → ¬ HasK7Minor G → D.drawing.IsTwoCell →
      IsMinor C.underlying G →
      ¬ (FaceWidthAtLeast D.drawing r ∨ ∃ T : RespectfulTangle D.drawing, r ≤ T.order) :=
  cor_3_3_of_triangulation surfaceExternalInputs klein_triangulation_exclusion_unconditional

theorem theorem_3_8_unconditional :
    ∃ θ : ℕ, 1 ≤ θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V)
      (C : ArrangementSkeleton G), IsSevenConnected G → ¬ HasK7Minor G →
      θ ≤ C.respectful.order → C.surface = .sphere :=
  Surfaces.theorem_3_8 surfaceExternalInputs dt2014_28Placed dt2014_32Statement
    dt2014RootedMinor projectiveEuler annulusRerouting

theorem sphereOnlyTangle_unconditional :
    HighTangle.SphereOnlyTangle placedArrangementProjection :=
  placedSphereOnly_of_theorem_3_8 theorem_3_8_unconditional

theorem vortexSurgery_unconditional :
    HighTangle.VortexSurgery placedArrangementProjection :=
  placedVortexSurgery_of_inputs surfaceExternalInputs dt2014_32Statement

end Paper2.Integration
