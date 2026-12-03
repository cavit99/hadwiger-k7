module

public import Paper2.HighTangle.VortexHandoff
public import Paper2.HighTangle.ZoneClearing
import GraphMinor.GM11.Section91
import GraphMinor.GM11.Theorem66
import GraphMinor.GM16.Metric
import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface Set

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Vertex-atom distances of the respectful metric have the three properties
needed for dispersion and covering. -/
theorem vertex_tangle_distance {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {d : Set S → Set S → ℕ}
    (hS : IsClosedSurface S) (hMetric : GM14.HasTangleMetric H θ T d) :
    VertexTangleDistance H d := by
  classical
  obtain ⟨hResp, K, ins, hK, hSlope, heq⟩ := hMetric
  have : ConnectedSpace S := hResp.1.1
  have atom (x : H.V) : ({x.val} : Set S) ∈ H.A := Or.inl (Or.inl ⟨x.val, x.2, rfl⟩)
  have hs := GM11.isSlope_of_derived (Γ := GM11.PaintingOrDrawing.drawing H)
    hS (GM11.IsTangle.isPretangle hResp.2.1) hK.2.1.1 hSlope
  dsimp only [VertexTangleDistance]
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩
  · rw [heq _ (atom x) _ (atom x)]
    simp [GM14.tangleMetric]
  · rw [heq _ (atom x) _ (atom y), heq _ (atom y) _ (atom x)]
    by_cases he : x = y
    · subst y
      rfl
    · have hne : ({x.val} : Set S) ≠ {y.val} := by
        intro h
        exact he (Subtype.ext (singleton_eq_singleton_iff.1 h))
      let good (a b : Set S) : Prop :=
        ∃ (u : S) (W : GraphWalk K.toGraph u u) (a' b' : Set S),
          GM14.IsCorrespondingAtom H K a a' ∧ GM14.IsCorrespondingAtom H K b b' ∧
          W.length < 2 * θ ∧ a' ⊆ GM11.insWalk ins K W ∧ b' ⊆ GM11.insWalk ins K W
      let lengths (a b : Set S) : Set ℕ := {k | GM11.MetricWitness H K ins θ a b k}
      have good_symm : good {x.val} {y.val} = good {y.val} {x.val} := by
        apply propext
        constructor <;> rintro ⟨u, W, a, b, ha, hb, hlen, h₁, h₂⟩ <;>
          exact ⟨u, W, b, a, hb, ha, hlen, h₂, h₁⟩
      have lengths_symm : lengths {x.val} {y.val} = lengths {y.val} {x.val} := by
        ext k
        constructor <;> rintro ⟨u, W, a, b, ha, hb, hlen, hk, h₁, h₂⟩ <;>
          exact ⟨u, W, b, a, hb, ha, hlen, hk, h₂, h₁⟩
      change (if ({x.val} : Set S) = {y.val} then 0 else
        if good {x.val} {y.val} then sInf (lengths {x.val} {y.val}) else θ) =
        (if ({y.val} : Set S) = {x.val} then 0 else
          if good {y.val} {x.val} then sInf (lengths {y.val} {x.val}) else θ)
      simp only [hne, Ne.symm hne, ite_false, good_symm, lengths_symm]
  · rw [heq _ (atom x) _ (atom z), heq _ (atom x) _ (atom y), heq _ (atom y) _ (atom z)]
    exact GM11.tangleMetric_triangle hS hK.2.1 hs _ _ _

/-- The concrete sphere used by the linked arrangement projection. -/
theorem sphereSpace_isSphere : IsSphere SphereSpace :=
  ⟨(onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := EuclideanPlane) (by simp)).symm⟩

theorem sphereSpace_isClosedSurface : IsClosedSurface SphereSpace :=
  (GM11.IsSphere.isClosedSurface sphereSpace_isSphere).1

/-- The sphere cut's respectful tangle supplies the initial metric for the
dispersion tests. -/
theorem SphericalCut.exists_tangle_metric {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)}
    {T : HostTangle G} {A₀ : Set (Fin n)} (cut : SphericalCut T A₀ a₁ u₁ b₁ h) :
    ∃ d, GM14.HasTangleMetric cut.coreDrawing.drawing cut.respectfulOrder cut.orientation d :=
  GM16.exists_tangleMetric sphereSpace_isClosedSurface cut.respectful

end Paper2.HighTangle
