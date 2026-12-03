module

public import GraphMinor.GM07.Section8
public import GraphMinor.Surface.Epstein
import GraphMinor.Surface.DiscArcs

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor.Surface

universe u

variable {S : Type u} [TopologicalSpace S]

/-- Every normal circle meeting the drawing in fewer than `r` vertices bounds a disc. -/
def HasFaceWidthAtLeast (D : Drawing S) (r : ℕ) : Prop :=
  ∀ F : Set S, IsOArc F → D.IsNormal F → (F ∩ D.V).ncard < r →
    ∃ Δ, IsClosedDisc Δ ∧ discBd Δ = F

theorem closedSurface_isSurface (hS : IsClosedSurface S) : IsSurface S :=
  ⟨hS.1, hS.2.1, fun x => (hS.2.2 x).isManifoldPoint⟩

theorem closedSurface_bd_eq_empty (hS : IsClosedSurface S) : bd S = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx => hx (hS.2.2 x)

variable [ConnectedSpace S]

/-- The short-disc condition in DT Theorem 23 is the representativity condition of GM XI. -/
theorem hasFaceWidthAtLeast_iff_isRepresentative (hS : IsClosedSurface S)
    (D : Drawing S) (r : ℕ) : HasFaceWidthAtLeast D r ↔ D.IsRepresentative r := by
  constructor
  · intro h
    refine ⟨inferInstance, fun F hF hnormal hcard => ?_⟩
    obtain ⟨Δ, hΔ, rfl⟩ := h F hF hnormal hcard
    exact isNullHomotopicOArcIn_of_subset_disc hF (subset_univ Δ) hΔ
      (discBd_subset Δ)
  · intro h F hF hnormal hcard
    obtain ⟨Δ, _, hΔ, hbd⟩ := epstein_first (closedSurface_isSurface hS) hF
      (subset_univ F) (by rw [closedSurface_bd_eq_empty hS]; exact disjoint_bot_right)
      (h.2 F hF hnormal hcard)
    exact ⟨Δ, hΔ, hbd⟩

/-- On a closed non-spherical surface, GM VII's `alpha` is at least the face-width.
A solid nonplanar normal set contains a non-null-homotopic normal circle. -/
theorem le_alpha_of_faceWidth (hS : IsClosedSurface S) (hns : ¬ IsSphere S)
    {D : Drawing S} {r : ℕ} (h : HasFaceWidthAtLeast D r) : r ≤ GraphMinor.GM07.alpha D := by
  let : T2Space S := hS.2.1
  have hs := closedSurface_isSurface hS
  have hbd := closedSurface_bd_eq_empty hS
  have hrep := (hasFaceWidthAtLeast_iff_isRepresentative hS D r).mp h
  obtain ⟨X, hX⟩ := GraphMinor.GM07.gm07_alpha_exists_core S hs inferInstance hbd hns D
  unfold GraphMinor.GM07.alpha
  refine le_csInf ⟨(X ∩ D.V).ncard, X, hX, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩
  by_contra! hYsmall
  apply hY.2.2.2
  refine Or.inl ((GraphMinor.GM07.theorem_5_1_of_not_isSphere hs (.inl hns) hY.1).mpr ?_)
  intro F hF hFY
  have hnormal : D.IsNormal F := fun _ hx => hY.2.2.1 ⟨hFY hx.1, hx.2⟩
  have hcard : (F ∩ D.V).ncard < r :=
    (Set.ncard_le_ncard (inter_subset_inter_left _ hFY)
      (D.finite_V.subset inter_subset_right)).trans_lt hYsmall
  exact (GraphMinor.GM07.isPlanar_iff_isNullHomotopicOArc_of_isOArc hs hF).mpr (hrep.2 F hF hnormal hcard)

end Paper2.ExtDT2014
