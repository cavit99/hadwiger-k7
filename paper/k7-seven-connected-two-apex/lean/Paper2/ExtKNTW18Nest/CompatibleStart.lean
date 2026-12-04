module

public import Paper2.ExtKNTW18Nest.Maximisation
import Paper2.ExtKNTW18Nest.AnnularPinchedFinish
import Paper2.ExtKNTW18Nest.AnnularPinchedOrder
import Paper2.ExtKNTW18Nest.AnnularStrictFinish

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- Maximising the retained ring edges of a compatible weighted cut
recovers the full tightened nest, with the corresponding linear depth. -/
theorem restore_compatible_start (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀)
    {s d : ℕ} (hd : 1 ≤ d) {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : N.IsNest P C) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hcontain : ∀ j, P.Δ₀ ⊆ R j ∧ R j ⊆ P.Δ)
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (htight : ∀ i (J : Graph V E) (F : Set EuclideanPlane), IsGraphCircuit N.G J →
      IsClosedDisc F → discBd F = graphDrawingSubgraphU P.Γ J →
      P.Δ₀ ⊆ F → F ⊆ R i → (∀ j < i, R j ⊆ interior F) → F = R i)
    (W₀ : WeightedCut S U P C R d) :
    ∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧
      T.HasLinearDecompositionOfDepthLE (2 * (d + 2 * s)) := by
  apply restore_compatible_start_of_annular_transfer hcomp P hinner hd hC hR hbd hcontain hnest htight ⟨W₀⟩
  intro W i hprior hDR hsingle hno hlong
  obtain ⟨A⟩ := exists_compatible_annular_shell (W := W) hcomp hinner hC hR hbd hcontain hnest
    (htight i) hprior hDR hno hlong
  by_cases h : (W.disc ∩ discBd (R i)).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨v, hv, hvx, hxD⟩ :=
      annular_contact_is_ring_vertex P.Γ (hC.1 i).1 W.closedDisc (hR i) hDR (hbd i)
        W.normal hno hx
    let ι : EuclideanPlane → OnePoint EuclideanPlane := OnePoint.some
    have hι := (OnePoint.isOpenEmbedding_coe (X := EuclideanPlane)).injective
    have hxS : ι x ∈ A.drawing.drawing.V :=
      (A.drawing_points ⟨v, A.ring_vertices hv⟩).trans (congrArg ι hvx) ▸
        (A.drawing.iso.vertexEquiv ⟨v, A.ring_vertices hv⟩).2
    have hcontact : (ι '' W.disc) ∩ discBd (ι '' R i) = {ι x} := by
      rw [A.newBd]
      refine subset_antisymm ?_ (singleton_subset_iff.mpr
        ⟨mem_image_of_mem ι hx.1, mem_image_of_mem ι hx.2⟩)
      rintro y ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      exact mem_singleton_iff.mpr (congrArg ι (hsingle ⟨ha, hι hba ▸ hb⟩ hx))
    exact weighted_cut_at_pinched_annulus A hd (A.oldBd.symm ▸ mem_image_of_mem ι hxD) hxS hcontact
  · have hstrict : W.disc ⊆ interior (R i) := by
      intro x hx
      by_contra hn
      have hxR : x ∈ frontier (R i) := (hR i).isCompact.isClosed.frontier_eq.symm ▸ ⟨hDR hx, hn⟩
      exact h ⟨x, hx, frontier_eq_discBd_plane (hR i) ▸ hxR⟩
    exact weighted_cut_at_strict_annulus A hd hprior (htight i) hstrict

/-- Compatible-start KNTW Lemma 9.3 at the depth constant 79. -/
theorem compatible_start_kntw_lemma_9_3 (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀)
    {s : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : N.IsNest P C) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hcontain : ∀ j, P.Δ₀ ⊆ R j ∧ R j ⊆ P.Δ)
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (htight : ∀ i (J : Graph V E) (F : Set EuclideanPlane), IsGraphCircuit N.G J →
      IsClosedDisc F → discBd F = graphDrawingSubgraphU P.Γ J →
      P.Δ₀ ⊆ F → F ⊆ R i → (∀ j < i, R j ⊆ interior F) → F = R i)
    (W₀ : WeightedCut S U P C R 79) :
    ∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧
      T.HasLinearDecompositionOfDepthLE (2 * (79 + 2 * s)) :=
  restore_compatible_start hcomp P hinner (by decide) hC hR hbd hcontain hnest htight W₀

end Paper2.ExtKNTW18Nest
