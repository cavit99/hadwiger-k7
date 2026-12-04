module

public import Paper2.ExtKNTW18Leaps.NormalDisc
public import Paper2.ExtKNTW18Leaps.BandSplice

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type}

/-- A normal cut with a certified gap budget gives a genuine planar
truncation with the original nest and twice that budget as linear depth.
The certificate describes exactly the graph inside the cut, including
the undrawn core. -/
theorem bounded_nested_truncation_of_normal_disc
    {S U : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (h₀D : P.Δ₀ ⊆ D) (hDΔ : D ⊆ P.Δ)
    (hnormal : ∀ e ∈ E(N.G), (graphDrawingEdgeSet P.Γ e ∩ frontier D).Nonempty →
      graphDrawingEdgeSet P.Γ e ⊆ frontier D)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd D} (hφ : IsClockwiseDiscHomeo D φ)
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D})
    (hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd D) φ)
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest P C)
    (hCD : ∀ j, graphDrawingSubgraphU P.Γ (C j) ⊆ D)
    {H : Graph V E} (hH : H ≤ S.G)
    (hV : V(H) = V(U.G) ∪ {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ D})
    (hE : E(H) = E(U.G) ∪ {e ∈ E(N.G) | graphDrawingEdgeSet P.Γ e ⊆ D})
    {n d : ℕ} {t : Fin (n + 1) → V} (ht : Function.Injective t) (hrange : range t = Ω.bar)
    (hclock : Ω.IsClockwiseSeq (List.ofFn t)) (a : BoundaryArcs V n)
    (hcover : a.CoversEdges H) (hroot : ∀ i, i ∈ a.slots (t i))
    (hgap : ∀ i, (a.traversers V(H) i).ncard ≤ d) :
    ∃ W O, IsPlanarTruncation S W O ∧ IsNestedSociety W s ∧
      W.G = H ∧ W.Ω = Ω ∧ W.HasLinearDecompositionOfDepthLE (2 * d) := by
  obtain ⟨W, O, hWO, ho, hWV, hWE, hn⟩ :=
    nested_truncation_of_ordered_normal_disc hcomp P hinner hD h₀D hDΔ hnormal hφ hΩ hag hC hCD
  have he := (Compatible.of_le_le hWO.1 hH).ext (hWV.trans hV.symm) (hWE.trans hE.symm)
  refine ⟨W, O, hWO, hn, he, ho, ?_⟩
  rw [two_mul]
  exact linear_depth_of_arc_gaps ht (ho ▸ hrange) (ho ▸ hclock) a.first a.last hroot
    (he ▸ hcover) (fun i => he ▸ hgap i.castSucc) (he ▸ hgap (Fin.last n))

end Paper2.ExtKNTW18Leaps
