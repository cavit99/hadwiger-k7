module

public import Paper2.ExtKNTW18Leaps.NormalDisc
import GraphMinor.Surface.DiscUnion
import GraphMinor.GM09.Lawns

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {G : Graph V E}

private theorem edge_on_complementary_bank (Γ : GraphDrawing G EuclideanPlane)
    {D L : Set EuclideanPlane} (hD : IsClosedDisc D) {x y : EuclideanPlane}
    (hL : IsLineWithEnds L x y) (hxy : x ≠ y) (hLD : L ⊆ frontier D)
    {e : E} (he : e ∈ E(G)) (hvertices : {x, y} ⊆ Γ.drawing.V)
    (hE : graphDrawingEdgeSet Γ e ⊆ frontier D)
    (hout : (graphDrawingEdgeSet Γ e \ L).Nonempty) :
    graphDrawingEdgeSet Γ e ⊆ frontier D \ L := by
  have hfr := frontier_eq_discBd_plane hD
  have hord : IsOArc (frontier D) := hfr.symm ▸ hD.isOArc_discBd
  obtain ⟨T, hT, hLT, hD'⟩ := exists_complement_line hord hL hxy hLD
  have hoff {z : EuclideanPlane} (hz : z ∈ graphDrawingEdgeSet Γ e) : z ∉ L ∩ T :=
    fun h => edgeSet_disjoint_V Γ he hz (hvertices (hLT ▸ h))
  have hsub : graphDrawingEdgeSet Γ e ⊆ T := by
    by_contra hn
    obtain ⟨u, hu, huT⟩ := not_subset.mp hn
    obtain ⟨v, hv, hvL⟩ := hout
    have hE' : graphDrawingEdgeSet Γ e ⊆ L ∪ T := hD' ▸ hE
    have hconn := (graphDrawingEdgeSet_mem Γ he).2.2.1.isConnected.isPreconnected
    obtain ⟨w, hw, hwLT⟩ := (isPreconnected_closed_iff.mp hconn) L T
      hL.isCompact.isClosed hT.isCompact.isClosed hE'
      ⟨u, hu, (hE' hu).resolve_right huT⟩ ⟨v, hv, (hE' hv).resolve_left hvL⟩
    exact hoff hw hwLT
  exact fun z hz => ⟨hE hz, fun hzL => hoff hz ⟨hzL, hsub hz⟩⟩

/-- Paste an exterior band on a normal disc along an arc whose ends
are drawn vertices. The seam's interior disappears from the boundary
and the enlarged disc stays normal in the same drawing. -/
theorem union_normal_discs_along_bank (Γ : GraphDrawing G EuclideanPlane)
    {D H L : Set EuclideanPlane} (hD : IsClosedDisc D) (hH : IsClosedDisc H)
    {x y : EuclideanPlane} (hL : IsLineWithEnds L x y) (hxy : x ≠ y)
    (hmeet : D ∩ H = L) (hLD : L ⊆ frontier D) (hLH : L ⊆ frontier H)
    (hvertices : {x, y} ⊆ Γ.drawing.V)
    (hnD : ∀ e ∈ E(G), (graphDrawingEdgeSet Γ e ∩ frontier D).Nonempty →
      graphDrawingEdgeSet Γ e ⊆ frontier D)
    (hnH : ∀ e ∈ E(G), (graphDrawingEdgeSet Γ e ∩ frontier H).Nonempty →
      graphDrawingEdgeSet Γ e ⊆ frontier H) :
    IsClosedDisc (D ∪ H) ∧
      frontier (D ∪ H) = (frontier D ∪ frontier H) \ (L \ {x, y}) ∧
      ∀ e ∈ E(G), (graphDrawingEdgeSet Γ e ∩ frontier (D ∪ H)).Nonempty →
        graphDrawingEdgeSet Γ e ⊆ frontier (D ∪ H) := by
  have hfd := frontier_eq_discBd_plane hD
  have hfh := frontier_eq_discBd_plane hH
  obtain ⟨hu, hbd⟩ := disc_union D H L x y hD hH hL hmeet (hfd ▸ hLD) (hfh ▸ hLH)
  have hfront : frontier (D ∪ H) = (frontier D ∪ frontier H) \ (L \ {x, y}) := by
    rw [frontier_eq_discBd_plane hu, hfd, hfh]
    exact hbd
  refine ⟨hu, hfront, ?_⟩
  rintro e he ⟨z, hze, hz⟩
  rw [hfront] at hz ⊢
  have hzL : z ∉ L := fun hzL => hz.2 ⟨hzL, fun hh => edgeSet_disjoint_V Γ he hze (hvertices hh)⟩
  rcases hz.1 with hzD | hzH
  · have hE := hnD e he ⟨z, hze, hzD⟩
    exact (edge_on_complementary_bank Γ hD hL hxy hLD he hvertices hE ⟨z, hze, hzL⟩).trans
      (sdiff_subset_sdiff subset_union_left sdiff_subset)
  · have hE := hnH e he ⟨z, hze, hzH⟩
    exact (edge_on_complementary_bank Γ hH hL hxy hLH he hvertices hE ⟨z, hze, hzL⟩).trans
      (sdiff_subset_sdiff subset_union_right sdiff_subset)

end Paper2.ExtKNTW18Leaps
