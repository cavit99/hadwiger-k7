module

public import Paper2.HighTangle.ReceiverGenuineBand
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section10c
import GraphMinor.GM09.Section10f
import GraphMinor.GM09.Section11b
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type}

/-- A piece contained in the desired closed side belongs to that side
provided that the shared trace has been assigned there. -/
private theorem retain_in_closed_side {L X Y K R : Graph V E} (Γ : GraphDrawing L EuclideanPlane)
    (left : X ≤ L) (shore : K ≤ X) (sub : R ≤ L)
    (coverV : X.vertexSet ∪ Y.vertexSet = L.vertexSet)
    (coverE : X.edgeSet ∪ Y.edgeSet = L.edgeSet)
    {A B : Set EuclideanPlane} (rA : graphDrawingSubgraphU Γ R ⊆ A)
    (yB : graphDrawingSubgraphU Γ Y ⊆ B) (meet : A ∩ B ⊆ graphDrawingSubgraphU Γ K) :
    R ≤ X := by
  refine (Compatible.of_le_le sub left).le_iff.mpr ⟨?_, ?_⟩
  · intro v hv
    rcases (coverV.symm ▸ sub.vertexSet_mono hv : v ∈ X.vertexSet ∪ Y.vertexSet) with hx | hy
    · exact hx
    by_contra hx
    have vk : v ∈ K.vertexSet :=
      mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU Γ (shore.trans left)
        (sub.vertexSet_mono hv) (fun _ h => meet
          ⟨rA (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv h),
            yB (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hy h)⟩)
    exact hx (shore.vertexSet_mono vk)
  · intro e he
    rcases (coverE.symm ▸ sub.edgeSet_mono he : e ∈ X.edgeSet ∪ Y.edgeSet) with hx | hy
    · exact hx
    by_contra hx
    have hk : e ∉ K.edgeSet := fun hk => hx (shore.edgeSet_mono hk)
    obtain ⟨z, hz⟩ := graphDrawingEdgeSet_nonempty Γ (sub.edgeSet_mono he)
    exact disjoint_left.1 (disjoint_graphDrawingEdgeSet_subgraphU Γ (shore.trans left)
      (sub.edgeSet_mono he) hk) hz (meet
        ⟨rA (graphDrawingEdgeSet_subset_subgraphU_of_mem Γ he hz),
          yB (graphDrawingEdgeSet_subset_subgraphU_of_mem Γ hy hz)⟩)

/-- Cut the same labelled drawing along two nested rims. The band keeps
both rims and every labelled subgraph whose trace is in the closed band. -/
theorem receiver_split_at_two_plane_rings {L K J : Graph V E} (Γ : GraphDrawing L EuclideanPlane)
    (kL : K ≤ L) (jL : J ≤ L) {A B : Set EuclideanPlane}
    (aDisc : IsClosedDisc A) (bDisc : IsClosedDisc B) (nest : B ⊆ interior A)
    (rimA : frontier A = graphDrawingSubgraphU Γ K)
    (rimB : frontier B = graphDrawingSubgraphU Γ J) :
    ∃ (O C I : Graph V E), ∃ (_cL : C ≤ L),
      O ≤ L ∧ I ≤ L ∧ O.vertexSet ∪ C.vertexSet ∪ I.vertexSet = L.vertexSet ∧
      O.edgeSet ∪ C.edgeSet ∪ I.edgeSet = L.edgeSet ∧
      Disjoint O.vertexSet I.vertexSet ∧ O.vertexSet ∩ C.vertexSet = K.vertexSet ∧
      I.vertexSet ∩ C.vertexSet = J.vertexSet ∧ K ≤ C ∧ J ≤ C ∧
      graphDrawingSubgraphU Γ O ⊆ (interior A)ᶜ ∧
      graphDrawingSubgraphU Γ C ⊆ A \ interior B ∧
      graphDrawingSubgraphU Γ I ⊆ B ∧
      ∀ R ≤ L, graphDrawingSubgraphU Γ R ⊆ A \ interior B → R ≤ C := by
  have frontierA : A \ interior A = graphDrawingSubgraphU Γ K := by
    rw [← rimA, frontier, aDisc.isCompact.isClosed.closure_eq]
  have frontierB : B \ interior B = graphDrawingSubgraphU Γ J := by
    rw [← rimB, frontier, bDisc.isCompact.isClosed.closure_eq]
  have bdA : subBd A = graphDrawingSubgraphU Γ K := by
    rw [subBd_eq_discBd_plane aDisc, ← frontier_eq_discBd_plane aDisc, rimA]
  obtain ⟨X, O, outer, hXO, kX, _, _, xA, oOut⟩ :=
    GM09.exists_separation_of_disc Γ isClosed_univ (subset_univ _) kL aDisc (subset_univ _) bdA
  have jX : J ≤ X := by
    apply retain_in_closed_side Γ outer.1 kX jL outer.2.2.1 outer.2.2.2.1
      (A := interior A) (B := (interior A)ᶜ)
    · rw [← frontierB]
      exact sdiff_subset.trans nest
    · exact fun _ hx => (oOut hx).2
    · exact fun _ hx => (hx.2 hx.1).elim
  obtain ⟨ΓX, ux, _, _, _, _, _, traces⟩ := GM09.GraphDrawing.ofSubgraph Γ outer.1
  have bdB : subBd B = graphDrawingSubgraphU ΓX J := by
    rw [subBd_eq_discBd_plane bDisc, ← frontier_eq_discBd_plane bDisc, rimB, traces J jX]
  obtain ⟨I, M, inner, hIM, jI, _, _, iB, mBand⟩ :=
    GM09.exists_separation_of_disc ΓX aDisc.isCompact.isClosed (ux.symm ▸ xA) jX bDisc
      (nest.trans interior_subset) bdB
  let C := subgraphUnion X M J
  have cX : C ≤ X := subgraphUnion_le inner.2.1 jX
  have cL := cX.trans outer.1
  have jC : J ≤ C := le_subgraphUnion_right inner.2.1 jX
  have oL := outer.2.1
  have iL := inner.1.trans outer.1
  have iB' : graphDrawingSubgraphU Γ I ⊆ B := traces I inner.1 ▸ iB
  have mBand' : graphDrawingSubgraphU Γ M ⊆ A \ interior B := traces M inner.2.1 ▸ mBand
  have cBand : graphDrawingSubgraphU Γ C ⊆ A \ interior B := by
    have eq : graphDrawingSubgraphU Γ C =
        graphDrawingSubgraphU Γ M ∪ graphDrawingSubgraphU Γ J := by
      rw [← traces C cX, graphDrawingSubgraphU_subgraphUnion ΓX inner.2.1 jX,
        traces M inner.2.1, traces J jX]
    rw [eq, ← frontierB]
    exact union_subset mBand' (sdiff_subset_sdiff_left (nest.trans interior_subset))
  have cV : C.vertexSet = M.vertexSet := by
    rw [vertexSet_subgraphUnion, union_eq_left]
    exact hIM.symm ▸ inter_subset_right
  have xv : C.vertexSet ∪ I.vertexSet = X.vertexSet := by
    rw [cV, union_comm, inner.2.2.1]
  have xe : C.edgeSet ∪ I.edgeSet = X.edgeSet := by
    rw [edgeSet_subgraphUnion inner.2.1 jX, union_assoc, union_eq_right.mpr jI.edgeSet_mono,
      union_comm, inner.2.2.2.1]
  have retain (R : Graph V E) (rL : R ≤ L)
      (hr : graphDrawingSubgraphU Γ R ⊆ A \ interior B) : R ≤ C := by
    have rX := retain_in_closed_side Γ outer.1 kX rL outer.2.2.1 outer.2.2.2.1
      (hr.trans sdiff_subset) (fun _ hx => (oOut hx).2)
      (show A ∩ (interior A)ᶜ ⊆ graphDrawingSubgraphU Γ K from frontierA ▸ Subset.rfl)
    apply retain_in_closed_side ΓX cX jC rX xv xe
      (show graphDrawingSubgraphU ΓX R ⊆ A \ interior B from (traces R rX).symm ▸ hr) iB
    rw [traces J jX, ← frontierB]
    exact fun _ hx => ⟨hx.2, hx.1.2⟩
  have kBand : graphDrawingSubgraphU Γ K ⊆ A \ interior B := by
    rw [← frontierA]
    exact fun _ hz => ⟨hz.1, fun h => hz.2 (nest (interior_subset h))⟩
  have kC := retain K kL kBand
  refine ⟨O, C, I, cL, oL, iL, ?_, ?_, ?_, ?_, ?_, kC, jC,
    (fun _ hx => (oOut hx).2), cBand, iB', retain⟩
  · rw [union_assoc, xv, union_comm, outer.2.2.1]
  · rw [union_assoc, xe, union_comm, outer.2.2.2.1]
  · refine disjoint_left.2 fun v ho hi => ?_
    let x := (Γ.iso.vertexEquiv ⟨v, oL.vertexSet_mono ho⟩).val
    have hx : x ∈ graphDrawingVertexSet Γ v := ⟨oL.vertexSet_mono ho, rfl⟩
    exact (oOut (graphDrawingVertexSet_subset_subgraphU_of_mem Γ ho hx)).2
      (nest (iB' (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hi hx)))
  · refine subset_antisymm (fun _ hx => hXO ▸ ⟨cX.vertexSet_mono hx.2, hx.1⟩) ?_
    intro v hv
    exact ⟨(hXO.symm ▸ hv : v ∈ X.vertexSet ∩ O.vertexSet).2, kC.vertexSet_mono hv⟩
  · rwa [cV]

/-- The same annular decomposition expressed in the complex coordinates
used by the plane embedding of the compass. -/
theorem receiver_split_at_two_complex_rings {L K J : Graph V E} (Γ : GraphDrawing L ℂ)
    (kL : K ≤ L) (jL : J ≤ L) {A B : Set ℂ}
    (aDisc : IsClosedDisc A) (bDisc : IsClosedDisc B) (nest : B ⊆ interior A)
    (rimA : frontier A = graphDrawingSubgraphU Γ K)
    (rimB : frontier B = graphDrawingSubgraphU Γ J) :
    ∃ (O C I : Graph V E), ∃ (_cL : C ≤ L),
      O ≤ L ∧ I ≤ L ∧ O.vertexSet ∪ C.vertexSet ∪ I.vertexSet = L.vertexSet ∧
      O.edgeSet ∪ C.edgeSet ∪ I.edgeSet = L.edgeSet ∧
      Disjoint O.vertexSet I.vertexSet ∧ O.vertexSet ∩ C.vertexSet = K.vertexSet ∧
      I.vertexSet ∩ C.vertexSet = J.vertexSet ∧ K ≤ C ∧ J ≤ C ∧
      graphDrawingSubgraphU Γ O ⊆ (interior A)ᶜ ∧
      graphDrawingSubgraphU Γ C ⊆ A \ interior B ∧
      graphDrawingSubgraphU Γ I ⊆ B ∧
      ∀ R ≤ L, graphDrawingSubgraphU Γ R ⊆ A \ interior B → R ≤ C := by
  let e := complexPlane.toHomeomorph
  have compact : IsCompact Γ.drawing.U := by
    rw [Drawing.U_eq]
    exact Γ.drawing.finite_V.isCompact.union
      (Γ.drawing.finite_edges.isCompact_biUnion fun _ he => isCompact_closure_edge Γ.drawing he)
  obtain ⟨Δ, _, _, _, _, _, trace⟩ := GM09.GraphDrawing.transportOn Γ
    compact e.continuous.continuousOn e.injective.injOn
  have aDisc' := (aDisc.image_injOn e.continuous.continuousOn e.injective.injOn).1
  have bDisc' := (bDisc.image_injOn e.continuous.continuousOn e.injective.injOn).1
  have nest' : e '' B ⊆ interior (e '' A) := e.image_interior A ▸ image_mono nest
  have rimA' : frontier (e '' A) = graphDrawingSubgraphU Δ K := by
    rw [← e.image_frontier, rimA, trace]
  have rimB' : frontier (e '' B) = graphDrawingSubgraphU Δ J := by
    rw [← e.image_frontier, rimB, trace]
  obtain ⟨O, C, I, cL, oL, iL, v, edges, apart, meetO, meetI, oc, ic, hO, hC, hI, retain⟩ :=
    receiver_split_at_two_plane_rings Δ kL jL aDisc' bDisc' nest' rimA' rimB'
  have band : e '' (A \ interior B) = e '' A \ interior (e '' B) := by
    rw [image_sdiff e.injective, e.image_interior]
  refine ⟨O, C, I, cL, oL, iL, v, edges, apart, meetO, meetI, oc, ic, ?_, ?_, ?_, ?_⟩
  · intro z hz hzA
    apply hO ((trace O).symm ▸ mem_image_of_mem e hz)
    rw [← e.image_interior]
    exact mem_image_of_mem e hzA
  · exact (image_subset_image_iff e.injective).1 (band.symm ▸ trace C ▸ hC)
  · exact (image_subset_image_iff e.injective).1 (trace I ▸ hI)
  · intro R hR sub
    apply retain R hR
    rw [trace R, ← band]
    exact image_mono sub

end Paper2.HighTangle
