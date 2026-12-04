module

public import Paper2.Integration.LinkedCappedDrawing
public import Paper2.Surfaces.ArrangementDiscs
import Paper2.ExtDT2014.CappedCellularity
import GraphMinor.GM11.RadialBasics
import GraphMinor.GM11.OArcCircuit
import GraphMinor.GM16.EmptyDiscRegion
import GraphMinor.GM17.FreeLift

@[expose] public section

namespace Paper2.Integration.CappedArrangement

open GraphMinor GM07 GM11 GM16 GM17 Surface Set SimpleGraph Surfaces ExtDT2014 Topology

variable {V : Type} [Finite V] {G : SimpleGraph V} {η T} (A : CappedArrangement G η T)

attribute [local instance] CappedArrangement.topology

theorem ordinaryDisc (c : InternalPortrayalCell A.portrayal) :
    A.segregation.disc (some (.inl c)) = A.cap.emb '' closure c.val := by
  rw [A.segregation.disc_eq]
  simp [portrayalPartDisc, portrayalPartCap, portrayalPartCells]

theorem ordinaryBoundary_card (c : InternalPortrayalCell A.portrayal) :
    (portrayalPartBoundary A.portrayal (.inl c)).ncard = (tilde c.val).ncard := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  have hsub := A.portrayal.Γ.tilde_subset_N c.2.1
  change (A.portrayal.nodeVertex '' (tilde c.val ∩ A.portrayal.domγ)).ncard = _
  rw [A.domGamma_eq_nodes, inter_eq_left.mpr hsub]
  exact InjOn.ncard_image (fun _ hu _ hv he =>
    A.portrayal.nodeVertex_injOn (A.domGamma_eq_nodes.symm ▸ hsub hu)
      (A.domGamma_eq_nodes.symm ▸ hsub hv) he)

private theorem gap_eq_of_three {S : Type} [TopologicalSpace S] [T2Space S]
    {Γ : GM17.Painting S} {c L M : Set S} {u v : S}
    (hL : Γ.IsGap c L u v) (hM : Γ.IsGap c M u v) (hc : 3 ≤ (tilde c).ncard) : L = M := by
  by_contra hne
  have hcap : L ∩ M ⊆ {u, v} := by
    intro z hz
    have hN : z ∈ Γ.N := by
      by_contra h
      exact hne (hL.unique hM hz.1 hz.2 h).2
    exact hL.2.2.2 ▸ ⟨hz.1, hN⟩
  have hUnion := eq_of_oArc_subset (isOArc_union hL.2.1 hM.2.1 hcap)
    (Γ.isClosedDisc_closure_cell hL.1).isOArc_discBd
    (union_subset hL.2.2.1 hM.2.2.1)
  have hNodes : tilde c ⊆ ({u, v} : Set S) := by
    intro z hz
    have hzUnion := hUnion.symm ▸ Γ.tilde_subset_discBd hL.1 hz
    have hzN := Γ.tilde_subset_N hL.1 hz
    exact hzUnion.elim (fun h => hL.2.2.2 ▸ ⟨h, hzN⟩)
      (fun h => hM.2.2.2 ▸ ⟨h, hzN⟩)
  have hle := Set.ncard_le_ncard hNodes ((finite_singleton _).insert _)
  rw [ncard_pair hL.2.1.ne'] at hle
  omega

theorem closure_ordinaryGap {c : InternalPortrayalCell A.portrayal}
    {L : Set A.portrayal.S} {u v : A.portrayal.S} (hL : A.portrayal.Γ.IsGap c.val L u v) :
    closure (A.cap.emb '' (L \ A.portrayal.Γ.N)) = A.cap.emb '' L := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  let : T2Space A.Space := A.hausdorff
  rw [(A.cap.isClosedEmbedding A.portrayal.isSurface).closure_image_eq]
  apply congrArg (Set.image A.cap.emb)
  exact (closure_minimal sdiff_subset hL.2.1.isCompact.isClosed).antisymm
    (fun z hz => mem_closure_line_diff hL.2.1 hz A.portrayal.Γ.finite_N)

private theorem cell_boundary_edges (c : InternalPortrayalCell A.portrayal)
    (hc : 3 ≤ (tilde c.val).ncard) :
    discBd (A.segregation.disc (some (.inl c))) =
      ⋃ e : A.drawing.E, ⋃ (_ : (A.ordinaryEdge e).cell = c), closure e.val := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  rw [A.ordinaryDisc, discBd_image A.cap.isEmbedding]
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_ncard (A.portrayal.Γ.finite_tilde_cell c.2.1)).mp
      (show 1 < (tilde c.val).ncard by omega)
    obtain ⟨F, _, hF, hUnion⟩ := A.portrayal.Γ.exists_gaps c.2.1 hx hy hxy
    obtain ⟨L, hLF, hzL⟩ := mem_sUnion.mp (hUnion.symm ▸ hz)
    obtain ⟨u, v, hL⟩ := hF L hLF
    obtain ⟨M, ⟨hM, hEM⟩, _⟩ :=
      A.ordinaryGaps c u hL.left_mem_tilde v hL.right_mem_tilde hL.2.1.ne'
    have hEq := gap_eq_of_three hL hM hc
    let e : A.drawing.E := ⟨A.cap.emb '' (L \ A.portrayal.Γ.N), hEq.symm ▸ hEM⟩
    have he := ((A.ordinaryEdge e).nodes L c u v hL rfl).1
    exact mem_iUnion₂.mpr ⟨e, he, A.closure_ordinaryGap hL ▸ mem_image_of_mem _ hzL⟩
  · intro z hz
    obtain ⟨e, he, hz⟩ := mem_iUnion₂.mp hz
    let E := A.ordinaryEdge e
    change E.cell = c at he
    rw [E.edge_eq, A.closure_ordinaryGap E.gap] at hz
    exact image_mono (he ▸ E.gap.2.2.1) hz

private theorem cell_interior_disjoint_drawing (c : InternalPortrayalCell A.portrayal) :
    Disjoint (discInt (A.segregation.disc (some (.inl c)))) A.drawing.U := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  have hi : discInt (A.segregation.disc (some (.inl c))) =
      A.cap.emb '' discInt (closure c.val) := by
    rw [A.ordinaryDisc, discInt, discBd_image A.cap.isEmbedding,
      ← image_sdiff A.cap.isEmbedding.injective]
    rfl
  rw [hi]
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ hU
  rw [A.drawing.U_eq] at hU
  have ho : z ∉ A.portrayal.Γ.N := fun hN =>
    hz.2 (A.portrayal.Γ.tilde_subset_discBd c.2.1
      (A.portrayal.Γ.closure_cell_inter_N c.2.1 ▸ ⟨hz.1, hN⟩))
  rcases hU with hV | hEdge
  · exact ho (A.cap.isEmbedding.injective.mem_set_image.mp (A.vertices ▸ hV))
  · obtain ⟨e, he, h⟩ := mem_iUnion₂.mp hEdge
    let E := A.ordinaryEdge ⟨e, he⟩
    have h' : A.cap.emb z ∈ closure (⟨e, he⟩ : A.drawing.E).val := h
    rw [E.edge_eq, A.closure_ordinaryGap E.gap] at h'
    have hzE := A.cap.isEmbedding.injective.mem_set_image.mp h'
    have hCell : E.cell.val = c.val := by
      by_contra hne
      exact ho (GM17.closure_inter_closure E.gap.1 c.2.1 hne
        ⟨E.gap.subset_closure hzE, hz.1⟩)
    exact hz.2 (hCell ▸ E.gap.2.2.1 hzE)

/-- A three-node ordinary cell has the face inside its three retained
gap arcs as its representing atom. -/
theorem ordinaryCellRegion (c : InternalPortrayalCell A.portrayal)
    (hc : 3 ≤ (portrayalPartBoundary A.portrayal (.inl c)).ncard) :
    let B := A.segregation.disc (some (.inl c))
    discInt B ∈ A.drawing.R ∧
      frontier (discInt B) =
        ⋃ e : A.drawing.E, ⋃ (_ : (A.ordinaryEdge e).cell = c), closure e.val := by
  let : T2Space A.Space := A.hausdorff
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  have hc' := A.ordinaryBoundary_card c ▸ hc
  let B := A.segregation.disc (some (.inl c))
  have hB := A.segregation.disc_closed (some (.inl c)) (Or.inl ⟨_, rfl⟩)
  have hEdges := cell_boundary_edges A c hc'
  have hBd : discBd B ⊆ A.drawing.U := by
    rw [hEdges]
    exact iUnion₂_subset fun e _ => A.drawing.closure_subset_U e.property
  refine ⟨discInterior_mem_regions A.cap.isClosedSurface hB hBd
    (cell_interior_disjoint_drawing A c), ?_⟩
  have hInt := discInt_eq_interior_of_closedSurface A.cap.isClosedSurface hB
  have hCl : closure (discInt B) = B :=
    (closure_minimal (discInt_subset _) hB.isClosed).antisymm hB.subset_closure_discInt
  have hFront : frontier (discInt B) = discBd B := by
    calc
      frontier (discInt B) = frontier B := by
        rw [frontier, frontier, hCl, hInt, interior_interior, hB.isClosed.closure_eq]
      _ = discBd B := IsClosedDisc.frontier_eq_discBd A.cap.isClosedSurface hB
  exact hFront.trans hEdges

end Paper2.Integration.CappedArrangement
