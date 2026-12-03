module

public import Paper2.Surfaces.TWRendition
import GraphMinor.Surface.DiscMerge
import GraphMinor.Surface.SurfaceGraph

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set Surface

/-- The side of a grounded block must avoid the interior of the closure
of the union of all cells. Accumulation of other cells on an otherwise
available side can prevent the shift. -/
theorem grounded_side_disjoint_interior_closure_cells {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) (i : Fin C.blocks) :
    Disjoint (closure (C.side i)) (interior (closure (⋃ Δ ∈ R.rendition.dec.cells, Δ))) := by
  obtain ⟨strip, hstrip, _, hbd, hmeet, _⟩ := C.shift i
  have hdisj : Disjoint (discInt strip) (⋃ Δ ∈ R.rendition.dec.cells, Δ) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hall
    obtain ⟨Δ, hΔ⟩ := mem_iUnion.mp hall
    obtain ⟨hΔcell, hpΔ⟩ := mem_iUnion.mp hΔ
    exact hp.2 (hbd.symm ▸ Or.inl (hmeet Δ hΔcell ⟨hp.1, hpΔ⟩))
  have hopen := hstrip.isOpen_discInt (fun x => (hS.2.2 x).isManifoldPoint)
  have hout : Disjoint (discInt strip) (closure (⋃ Δ ∈ R.rendition.dec.cells, Δ)) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hcl
    obtain ⟨q, hq, hqc⟩ := mem_closure_iff.mp hcl _ hopen hp
    exact Set.disjoint_left.mp hdisj hq hqc
  refine Set.disjoint_left.mpr ?_
  intro p hp hpInt
  have hpStrip : p ∈ strip := discBd_subset strip (hbd.symm ▸ Or.inl hp)
  obtain ⟨q, hq, hqStrip⟩ := mem_closure_iff.mp (hstrip.subset_closure_discInt hpStrip)
    _ isOpen_interior hpInt
  exact Set.disjoint_left.mp hout hqStrip (interior_subset hq)

/-- A two-contact cell cannot be used by a grounded cycle if its
tie-breaker contains a point surrounded by the closure of the cells. -/
theorem grounded_block_ne_of_accumulation {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) (i : Fin C.blocks)
    {Δ : Set S} (hTwo : (R.rendition.dec.boundary Δ).ncard = 2)
    (hBlocked : (R.tieBreaker Δ ∩ interior (closure (⋃ Γ ∈ R.rendition.dec.cells, Γ))).Nonempty) :
    C.cell i ≠ Δ := by
  intro hEq
  have hSide : C.side i = R.tieBreaker Δ := by
    rw [C.side_two i (hEq.symm ▸ hTwo), hEq]
  obtain ⟨p, hp, hpInterior⟩ := hBlocked
  exact Set.disjoint_left.mp (grounded_side_disjoint_interior_closure_cells hS C i)
    (subset_closure (hSide.symm ▸ hp)) hpInterior

/-- The strip for each block excludes all drawn vertices other than its
endpoints. In particular a grounded trace has no extra vertex contacts. -/
theorem grounded_trace_vertex_mem_iff {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) (v : V) :
    R.point v ∈ C.trace ↔ v ∈ range C.junction := by
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    obtain ⟨strip, _, _, hbd, _, hpt⟩ := C.shift i
    have hmem : R.point v ∈ strip :=
      discBd_subset strip (hbd.symm ▸ Or.inr hi)
    rcases hpt ⟨hmem, mem_range_self _⟩ with he | he
    · exact ⟨i, R.point.injective he.symm⟩
    · exact ⟨C.next i, R.point.injective he.symm⟩
  · rintro ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨i, (C.arc_ends i).left_mem⟩

/-- With finitely many cells a boundary point off the drawing vertices
cannot be blocked by accumulation of cells. -/
theorem not_mem_interior_closure_cells_of_finite {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (hS : IsClosedSurface S) (D : TWDecomposition S G)
    (hFinite : D.cells.Finite) {Δ : Set S} (hΔ : Δ ∈ D.cells)
    {p : S} (hp : p ∈ discBd Δ) (hVertex : p ∉ range D.drawing.point) :
    p ∉ interior (closure (⋃ Γ ∈ D.cells, Γ)) := by
  let : T2Space S := hS.2.1
  let others := ⋃ Γ ∈ D.cells \ ({Δ} : Set (Set S)), Γ
  let all := ⋃ Γ ∈ D.cells, Γ
  have hClosed : IsClosed others := (hFinite.subset sdiff_subset).isClosed_biUnion
    (fun Γ hΓ => (D.closedDisc Γ hΓ.1).isClosed)
  have hAllClosed : IsClosed all :=
    hFinite.isClosed_biUnion (fun Γ hΓ => (D.closedDisc Γ hΓ).isClosed)
  have hNot : p ∉ others := by
    intro h
    obtain ⟨Γ, hΓ, hpΓ⟩ := mem_iUnion₂.mp h
    have hn : Γ ≠ Δ := hΓ.2
    exact hVertex (D.meet_vertices hΔ hΓ.1 hn.symm ⟨discBd_subset Δ hp, hpΓ⟩)
  have hSub : interior all ∩ othersᶜ ⊆ Δ := by
    rintro x ⟨hx, hxOut⟩
    obtain ⟨Γ, hΓ, hxΓ⟩ := mem_iUnion₂.mp (interior_subset hx)
    by_cases he : Γ = Δ
    · exact he ▸ hxΓ
    · exact (hxOut (mem_iUnion₂.mpr ⟨Γ, ⟨hΓ, he⟩, hxΓ⟩)).elim
  have hInside := subset_discInt_of_isOpen (fun x _ => hS.2.2 x)
    (isOpen_interior.inter hClosed.isOpen_compl) hSub
  intro hpInt
  change p ∈ interior (closure all) at hpInt
  rw [hAllClosed.closure_eq] at hpInt
  exact (hInside ⟨hpInt, hNot⟩).2 hp

end Paper2.ExtTW2022
