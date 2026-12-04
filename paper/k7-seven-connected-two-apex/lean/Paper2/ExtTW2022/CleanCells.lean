module

public import Paper2.Surfaces.TWCrop
import GraphMinor.GM07.MatchDiscs

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Surface Set SimpleGraph

/-- Distinct edge arcs in the cell meet only at drawn vertices. -/
@[expose] def IsCleanCell {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    (D : TWDecomposition S G) (C : Set S) : Prop :=
  ∀ ⦃e f⦄, e ∈ D.cellEdges C → f ∈ D.cellEdges C → e ≠ f →
    D.drawing.line e ∩ D.drawing.line f ⊆ range D.drawing.point

/-- A cylindrical rendition is clean outside its distinguished vortex. -/
@[expose] def HasCleanCells {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    {Ω : CyclicPerm V} (R : TWCylindricalRendition (S := S) G Ω) : Prop :=
  ∀ C ∈ R.rendition.dec.cells, C ≠ R.vortex → IsCleanCell R.rendition.dec C

theorem isCleanCell_of_subsingleton_edges {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    {D : TWDecomposition S G} {C : Set S} (h : (D.cellEdges C).Subsingleton) : IsCleanCell D C := by
  intro e f he hf hn _ _
  exact (hn (h he hf)).elim

/-- Cropping a clean cell preserves its original edge intersections. -/
theorem isCleanCell_crop {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}
    {D : TWDecomposition S G} (hS : IsClosedSurface S) {Γ C : Set S} (hΓ : IsClosedDisc Γ)
    (hNoose : ∀ C ∈ D.cells, Disjoint (discInt C) (discBd Γ))
    (hClean : IsCleanCell D C) : IsCleanCell (D.crop hS hΓ hNoose) C := by
  intro e f he hf hn p hp
  have hpΓ := D.cropEdge_line_subset Γ e hp.1
  obtain ⟨x, rfl⟩ := hClean (e := D.cropEdge Γ e) (f := D.cropEdge Γ f) he hf
    ((D.cropEdge_injective Γ).ne hn) hp
  exact ⟨⟨x, hpΓ⟩, rfl⟩

private theorem line_subset_cell_of_open_subset {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} (D : TWDecomposition S G) {C : Set S} (hC : C ∈ D.cells)
    (e : G.edgeSet) (h : D.drawing.line e \ range D.drawing.point ⊆ discInt C) :
    e ∈ D.cellEdges C := by
  obtain ⟨⟨x,y⟩,hxy⟩ := e
  let e : G.edgeSet := ⟨s(x,y),hxy⟩
  apply GM07.line_subset_of_inner (D.drawing.ends e rfl) (D.closedDisc C hC).isClosed
  rintro p ⟨hp,hn⟩
  refine discInt_subset C (h ⟨hp, ?_⟩)
  rintro ⟨v,rfl⟩
  exact hn ((Sym2.mem_iff.mp ((D.drawing.line_vertices e v).mp hp)).imp
    (congrArg D.drawing.point) (congrArg D.drawing.point))

/-- An intersection away from drawing vertices between two distinct
edge arcs must occur in the distinguished vortex. -/
theorem crossing_edges_mem_vortex {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (hClean : HasCleanCells R) {e f : G.edgeSet} (hne : e ≠ f) {p : S}
    (he : p ∈ R.rendition.dec.drawing.line e) (hf : p ∈ R.rendition.dec.drawing.line f)
    (hp : p ∉ range R.point) :
    e ∈ R.rendition.dec.cellEdges R.vortex ∧ f ∈ R.rendition.dec.cellEdges R.vortex := by
  let D := R.rendition.dec
  obtain ⟨C,hC,hCE⟩ := D.edges_in_cells e
  obtain ⟨B,hB,hBF⟩ := D.edges_in_cells f
  have hCB : C = B := by
    by_contra hn
    exact Set.disjoint_left.mp (D.disjoint_interiors hC hB hn) (hCE ⟨he,hp⟩) (hBF ⟨hf,hp⟩)
  subst B
  have heC := line_subset_cell_of_open_subset D hC e hCE
  have hfC := line_subset_cell_of_open_subset D hC f hBF
  have hCV : C = R.vortex := by
    by_contra hn
    exact hp (hClean C hC hn heC hfC hne ⟨he,hf⟩)
  exact hCV ▸ ⟨heC,hfC⟩

/-- An edge outside the vortex cell avoids its open disc, including at
the edge endpoints. Shared cell contacts are nodes. -/
theorem edge_avoids_vortex_interior {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) {e : G.edgeSet}
    (he : e ∉ R.rendition.dec.cellEdges R.vortex) :
    Disjoint (R.rendition.dec.drawing.line e) (discInt R.vortex) := by
  let D := R.rendition.dec
  obtain ⟨B, hB, hOpen⟩ := D.edges_in_cells e
  have hLine := line_subset_cell_of_open_subset D hB e hOpen
  have hNe : R.vortex ≠ B := fun h => he (h.symm ▸ hLine)
  refine Set.disjoint_left.mpr fun p hp hInt => ?_
  obtain ⟨v, rfl⟩ := D.meet_vertices R.vortex_mem hB hNe ⟨hInt.1, hLine hp⟩
  have hv := D.shared_cell_vertices hS R.vortex_mem hB hNe ⟨hInt.1, hLine hp⟩
  exact hv _ R.vortex_mem hInt

/-- The clean finite-cell version of Thilikos–Wiederrecht Lemma 28. -/
@[expose] def TWLemma28_cleanFiniteCells : Prop :=
  ∀ {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V}
    {Ω : CyclicPerm V} {θ n : ℕ} (_hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (C : R.Nest n),
    R.rendition.dec.cells.Finite → HasCleanCells R → 2 ≤ θ → 0 < n →
    n ≤ θ / 2 → C.IsRendition → R.rendition.dec.VortexDepthAtMost R.vortex θ →
    R.IsTight θ ∨ ∃ D : R.Nest n, D.Smaller C

end Paper2.ExtTW2022
