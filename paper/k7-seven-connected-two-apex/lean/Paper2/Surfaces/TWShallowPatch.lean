module

public import Paper2.Surfaces.TWGlobalCut
import Paper2.Surfaces.VortexCellDrawing

/-! Fitting a crop with at most three boundary vertices needs no separator. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface Set Function SimpleGraph

/-- Keep the boundary vertices of a small society at their original
positions and draw its boundary edges inside the disc. The entire crop
is one cell of the cover, including its omitted interior vertices. -/
theorem TWDecomposition.exists_shallow_patch {V : Type} [Finite V]
    {s : SurfaceKind} [T2Space s.Space] {G : SimpleGraph V}
    (D : TWDecomposition s.Space G) {Γ : Set s.Space} (hΓ : IsClosedDisc Γ)
    (hSmall : (D.boundary Γ).ncard ≤ 3) {k : ℕ} :
    ∃ P : FittedVortexCrop D Γ k, P.cut.drop = ∅ := by
  let F := D.cropGraph Γ
  let B := D.boundary Γ
  have hRim : B ⊆ F.verts := fun _ h => discBd_subset Γ h
  let C : LocalVortexCut G := {
    inside := F
    rim := B
    keep := F.verts
    drop := ∅
    shores := union_empty _
    rim_keep := hRim
    separated := by
      intro _ _ _ h _
      exact h.1.elim
    nodes := B
    nodes_keep := fun _ h => ⟨hRim h,notMem_empty _⟩
    rim_nodes := sdiff_subset }
  let cover : VortexEdgePartition.SmallCellCover C := {
    Index := Unit
    cell := fun _ => F
    edges := by
      intro _ _ _ _ h
      exact ⟨(),h⟩
    shared := by
      intro _ _ h _ _
      exact (h (Subsingleton.elim _ _)).elim
    node_bound := fun _ => (ncard_le_ncard inter_subset_left).trans hSmall }
  let H := (F.induce B).coe
  let point : B ↪ s.Space := ⟨D.drawing.point ∘ Subtype.val,
    D.drawing.point.injective.comp Subtype.val_injective⟩
  have hEnds (e : H.edgeSet) : ∃ x y : B, e.val = s(x,y) ∧ x ≠ y := by
    obtain ⟨⟨x,y⟩,he⟩ := Sym2.mk_surjective e.val
    have he' : s(x,y) = e.val := he
    exact ⟨x,y,he'.symm,(H.mem_edgeSet.mp (he'.symm ▸ e.property)).ne⟩
  choose first last hLabel hNe using hEnds
  have hInc (x : B) (e : H.edgeSet) : x ∈ e.val ↔ x = first e ∨ x = last e := by
    rw [hLabel e]
    exact Sym2.mem_iff
  have hCard : Nat.card B ≤ 3 := by rwa [Nat.card_coe_set_eq]
  obtain ⟨drawing,hPoints,hEdges⟩ :=
    exists_small_vortex_cell_drawing (s := s) point hΓ (by rintro _ ⟨x,rfl⟩; exact x.property)
      hCard first last hNe hInc
  refine ⟨{
    cut := C
    inside_eq := rfl
    rim_eq := rfl
    order_bound := by simp [C]
    cells := cover
    drawing := drawing
    in_disk := ?_
    on_rim := ?_
    rim_position := fun x _ => hPoints x
    edges_inside := hEdges },rfl⟩
  · intro x
    exact discBd_subset Γ ((hPoints x).symm ▸ x.property)
  · intro x
    exact ⟨fun _ => x.property,fun _ => (hPoints x).symm ▸ x.property⟩

end Paper2.Surfaces
