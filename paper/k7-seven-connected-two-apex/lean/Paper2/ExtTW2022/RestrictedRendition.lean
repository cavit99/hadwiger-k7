module

public import Paper2.ExtTW2022.ArrangementRendition
public import Paper2.ExtTW2022.RestrictedOrder
import GraphMinor.GM12.Section4FiniteBoundaryDisc
import GraphMinor.GM14.WhitneyFaces
import GraphMinor.Surface.DiscMerge

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem exists_disc_touching_contacts {S : Type} [TopologicalSpace S] [T2Space S]
    {D N : Set S} (hD : IsClosedDisc D) (hN : N ⊆ discBd D) (hFin : N.Finite) :
    ∃ E, IsClosedDisc E ∧ E ⊆ D ∧ E ∩ discBd D = N ∧ N ⊆ discBd E := by
  rcases N.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨f, g, c⟩ := hD.exists_isChart
    let B := Metric.closedBall (0 : ℂ) (1 / 2)
    have hB : B ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball (by norm_num)
    have hDisc : IsClosedDisc B := (isClosedDisc_of_convex (convex_closedBall 0 (1 / 2))
      (by
        change (interior (Metric.closedBall (0 : ℂ) (1 / 2))).Nonempty
        rw [interior_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
        exact ⟨0, by simp⟩) Metric.isBounded_closedBall Metric.isClosed_closedBall).1
    obtain ⟨hE, _⟩ := c.disc_g (hB.trans Metric.ball_subset_closedBall) hDisc
    have hSub : g '' B ⊆ discInt D := by
      rw [c.discInt_eq]
      exact image_mono hB
    refine ⟨_, hE, hSub.trans (discInt_subset D), ?_, empty_subset _⟩
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x hx => (hSub hx.1).2 hx.2
  · exact GM12.exists_disc_touching_finite_boundary_set hD hN hFin hne

private theorem cell_of_edge_unique {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} (D : TWDecomposition S G) {Δ Γ : Set S}
    (hΔ : Δ ∈ D.cells) (hΓ : Γ ∈ D.cells) {u v : V}
    (huv : (D.cellSubgraph Δ).Adj u v) (huv' : (D.cellSubgraph Γ).Adj u v) : Δ = Γ := by
  obtain ⟨e, he, heq⟩ := huv
  obtain ⟨f, hf, hfq⟩ := huv'
  have hef : e = f := Subtype.ext (heq.trans hfq.symm)
  subst f
  by_contra hn
  obtain ⟨p, hp, hpOut⟩ := GM14.Whitney.line_interior_nonempty (D.drawing.ends e heq)
  obtain ⟨x, rfl⟩ := D.meet_vertices hΔ hΓ hn ⟨he hp, hf hp⟩
  have hx := heq ▸ (D.drawing.line_vertices e x).mp hp
  exact hpOut ((Sym2.mem_iff.mp hx).imp (congrArg D.drawing.point) (congrArg D.drawing.point))

/-- A strict shore covered by the old cells and disjoint from the
vortex admits a vortex-free rendition with its restricted order.
The old small cells are shrunk to meet their boundary just at the
surviving contacts, allowing new drawings inside those discs. -/
theorem exists_vortexFree_rendition_of_retained_vertices
    {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V}
    {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (U : Set V)
    (hAvoid : Disjoint U (R.rendition.dec.cellVertices R.vortex))
    (hCover : ∀ x ∈ U, ∃ Δ ∈ R.rendition.dec.cells, x ∈ R.rendition.dec.cellVertices Δ) :
    ∃ (Ω' : CyclicPerm V) (Ω₀ : CyclicPerm U) (D : TWDiscRendition S (G.induce U) Ω₀),
      Ω.IsRestriction U Ω' ∧ Ω₀.bar = Subtype.val ⁻¹' Ω'.bar ∧
      (∀ x ∈ Ω₀.bar, (Ω₀ x).val = Ω' x.val) ∧ D.disk = R.rendition.disk ∧
      ∀ Γ ∈ D.dec.cells, ¬ D.dec.IsVortex Γ := by
  classical
  let D := R.rendition.dec
  let F := G.induce U
  let I := D.cells \ {R.vortex}
  let p : U → S := R.point ∘ Subtype.val
  let K (i : I) : F.Subgraph :=
    { verts := Subtype.val ⁻¹' D.cellVertices i.val
      Adj := fun x y => (D.cellSubgraph i.val).Adj x.val y.val
      adj_sub := fun h => (D.cellSubgraph i.val).adj_sub h
      edge_vert := fun h => (D.cellSubgraph i.val).edge_vert h
      symm := ⟨fun _ _ h => (D.cellSubgraph i.val).symm.symm _ _ h⟩ }
  let B (i : I) : Set U := Subtype.val ⁻¹' D.boundary i.val
  have hBSub (i : I) : B i ⊆ (K i).verts := fun _ hx => discBd_subset i.val hx
  have hD (i : I) := D.closedDisc i.val i.property.1
  have hShrunk (i : I) : ∃ E, IsClosedDisc E ∧ E ⊆ i.val ∧
      E ∩ discBd i.val = p '' B i ∧ p '' B i ⊆ discBd E :=
    exists_disc_touching_contacts (hD i) (image_subset_iff.mpr fun _ hx => hx)
      ((Set.toFinite (B i)).image p)
  choose E hClosed hSub hMeet hMarks using hShrunk
  have hKCover (x : U) : ∃ i : I, x ∈ (K i).verts := by
    obtain ⟨Δ, hΔ, hx⟩ := hCover x.val x.property
    have hne : Δ ≠ R.vortex := fun he =>
      Set.disjoint_left.mp hAvoid x.property (he ▸ hx)
    exact ⟨⟨Δ, hΔ, hne⟩, hx⟩
  have hOwner (e : F.edgeSet) : ∃! i : I, e.val ∈ (K i).edgeSet := by
    obtain ⟨⟨x, y⟩, hxy⟩ := e
    have hxy' : G.Adj x.val y.val := F.mem_edgeSet.mp hxy
    obtain ⟨Δ, hΔ, hE⟩ := D.exists_cell_edge hxy'
    have hne : Δ ≠ R.vortex := fun he =>
      Set.disjoint_left.mp hAvoid x.property (he ▸ (D.cellSubgraph Δ).edge_vert hE)
    let i : I := ⟨Δ, hΔ, hne⟩
    refine ⟨i, (K i).mem_edgeSet.mpr hE, ?_⟩
    intro j hj
    exact Subtype.ext (cell_of_edge_unique D j.property.1 hΔ ((K j).mem_edgeSet.mp hj) hE)
  have hSmall (i : I) : (B i).ncard ≤ 3 := by
    have hLe : (B i).ncard ≤ (D.boundary i.val).ncard := by
      have hImage : Subtype.val '' B i ⊆ D.boundary i.val := image_preimage_subset _ _
      exact (ncard_image_of_injective (B i) Subtype.val_injective).symm.le.trans
        (ncard_le_ncard hImage)
    have hNo : ¬ D.IsVortex i.val := fun h => i.property.2 (R.only_vortex _ i.property.1 h)
    exact hLe.trans (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hNo))
  have hShared ⦃i j : I⦄ (hij : i ≠ j) : (K i).verts ∩ (K j).verts ⊆ B i ∩ B j := by
    intro x hx
    have hN := D.shared_cell_vertices hS i.property.1 j.property.1
      (fun h => hij (Subtype.ext h)) hx
    change x.val ∈ D.boundary i.val ∧ x.val ∈ D.boundary j.val
    exact ⟨D.cell_nodes_eq_boundary hS i.property.1 ▸ ⟨hN, hx.1⟩,
      D.cell_nodes_eq_boundary hS j.property.1 ▸ ⟨hN, hx.2⟩⟩
  have hContact ⦃i j : I⦄ (hij : i ≠ j) : E i ∩ E j ⊆ p '' (B i ∩ B j) := by
    intro q hq
    obtain ⟨v, rfl⟩ := D.meet_vertices i.property.1 j.property.1 (fun h => hij (Subtype.ext h))
      ⟨hSub i hq.1, hSub j hq.2⟩
    have hv := D.shared_cell_vertices hS i.property.1 j.property.1
      (fun h => hij (Subtype.ext h)) ⟨hSub i hq.1, hSub j hq.2⟩
    have hvBd : v ∈ D.boundary i.val :=
      D.cell_nodes_eq_boundary hS i.property.1 ▸ ⟨hv, hSub i hq.1⟩
    have hContact : D.drawing.point v ∈ p '' B i := hMeet i ▸
      (show D.drawing.point v ∈ E i ∩ discBd i.val from ⟨hq.1, hvBd⟩)
    obtain ⟨x, _, he⟩ := hContact
    have hEq : x.val = v := R.point.injective he
    have hxIn : x ∈ (K i).verts ∩ (K j).verts := by
      change R.point x.val ∈ i.val ∧ R.point x.val ∈ j.val
      rw [hEq]
      exact ⟨hSub i hq.1, hSub j hq.2⟩
    exact ⟨x, hShared hij hxIn, he⟩
  have hRimContact (i : I) : E i ∩ discBd R.rendition.disk ⊆ p '' B i := by
    rintro q ⟨hq, hqRim⟩
    have hqBd : q ∈ discBd i.val := by
      by_contra hn
      exact (discInt_mono (fun a => (hS.2.2 a).isManifoldPoint) (hD i)
        (R.rendition.cells_le i.val i.property.1) ⟨hSub i hq, hn⟩).2 hqRim
    exact hMeet i ▸ ⟨hq, hqBd⟩
  obtain ⟨Ω', Ω₀, hRestrict, hBar, hFun, hOrder⟩ :=
    exists_restricted_natural_order R.rendition.order U
  have hRim : Ω₀.bar = {x | x ∈ ⋃ i, B i ∧ p x ∈ discBd R.rendition.disk} := by
    ext x
    have hBar₀ : x ∈ Ω₀.bar ↔ x.val ∈ Ω.bar := by rw [hBar, hRestrict.1]; exact ⟨And.left, fun h => ⟨h, x.property⟩⟩
    rw [hBar₀]
    constructor
    · intro hx
      have hxRim : x.val ∈ D.boundary R.rendition.disk := R.rendition.rim ▸ hx
      obtain ⟨i, hi⟩ := hKCover x
      have hxB : x ∈ B i := by
        change x.val ∈ D.boundary i.val
        rw [← D.cell_nodes_eq_boundary hS i.property.1]
        exact ⟨R.rendition.rim_nodes hx, hi⟩
      exact ⟨mem_iUnion.mpr ⟨i, hxB⟩, hxRim⟩
    · intro hx
      have hxRim : x.val ∈ D.boundary R.rendition.disk := hx.2
      exact R.rendition.rim.symm ▸ hxRim
  obtain ⟨Q, hDisk, hFree⟩ := exists_vortexFree_rendition_of_arranged_pieces hS
    R.rendition.isDisc K B E p hClosed (fun i => (hSub i).trans (R.rendition.cells_le _ i.property.1))
    hKCover hOwner hBSub hSmall (@hShared) (@hContact) hRimContact
    (R.point.injective.comp Subtype.val_injective).injOn (fun i _ hx => hMarks i (mem_image_of_mem _ hx))
    hRim hOrder
  exact ⟨Ω', Ω₀, Q, hRestrict, hBar, hFun, hDisk, hFree⟩

end Paper2.ExtTW2022
