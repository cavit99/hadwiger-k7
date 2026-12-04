module

public import Paper2.ExtDT2014.CellTangle
public import Paper2.ExtDT2014.ClosedNormalCircuit
import GraphMinor.GM11.Theorem61
import GraphMinor.GM11.Theorem65
import GraphMinor.GM11.Theorem66
import GraphMinor.GM17.Section7

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface
open GraphMinor.Hypergraph

variable {V E : Type} {G : Hypergraph V E}

private def cellPart (π : Portrayal G) (I : Set (Set π.S)) (X : Set π.S) (hI : I ⊆ π.Γ.C)
    (hX : X ⊆ π.Γ.N) (hends : ∀ c ∈ I, tilde c ⊆ X) : Hypergraph π.S (Set π.S) where
  vertexSet := X
  edgeSet := I
  Inc c x := c ∈ I ∧ x ∈ tilde c
  vertex_mem_of_inc _ _ h := hends _ h.1 h.2
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := π.Γ.finite_N.subset hX
  edgeSet_finite := π.Γ.finite_cells.subset hI

private theorem cellPart_le (π : Portrayal G) {I : Set (Set π.S)} {X : Set π.S} (hI : I ⊆ π.Γ.C)
    (hX : X ⊆ π.Γ.N) (hends : ∀ c ∈ I, tilde c ⊆ X) :
    cellPart π I X hI hX hends ≤ portrayalCellHypergraph π where
  vertexSet_subset := hX
  edgeSet_subset := hI
  ends_eq c hc := by
    ext x
    exact ⟨fun hx => ⟨hc, hx.2⟩, fun hx => ⟨hI hx.1, hx.2⟩⟩

/-- The small side of a normalised disc determines the orientation in the
cell-induced skeleton tangle. The change of boundary fixes skeleton nodes. -/
theorem radial_disc_mem_skeleton_tangle_of_normalised_disc {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z) {D K C : Drawing Z}
    (hV : D.V = cap.emb '' π.Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K) {m θ : ℕ} (hl : C.length < 2 * m)
    {T : Set (Hypergraph V E × Hypergraph V E)} (horder : m ≤ θ)
    {B : Set Z} (hB : IsClosedDisc B)
    (hnormal : ∀ c ∈ π.Γ.C, Disjoint (cap.emb '' c) (discBd B))
    (hsmall : IsSmallWrt T (π.areaGraph (cap.emb ⁻¹' B))) (e : Z ≃ₜ Z)
    (he : EqOn e id D.V)
    {Δ : Set Z} (hΔ : Δ = e.symm '' B) (hbd : discBd Δ = C.U) :
    let P := PaintingOrDrawing.drawing D
    (P.inter Δ, P.interOutside Δ) ∈ GM19.skeletonTangle cap.emb D.toHypergraph (portrayalCellTangle π T θ) m := by
  let : T2Space π.S := π.isSurface.2.1
  let P := PaintingOrDrawing.drawing D
  have hdisc : IsClosedDisc Δ := hΔ.symm ▸ image_emb_disc e.symm.isEmbedding hB
  have hfr := (IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hdisc).trans hbd
  have hsep : D.toHypergraph.IsSeparation (P.inter Δ) (P.interOutside Δ) :=
    isSeparation_inter hdisc.isClosed (fun x hx => hK.2.1.1.subset ⟨hx.2, hCK.U_subset (hfr ▸ hx.1)⟩)
  have hlt : separationOrder (P.inter Δ) (P.interOutside Δ) < m := by
    have hbip := two_mul_ncard_le_length D.V (bipartite_of_preRadial hK.2.1) hC hCK
    have hbound := ncard_le_ncard (s := (P.inter Δ ∩ P.interOutside Δ).vertexSet)
      (t := D.V ∩ C.V) (fun x hx => by
        have h := inter_outside_vertex hK.2.1.2.1 hCK hfr hx
        exact ⟨h.2, h.1⟩) (D.finite_V.inter_of_left _)
    unfold separationOrder
    omega
  let I := {c ∈ π.Γ.C | c ⊆ cap.emb ⁻¹' B}
  let J := π.Γ.C \ I
  let X := π.Γ.N ∩ cap.emb ⁻¹' Δ
  let Y := π.Γ.N ∩ cap.emb ⁻¹' closure (univ \ Δ)
  have hin (n : π.S) (hnN : n ∈ π.Γ.N) : cap.emb n ∈ Δ ↔ cap.emb n ∈ B := by
    rw [hΔ, e.image_symm, mem_preimage, he (hV.symm ▸ mem_image_of_mem _ hnN)]
    rfl
  have hX : ∀ c ∈ I, tilde c ⊆ X := fun c hc n hn => by
    have hnN := π.Γ.tilde_subset_N hc.1 hn
    have hcl : cap.emb n ∈ closure (cap.emb '' c) :=
      map_mem_closure cap.isEmbedding.continuous hn.1 (fun x hx => mem_image_of_mem _ hx)
    refine ⟨hnN, (hin n hnN).mpr (closure_minimal ?_ hB.isClosed hcl)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hc.2 hx
  have hY : ∀ c ∈ J, tilde c ⊆ Y := fun c hc n hn => by
    have hnN := π.Γ.tilde_subset_N hc.1 hn
    have hside := subset_or_disjoint_of_frontier hB.isClosed
      ((π.Γ.cell_isPathConnected hc.1).isConnected.isPreconnected.image cap.emb
        cap.isEmbedding.continuous.continuousOn)
      ((IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hB).symm ▸ hnormal c hc.1)
    have hout := hside.resolve_left fun hs => hc.2 ⟨hc.1, fun x hx => hs (mem_image_of_mem _ hx)⟩
    have hmap : MapsTo (e.symm ∘ cap.emb) c (univ \ Δ) := by
      intro x hx
      refine ⟨mem_univ _, fun h => disjoint_left.mp hout (mem_image_of_mem _ hx) ?_⟩
      exact e.symm.injective.mem_set_image.mp (hΔ ▸ h)
    have hf := map_mem_closure (e.symm.continuous.comp cap.isEmbedding.continuous) hn.1 hmap
    have hfixed : e.symm (cap.emb n) = cap.emb n :=
      e.symm_apply_eq.mpr (he (hV.symm ▸ mem_image_of_mem _ hnN)).symm
    refine ⟨hnN, ?_⟩
    change cap.emb n ∈ closure (univ \ Δ)
    simpa only [Function.comp_apply, hfixed] using hf
  let hI : I ⊆ π.Γ.C := sep_subset _ _
  let hJ : J ⊆ π.Γ.C := sdiff_subset
  let A₀ := cellPart π I X hI inter_subset_left hX
  let B₀ := cellPart π J Y hJ inter_subset_left hY
  have hXV : cap.emb '' A₀.vertexSet = (P.inter Δ).vertexSet := by
    change cap.emb '' (π.Γ.N ∩ cap.emb ⁻¹' Δ) = D.V ∩ Δ
    rw [image_inter_preimage, hV]
  have hYV : cap.emb '' B₀.vertexSet = (P.interOutside Δ).vertexSet := by
    change cap.emb '' (π.Γ.N ∩ cap.emb ⁻¹' closure (univ \ Δ)) = D.V ∩ closure (univ \ Δ)
    rw [image_inter_preimage, hV]
  have hsep₀ : (portrayalCellHypergraph π).IsSeparation A₀ B₀ := by
    apply (isSeparation_iff_of_le (cellPart_le π hI inter_subset_left hX)
      (cellPart_le π hJ inter_subset_left hY)).mpr
    refine ⟨?_, union_sdiff_cancel hI, disjoint_sdiff_self_right.inter_eq⟩
    apply cap.isEmbedding.injective.image_injective
    rw [image_union, hXV, hYV, hsep.vertexSet_union]
    exact hV
  have ho₀ : separationOrder A₀ B₀ = separationOrder (P.inter Δ) (P.interOutside Δ) := by
    change (A₀.vertexSet ∩ B₀.vertexSet).ncard = _
    rw [← ncard_image_of_injective _ cap.isEmbedding.injective, image_inter cap.isEmbedding.injective, hXV, hYV]
    rfl
  exact ⟨hsep, hlt, (A₀, B₀), ⟨hsep₀, ho₀ ▸ hlt.trans_le horder, hsmall⟩, hXV, hYV⟩

private theorem radial_disc_mem_skeleton_tangle {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z) {D K C : Drawing Z}
    (hV : D.V = cap.emb '' π.Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K) {m θ : ℕ} (hl : C.length < 2 * m)
    {T : Set (Hypergraph V E × Hypergraph V E)} (horder : m ≤ θ)
    {B : Set π.S} (hB : IsClosedDisc B) (hn : π.Γ.IsNormal (discBd B))
    (hsmall : IsSmallWrt T (π.areaGraph B)) (e : Z ≃ₜ Z) (he : EqOn e id D.V)
    {Δ : Set Z} (hΔ : Δ = e.symm '' (cap.emb '' B)) (hbd : discBd Δ = C.U) :
    let P := PaintingOrDrawing.drawing D
    (P.inter Δ, P.interOutside Δ) ∈ GM19.skeletonTangle cap.emb D.toHypergraph (portrayalCellTangle π T θ) m := by
  let : T2Space π.S := π.isSurface.2.1
  have hbn : ∀ c ∈ π.Γ.C, Disjoint (cap.emb '' c) (discBd (cap.emb '' B)) := by
    intro c hc
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hb
    rw [discBd_image cap.isEmbedding] at hb
    exact (π.Γ.cell_subset_diff hc hx).2 (hn
      ⟨cap.isEmbedding.injective.mem_set_image.mp hb, π.Γ.cell_subset_U hc hx⟩)
  refine radial_disc_mem_skeleton_tangle_of_normalised_disc π cap hV hK hC hCK hl horder
    (image_emb_disc cap.isEmbedding hB) hbn ?_ e he hΔ hbd
  rwa [preimage_image_eq _ cap.isEmbedding.injective]

/-- With no cuffs, a redundant portrayal's skeleton tangle is respectful
on the capped surface. Its disc orientations are those of the host cell
tangle, independently of whether the capped surface is a sphere. -/
theorem exists_even_slope_skeletonTangle_of_no_cuffs {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r m : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (cap : GM19.IsCappedSurface π.S Z) (hnocuff : cuffs π.S = ∅)
    (hborder : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty) {D K : Drawing Z}
    (hV : D.V = cap.emb '' π.Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hE : D.E.Nonempty) (hmr : m ≤ r)
    (hcell : ∀ c ∈ π.Γ.C, 2 ≤ (tilde c).ncard)
    (hgap : ∀ c ∈ π.Γ.C, ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
      ∃ L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E)
    (htri : ∀ c ∈ π.Γ.C, 3 ≤ (tilde c).ncard → cap.emb '' discInt (closure c) ∈ D.R)
    (hTD : IsTangle D.toHypergraph m (GM19.skeletonTangle cap.emb D.toHypergraph (portrayalCellTangle π T θ) m)) :
    let P := PaintingOrDrawing.drawing D
    let TD := GM19.skeletonTangle cap.emb D.toHypergraph (portrayalCellTangle π T θ) m
    P.IsRespectful m TD ∧ ∃ ins, IsDerivedSlope P K m TD ins ∧ IsEvenSlope K (2 * m) ins := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  let P := PaintingOrDrawing.drawing D
  let TD := GM19.skeletonTangle cap.emb D.toHypergraph (portrayalCellTangle π T θ) m
  have horder : m ≤ θ := by
    have hr := hred.1
    unfold portrayalRedundancy at hr
    omega
  have hrange : range cap.emb = univ := by
    have h := cap.compl_eq
    rw [hnocuff, biUnion_empty] at h
    exact eq_univ_of_forall fun x => by
      by_contra hx
      exact Set.notMem_empty x (h ▸ (show x ∈ (range cap.emb)ᶜ from hx))
  have hins (C : Drawing Z) (hc : C.IsCircuit) (hsub : C.IsSubdrawing K) (hl : C.length < 2 * m) :
      ∃ Δ : Set Z, IsClosedDisc Δ ∧ subBd Δ = C.U ∧ (P.inter Δ, P.interOutside Δ) ∈ TD := by
    obtain ⟨e, F, heF, hF, hn, hcount, he⟩ := exists_closed_normal_curve_of_radial_circuit π.isSurface
      cap π.Γ hV hK hc hsub hcell (fun c hc _ => hgap c hc) (fun c hc _ => htri c hc)
      (hrange.symm ▸ subset_univ _) (fun c hc hcb => (hborder c hc hcb).elim)
    obtain ⟨B, hB, hb, hsmall⟩ := (smallDiscs_of_redundant_portrayal hT π htrue hw hred).1
      F hF hn (by omega)
    let Δ := e.symm '' (cap.emb '' B)
    have hd : IsClosedDisc Δ := image_emb_disc e.symm.isEmbedding (image_emb_disc cap.isEmbedding hB)
    have hbd : discBd Δ = C.U := by
      rw [discBd_image e.symm.isEmbedding, discBd_image cap.isEmbedding, hb, ← heF, ← image_comp]
      simp
    exact ⟨Δ, hd, (subBd_eq_frontier Δ).trans ((IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hd).trans hbd),
      radial_disc_mem_skeleton_tangle π cap hV hK hc hsub hl horder hB (hb.symm ▸ hn) hsmall
        e (fun _ hx => he (Or.inl hx)) rfl hbd⟩
  let ins (C : Drawing Z) := if h : C.IsCircuit ∧ C.IsSubdrawing K ∧ C.length < 2 * m then
    (hins C h.1 h.2.1 h.2.2).choose else ∅
  have hderived : IsDerivedSlope P K m TD ins := by
    intro C hc hsub hl
    have hh : C.IsCircuit ∧ C.IsSubdrawing K ∧ C.length < 2 * m := ⟨hc, hsub, hl⟩
    simpa only [ins, dite_eq_left hh] using (hins C hc hsub hl).choose_spec
  have hf := regionFacts_any (Γ := P) cap.isClosedSurface hE hK
  have hpret : IsPretangle P.toHypergraph m TD := GM11.IsTangle.isPretangle hTD
  have heq := (theorem_6_3_of_regionFacts (Γ := P) cap.isClosedSurface hpret hK.2.1 hderived hf).2
  have hs := isSlope_of_derived (Γ := P) cap.isClosedSurface hpret hK.2.1.1 hderived
  have hrespect : P.IsRespectful m TD :=
    heq.symm ▸ isRespectful_induced (Γ := P) cap.isClosedSurface hE hK hTD.one_le hs
  exact ⟨hrespect, ins, hderived, (theorem_6_5_proof cap.isClosedSurface hE hpret hrespect hK hderived).1 hTD⟩

end Paper2.ExtDT2014
