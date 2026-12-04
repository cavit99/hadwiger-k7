module

public import Paper2.ExtDT2014.FullBoundaryNormal
public import Paper2.ExtDT2014.CuffChordSplit
public import Paper2.ExtDT2014.CuffMetric
public import Paper2.ExtDT2014.ClosedPortrayalTangle
import GraphMinor.GM11.Section64b
import GraphMinor.GM11.Theorem61
import GraphMinor.GM11.Theorem65
import GraphMinor.GM11.Theorem66
import GraphMinor.GM14.Section9a
import GraphMinor.GM17.Section14
import GraphMinor.GM17.ArcDisc
import GraphMinor.Surface.AddCrosscap

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z] [T2Space Z]

omit [T2Space Z] in
private theorem line_preimage_of_embedding {S : Type} [TopologicalSpace S]
    {f : S → Z} (hf : IsEmbedding f) {A : Set Z} (hA : A ⊆ range f) {u v : S}
    (hl : IsLineWithEnds A (f u) (f v)) :
    IsLineWithEnds (f ⁻¹' A) u v := by
  let B := f ⁻¹' A
  have hf' := hf.comp (IsEmbedding.subtypeVal (p := (· ∈ B)))
  have hRange : range (fun x : B => f x.val) = A := by
    change range (f ∘ (Subtype.val : B → S)) = A
    rw [range_comp, Subtype.range_coe]
    exact image_preimage_eq_iff.mpr hA
  obtain ⟨o, h₀, h₁⟩ := hl
  let g := (Homeomorph.setCongr hRange.symm).trans hf'.toHomeomorph.symm
  have hg (x : A) : f (g x).val = x.val := by
    have hh := hf'.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hRange.symm x)
    exact congrArg Subtype.val hh
  exact ⟨o.trans g, hf.injective ((hg (o 0)).trans h₀), hf.injective ((hg (o 1)).trans h₁)⟩

private theorem small_areaGraph_of_small_cell_points (π : Portrayal G)
    (cap : GM19.IsCappedSurface π.S Z)
    {T : Set (Hypergraph V E × Hypergraph V E)} {B : Set Z}
    (hB : IsClosedDisc B) (point : Set π.S → π.S) (hp : ∀ c ∈ π.Γ.C, point c ∈ c)
    (hn : ∀ c ∈ π.Γ.C, Disjoint (cap.emb '' c) (discBd B))
    (hs : IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) B)) :
    IsSmallWrt T (π.areaGraph (cap.emb ⁻¹' B)) := by
  let : T2Space π.S := π.isSurface.2.1
  have he : portrayalGraphAt π (cap.emb ∘ point) B = π.areaGraph (cap.emb ⁻¹' B) := by
    unfold portrayalGraphAt Portrayal.areaGraph
    congr 1
    ext c
    change (c ∈ π.Γ.C ∧ cap.emb (point c) ∈ B) ↔ (c ∈ π.Γ.C ∧ c ⊆ cap.emb ⁻¹' B)
    constructor
    · rintro ⟨hc, hin⟩
      refine ⟨hc, fun x hx => ?_⟩
      have hside := subset_or_disjoint_of_frontier hB.isClosed
        ((π.Γ.cell_isPathConnected hc).isConnected.isPreconnected.image cap.emb cap.isEmbedding.continuous.continuousOn)
        ((IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hB).symm ▸ hn c hc)
      exact (hside.resolve_right (fun h => disjoint_left.mp h (mem_image_of_mem _ (hp c hc)) hin))
        (mem_image_of_mem _ hx)
    · rintro ⟨hc, hin⟩
      exact ⟨hc, hin (hp c hc)⟩
  exact he ▸ hs

/-- On the boundary drawing with cuff seams, every short circuit has a
normalised small disc. Normalisation fixes the vertex set and every cap.
The disc avoids the cuffs whose open caps the circuit misses. -/
theorem exists_normalised_small_disc_of_boundary_circuit
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r m : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (cap : GM19.IsCappedSurface π.S Z) {D K C : Drawing Z}
    (hDV : D.V = cap.emb '' π.Γ.N)
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K) (hl : C.length < 2 * m)
    (hregion : ∀ Θ ∈ cuffs π.S, cap.cuffDisc Θ ∈ D.R)
    (hbdU : ∀ Θ ∈ cuffs π.S, cap.emb '' Θ ⊆ D.U)
    (hOne : ∀ Θ Ψ, Θ ∈ cuffs π.S → Ψ ∈ cuffs π.S →
      (C.V ∩ cap.cuffDisc Θ).Nonempty → (C.V ∩ cap.cuffDisc Ψ).Nonempty → Θ = Ψ)
    (hm : m ≤ r) (hbudget : m + m * p < θ)
    (e : Z ≃ₜ Z) (he : EqOn e id ((⋃ Θ ∈ cuffs π.S, closure (cap.cuffDisc Θ)) ∪ D.V))
    (hn : π.Γ.IsNormal (cap.emb ⁻¹' (e '' C.U)))
    (hCount : 2 * ((cap.emb ⁻¹' (e '' C.U)) ∩ π.Γ.N).ncard ≤ C.length) :
    ∃ B : Set Z, IsClosedDisc B ∧ discBd B = e '' C.U ∧
      (∀ c ∈ π.Γ.C, Disjoint (cap.emb '' c) (discBd B)) ∧
      IsSmallWrt T (π.areaGraph (cap.emb ⁻¹' B)) ∧
      ∀ Θ ∈ cuffs π.S, Disjoint C.V (cap.cuffDisc Θ) → Disjoint B (cap.cuffDisc Θ) := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace π.S := π.connected
  let : ConnectedSpace Z := cap.connected
  let A := e '' C.U
  let F := cap.emb ⁻¹' A
  have hArc : IsOArc A := Surface.isOArc_image e.isEmbedding (GM11.IsCircuit.isOArc_U hC)
  have hCard : (F ∩ π.Γ.N).ncard ≤ m := by
    change 2 * (F ∩ π.Γ.N).ncard ≤ C.length at hCount
    omega
  have hfixed {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S) {x : Z}
      (hx : x ∈ closure (cap.cuffDisc Θ)) : e x = x :=
    he (Or.inl (mem_iUnion₂.mpr ⟨Θ, hΘ, hx⟩))
  have hStill {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S) {x : Z}
      (hx : x ∈ closure (cap.cuffDisc Θ)) : x ∈ A ↔ x ∈ C.U := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact e.injective (hyx.trans (hfixed hΘ hx).symm) ▸ hy
    · intro h
      exact ⟨x, h, hfixed hΘ hx⟩
  have hNorm : ∀ c ∈ π.Γ.C, Disjoint (cap.emb '' c) A := by
    intro c hc
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hxA
    exact (π.Γ.cell_subset_diff hc hx).2 (hn ⟨hxA, π.Γ.cell_subset_U hc hx⟩)
  by_cases hVisit : ∃ Θ ∈ cuffs π.S, (C.V ∩ cap.cuffDisc Θ).Nonempty
  · obtain ⟨Θ, hΘ, hVisit⟩ := hVisit
    let Dcap := closure (cap.cuffDisc Θ)
    have hDisc := cap.cuffDisc_closedDisc Θ hΘ
    have hCap : cap.cuffDisc Θ = discInt Dcap := cap.cuffDisc_eq_discInt π.isSurface hΘ
    have hBd : discBd Dcap = cap.emb '' Θ := cap.cuffDisc_bd Θ hΘ
    obtain ⟨u₀, hu₀, v₀, hv₀, _, _q, _hq, L, hL, hLD, hLb, hCover⟩ :=
      exists_cap_chord_trace_in_closed_face cap.isClosedSurface hK hC hCK hDisc
        (hCap ▸ hregion Θ hΘ) (hBd.symm ▸ hbdU Θ hΘ)
        (by
          obtain ⟨x, hxV, hxCap⟩ := hVisit
          exact ⟨x, C.V_subset_U hxV, hCap ▸ hxCap⟩)
    obtain ⟨u, huΘ, rfl⟩ := hBd ▸ hu₀.2
    obtain ⟨v, hvΘ, rfl⟩ := hBd ▸ hv₀.2
    have hLA : L ⊆ A := fun _ hx => (hStill hΘ (hLD hx).2).mpr (hLD hx).1
    obtain ⟨P, hP, hPA, hPL⟩ := oarc_split hArc hL hLA
    have hSubR : P ⊆ range cap.emb := by
      intro z hz
      by_contra hnR
      obtain ⟨Ψ, hΨ, hzΨ⟩ := mem_iUnion₂.mp (cap.compl_eq ▸ hnR : z ∈ ⋃ Ψ ∈ cuffs π.S, cap.cuffDisc Ψ)
      have hzA : z ∈ A := hPA ▸ Or.inr hz
      have hzC := (hStill hΨ (subset_closure hzΨ)).mp hzA
      have hnon : (C.V ∩ cap.cuffDisc Ψ).Nonempty := by
        by_contra h
        exact disjoint_left.mp (radial_subdrawing_disjoint_region_of_disjoint_vertices
          cap.isClosedSurface hK hCK (hregion Ψ hΨ) (disjoint_left.mpr fun x hx hy => h ⟨x, hx, hy⟩)) hzC hzΨ
      have heq := hOne Θ Ψ hΘ hΨ hVisit hnon
      have hzB : z ∈ Dcap := subset_closure (heq.symm ▸ hzΨ)
      rcases hCover ⟨hzC, hzB⟩ with h | h
      · have hzEnds : z ∈ ({cap.emb u, cap.emb v} : Set Z) :=
          hPL ▸ (show z ∈ L ∩ P from ⟨h, hz⟩)
        exact hnR (pair_subset (mem_range_self _) (mem_range_self _) hzEnds)
      · exact hnR (image_subset_range _ _ (hDV ▸ h))
    let P₀ := cap.emb ⁻¹' P
    have hPim : cap.emb '' P₀ = P := image_preimage_eq_iff.mpr hSubR
    have hP₀ := line_preimage_of_embedding cap.isEmbedding hSubR hP
    have hSub : P₀ ⊆ F := by
      intro x hx
      change cap.emb x ∈ A
      exact hPA ▸ Or.inr (show cap.emb x ∈ P from hx)
    have hPnormal : π.Γ.IsNormal P₀ := fun _ hx => hn ⟨hSub hx.1, hx.2⟩
    have hPcard : (P₀ ∩ π.Γ.N).ncard ≤ m :=
      (ncard_le_ncard (inter_subset_inter_left _ hSub) (π.Γ.finite_N.inter_of_right _)).trans hCard
    have hProper : P₀ ∩ bd π.S ⊆ Θ := by
      rintro x ⟨hxP, hxB⟩
      let Ψ := connectedComponentIn (bd π.S) x
      have hΨ : Ψ ∈ cuffs π.S := ⟨x, hxB, rfl⟩
      have hxΨ : x ∈ Ψ := mem_connectedComponentIn hxB
      by_contra hout
      have hne : Θ ≠ Ψ := fun h => hout (h.symm ▸ hxΨ)
      exact no_short_normal_path_between_cuffs hT π htrue hw hred hPnormal (hPcard.trans hm)
        hΘ hΨ hne huΘ hxΨ
        ((GM11.joinedIn_line hP₀.symm hxP (fun h => hout (h.symm ▸ hvΘ))).mono sdiff_subset).symm
    have hex (c : Set π.S) (hc : c ∈ π.Γ.C) := (π.Γ.cell_isPathConnected hc).nonempty
    choose! point hp using hex
    obtain ⟨B, hB, hb, hs, hOther⟩ := exists_small_disc_across_cap_with_contacts hT π htrue hw hred
      cap hΘ point hp hm hbudget huΘ hvΘ hP₀ hProper hPnormal hPcard hL
      (hLD.trans inter_subset_right) (hBd ▸ hLb)
    have hb' : discBd B = A := hb.trans ((congrArg (fun X => X ∪ L) hPim).trans
      ((Set.union_comm P L).trans hPA))
    refine ⟨B, hB, hb', hb'.symm ▸ hNorm,
      small_areaGraph_of_small_cell_points π cap hB point hp (hb'.symm ▸ hNorm) hs, ?_⟩
    intro Ψ hΨ hdis
    exact hOther Ψ hΨ (fun h => (not_disjoint_iff_nonempty_inter.mpr hVisit) (h ▸ hdis))
  · have hRange : A ⊆ range cap.emb := by
      intro z hz
      by_contra hnR
      obtain ⟨Θ, hΘ, hzΘ⟩ := mem_iUnion₂.mp (cap.compl_eq ▸ hnR : z ∈ ⋃ Θ ∈ cuffs π.S, cap.cuffDisc Θ)
      have hd : Disjoint C.V (cap.cuffDisc Θ) := disjoint_left.mpr
        fun x hx hy => hVisit ⟨Θ, hΘ, x, hx, hy⟩
      exact disjoint_left.mp (radial_subdrawing_disjoint_region_of_disjoint_vertices cap.isClosedSurface
        hK hCK (hregion Θ hΘ) hd) ((hStill hΘ (subset_closure hzΘ)).mp hz) hzΘ
    have hIm : cap.emb '' F = A := image_preimage_eq_iff.mpr hRange
    have hEmb := cap.isEmbedding.comp (IsEmbedding.subtypeVal (p := (· ∈ F)))
    have hrange : range (fun x : F => cap.emb x.val) = A := by
      change range (cap.emb ∘ (Subtype.val : F → π.S)) = _
      rw [range_comp, Subtype.range_coe, hIm]
    obtain ⟨o⟩ := hArc
    have hF : IsOArc F := ⟨o.trans ((Homeomorph.setCongr hrange.symm).trans hEmb.toHomeomorph.symm)⟩
    obtain ⟨B, hB, hb, hs⟩ := (smallDiscs_of_redundant_portrayal hT π htrue hw hred).1
      F hF hn (hCard.trans hm)
    have hb' := (discBd_image cap.isEmbedding B).trans ((congrArg (fun X => cap.emb '' X) hb).trans hIm)
    refine ⟨cap.emb '' B, image_emb_disc cap.isEmbedding hB, hb', hb'.symm ▸ hNorm, ?_, ?_⟩
    · rwa [preimage_image_eq _ cap.isEmbedding.injective]
    · exact fun Θ hΘ _ => disjoint_left.mpr fun _ h h' =>
        cap.notMem_range hΘ h' (image_subset_range _ _ h)

/-- While the cuff seams are present, the cell-induced tangle is respectful.
Its metric separates the cap faces by its full order. -/
theorem exists_metric_of_boundary_drawing
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r m : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (cap : GM19.IsCappedSurface π.S Z) {D : Drawing Z}
    (hD : (PaintingOrDrawing.drawing D).IsTwoCell)
    (hDV : D.V = cap.emb '' π.Γ.N)
    (hreg : ∀ R ∈ π.Γ.regions, IsOpenDisc R ∧ IsOArc (closure R \ R))
    (hacc : ∀ R ∈ D.R, CappedFaceAccess π.Γ cap R)
    (hCap : ∀ Θ ∈ cuffs π.S, cap.cuffDisc Θ ∈ D.R)
    (hcell : ∀ c ∈ π.Γ.C, 2 ≤ (tilde c).ncard)
    (hgap : ∀ c ∈ π.Γ.C, ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
      ∃ L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E)
    (hseam : ∀ c ∈ π.Γ.C, (c ∩ bd π.S).Nonempty →
      cap.emb '' ((closure c ∩ bd π.S) \ π.Γ.N) ∈ D.E)
    (htri : ∀ c ∈ π.Γ.C, 3 ≤ (tilde c).ncard → cap.emb '' discInt (closure c) ∈ D.R)
    (hm : 2 ≤ m) (hmr : 3 * m ≤ r) (hbudget : (2 * m) + (2 * m) * p < θ) :
    ∃ d, GM14.HasTangleMetric D m
      (GM19.skeletonTangle cap.emb D.toHypergraph (portrayalCellTangle π T (2 * m)) m) d ∧
      ∀ Θ Ψ, Θ ∈ cuffs π.S → Ψ ∈ cuffs π.S → Θ ≠ Ψ →
        m ≤ d (cap.cuffDisc Θ) (cap.cuffDisc Ψ) := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  let : LocallyConnectedSpace Z := IsClosedSurface.locallyConnectedSpace cap.isClosedSurface
  let P := PaintingOrDrawing.drawing D
  let TD := GM19.skeletonTangle cap.emb D.toHypergraph (portrayalCellTangle π T (2 * m)) m
  have hcuff (Θ Ψ : Set π.S) (hΘ : Θ ∈ cuffs π.S) (hΨ : Ψ ∈ cuffs π.S) (hne : Θ ≠ Ψ)
      (R : Set Z) (hR : R ∈ D.R) : ¬ (cap.cuffDisc Θ ⊆ R ∧ cap.cuffDisc Ψ ⊆ R) := by
    intro h
    obtain ⟨x, hx⟩ := region_nonempty (hCap Θ hΘ)
    obtain ⟨y, hy⟩ := region_nonempty (hCap Ψ hΨ)
    have h₁ := region_eq_of_mem (hCap Θ hΘ) hR hx (h.1 hx)
    have h₂ := region_eq_of_mem (hCap Ψ hΨ) hR hy (h.2 hy)
    exact disjoint_left.mp (cap.cuffDisc_disjoint Θ hΘ Ψ hΨ hne) (subset_closure hx)
      (subset_closure (h₂.trans h₁.symm ▸ hx))
  have hBound (n : ℕ) (hn : n ≤ 2 * m) : n + n * p < θ :=
    (Nat.add_le_add hn (Nat.mul_le_mul_right p hn)).trans_lt hbudget
  have hCellT := isTangle_portrayalCellTangle_of_warp π hT htrue.1 hw (by omega)
    (fun n hn => hBound n hn.le)
  have hTD : IsTangle D.toHypergraph m TD := by
    apply GM19.isTangle_skeletonTangle cap.isEmbedding.injective hDV _ (fun _ h => hCellT.isSeparation h)
      (GM17.theorem_14_1_proof (by omega) (by omega) hCellT)
    rintro x y ⟨hxy, c, ⟨hc, hx⟩, ⟨_, hy⟩⟩
    obtain ⟨L, hL, he⟩ := hgap c hc x hx y hy hxy
    have he' : closure (cap.emb '' (L \ π.Γ.N)) = cap.emb '' L := by
      rw [(cap.isClosedEmbedding π.isSurface).closure_image_eq, show L \ π.Γ.N = L \ ({x, y} : Set π.S) from by
        ext z
        exact ⟨fun hz => ⟨hz.1, fun h => hz.2 ((hL.2.2.2.symm ▸ h : z ∈ L ∩ π.Γ.N).2)⟩,
          fun hz => ⟨hz.1, fun h => hz.2 (hL.2.2.2 ▸ ⟨hz.1, h⟩)⟩⟩, closure_sdiff_pair hL.2.1]
    refine ⟨_, he, ?_, ?_⟩
    · exact ⟨he, hDV.symm ▸ mem_image_of_mem _ (π.Γ.tilde_subset_N hc hx),
        he'.symm ▸ mem_image_of_mem _ hL.2.1.left_mem⟩
    · exact ⟨he, hDV.symm ▸ mem_image_of_mem _ (π.Γ.tilde_subset_N hc hy),
        he'.symm ▸ mem_image_of_mem _ hL.2.1.right_mem⟩
  obtain ⟨K, hK⟩ := GM11.exists_radialDrawing cap.isClosedSurface hD
  have hbdU (Θ : Set π.S) (hΘ : Θ ∈ cuffs π.S) : cap.emb '' Θ ⊆ D.U := by
    intro z hz
    have hb := cap.cuffDisc_bd Θ hΘ
    have h := closure_region_subset (hCap Θ hΘ) (Surface.discBd_subset _ (hb.symm ▸ hz))
    exact h.resolve_left fun h =>
      (cap.cuffDisc_eq_discInt π.isSurface hΘ ▸ h : z ∈ discInt (closure (cap.cuffDisc Θ))).2
        (hb.symm ▸ hz)
  have hgap' (c : Set π.S) (hc : c ∈ π.Γ.C) :
      (tilde c).ncard = 2 → ∃ L u v, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E := by
    intro ht
    obtain ⟨u, v, huv, hEnds⟩ := ncard_eq_two.mp ht
    obtain ⟨L, hL, he⟩ := hgap c hc u (hEnds ▸ mem_insert _ _) v
      (hEnds ▸ mem_insert_of_mem _ rfl) huv
    exact ⟨L, u, v, hL, he⟩
  have hspec (C : Drawing Z) (hc : C.IsCircuit) (hs : C.IsSubdrawing K) (hl : C.length < 2 * m) :
      ∃ Δ : Set Z, IsClosedDisc Δ ∧ subBd Δ = C.U ∧ (P.inter Δ, P.interOutside Δ) ∈ TD ∧
        ∀ Θ ∈ cuffs π.S, Disjoint C.V (cap.cuffDisc Θ) → Disjoint Δ (cap.cuffDisc Θ) := by
    obtain ⟨e, he, hn, hCount, _⟩ := exists_push_off_boundary_cells π.isSurface cap π.Γ
      hDV hgap' hseam hcell htri hK hc hs
    have hOnce (Θ Ψ : Set π.S) (hΘ : Θ ∈ cuffs π.S) (hΨ : Ψ ∈ cuffs π.S)
        (hx : (C.V ∩ cap.cuffDisc Θ).Nonempty) (hy : (C.V ∩ cap.cuffDisc Ψ).Nonempty) :
        Θ = Ψ := by
      by_contra hne
      obtain ⟨x, hx⟩ := hx
      obtain ⟨y, hy⟩ := hy
      exact radial_circuit_visits_at_most_one_cuff hT π htrue hw hred hreg cap hDV hK hacc
        (fun c hc _ u hu v hv hne => (hgap c hc u hu v hv hne).imp (fun _ h => h.1))
        hcuff hΘ hΨ hne (hCap Θ hΘ) (hCap Ψ hΨ) Subset.rfl Subset.rfl hc hs (by omega) hx hy
    obtain ⟨B, hB, hb, hnormal, hsmall, hAvoid⟩ :=
      exists_normalised_small_disc_of_boundary_circuit hT π htrue hw hred cap hDV hK hc hs hl
        hCap hbdU hOnce (by omega) (hBound m (by omega)) e he hn hCount
    let Δ := e.symm '' B
    have hΔ : IsClosedDisc Δ := image_emb_disc e.symm.isEmbedding hB
    have hΔb : discBd Δ = C.U := by
      rw [discBd_image e.symm.isEmbedding, hb, ← image_comp]
      simp
    refine ⟨Δ, hΔ, (subBd_eq_frontier Δ).trans ((IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hΔ).trans hΔb),
      radial_disc_mem_skeleton_tangle_of_normalised_disc π cap hDV hK hc hs hl (by omega)
        hB hnormal hsmall e (fun _ hx => he (Or.inr hx)) rfl hΔb, ?_⟩
    intro Θ hΘ hd
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hxc
    have hfix : e.symm (e.symm x) = e.symm x :=
      e.symm_apply_eq.mpr (he (Or.inl (mem_iUnion₂.mpr ⟨Θ, hΘ, subset_closure hxc⟩))).symm
    have hx' : e.symm x = x := e.symm.injective hfix
    exact disjoint_left.mp (hAvoid Θ hΘ hd) hx (hx' ▸ hxc)
  let ins (C : Drawing Z) : Set Z := if h : C.IsCircuit ∧ C.IsSubdrawing K ∧ C.length < 2 * m then
    (hspec C h.1 h.2.1 h.2.2).choose else ∅
  have hDiscs (C : Drawing Z) (hc : C.IsCircuit) (hb : C.IsSubdrawing K) (hl : C.length < 2 * m) :
      IsClosedDisc (ins C) ∧ subBd (ins C) = C.U ∧
        (P.inter (ins C), P.interOutside (ins C)) ∈ TD ∧
        ∀ Θ ∈ cuffs π.S, Disjoint C.V (cap.cuffDisc Θ) → Disjoint (ins C) (cap.cuffDisc Θ) := by
    have h : C.IsCircuit ∧ C.IsSubdrawing K ∧ C.length < 2 * m := ⟨hc, hb, hl⟩
    simpa only [ins, dite_eq_left h] using (hspec C hc hb hl).choose_spec
  have hDerived : IsDerivedSlope P K m TD ins := fun C hc hs hl =>
    ⟨(hDiscs C hc hs hl).1, (hDiscs C hc hs hl).2.1, (hDiscs C hc hs hl).2.2.1⟩
  have hE : D.E.Nonempty := GM14.edgeSet_nonempty_of_isTangle hTD hm
  have hf := regionFacts_any (Γ := P) cap.isClosedSurface hE hK
  have hPret : IsPretangle P.toHypergraph m TD := hTD.isPretangle
  have hEq := (theorem_6_3_of_regionFacts (Γ := P) cap.isClosedSurface hPret hK.2.1 hDerived hf).2
  have hSlope := isSlope_of_derived (Γ := P) cap.isClosedSurface hPret hK.2.1.1 hDerived
  have hRespect : P.IsRespectful m TD :=
    hEq.symm ▸ isRespectful_induced (Γ := P) cap.isClosedSurface hE hK hTD.one_le hSlope
  refine ⟨GM14.tangleMetric D K ins m, ⟨⟨hD, hTD, hRespect⟩, K, ins, hK, hDerived, fun _ _ _ _ => rfl⟩, ?_⟩
  intro Θ Ψ hΘ hΨ hne
  apply tangleMetric_cuffs_of_inside_visits hT π htrue hw hred hreg cap hDV hK hacc
    (fun c hc _ u hu v hv hne => (hgap c hc u hu v hv hne).imp (fun _ h => h.1)) hcuff hSlope
    _ hmr hΘ hΨ hne (hCap Θ hΘ) (hCap Ψ hΨ) Subset.rfl Subset.rfl
  intro Ω hΩ R hR hcap x hx C hc hs hl hxins
  have hre : cap.cuffDisc Ω = R := by
    obtain ⟨y, hy⟩ := region_nonempty (hCap Ω hΩ)
    exact region_eq_of_mem (hCap Ω hΩ) hR hy (hcap hy)
  have hxΩ : x ∈ cap.cuffDisc Ω := hre.symm ▸ hx.2
  by_contra hxC
  have hd : Disjoint C.V (cap.cuffDisc Ω) := disjoint_left.mpr fun y hy hyo =>
    hxC ((hub_unique ⟨hK.1, hK.2.1⟩ hR hx.2 hx.1 (hcap hyo) (hs.1 hy)).symm ▸ hy)
  exact disjoint_left.mp ((hDiscs C hc hs hl).2.2.2 Ω hΩ hd) hxins hxΩ

end Paper2.ExtDT2014
