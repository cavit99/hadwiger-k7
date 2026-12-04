module

public import Paper2.ExtKNTW18Nest.TightNest
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.RuralClean
import GraphMinor.GM09.RuralExtend
import GraphMinor.GM09.Section6b
import GraphMinor.GM09.Section8
import GraphMinor.GM16.RectangularDisc

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

private def edgelessCuff (E : Type) (Ω : CyclicPerm V) : Neighborhood V E :=
  ⟨Graph.noEdge Ω.bar E, Ω, Ω, Ω.finite_bar, finite_empty, Subset.rfl, Subset.rfl⟩

private theorem edgelessCuff_rural (Ω : CyclicPerm V) : (edgelessCuff E Ω).IsRural := by
  obtain ⟨Γ, φ, hφ, hU, hag⟩ := exists_edgeless_presentation Ω
    (G := Graph.noEdge Ω.bar E) rfl rfl
  have hD : IsClosedDisc ClosedUnitDisc := ⟨Homeomorph.refl _⟩
  refine ⟨Γ, ClosedUnitDisc, ClosedUnitDisc, hD, Subset.rfl, ?_, ?_, ?_,
    ⟨φ, hφ, hag⟩, Or.inr ⟨hD, φ, hφ, hag⟩⟩
  · rw [interior_eq_discInt_plane hD, discInt, ← subBd_eq_discBd_plane hD]
    exact hU.trans (fun z hz => ⟨subBd_subset_of_isClosed hD.isCompact.isClosed hz,
      fun hi => hi.2 hz⟩)
  · exact fun v hv => iff_of_true (hag.1 v hv) hv
  · exact fun v hv => iff_of_true (hag.1 v hv) hv

private theorem composition_of_boundary_extension (hG : U.G = S.G)
    (hres : U.Ω.IsRestriction S.Ω.bar S.Ω) :
    ∃ O, S.IsComposition U O ∧ O.IsRural := by
  have hbar := hres.bar_subset
  let G₀ := Graph.noEdge U.Ω.bar E
  have hle : G₀ ≤ S.G := noEdge_le_iff.mpr (hG ▸ U.bar_subset)
  let O₀ := edgelessCuff E U.Ω
  let O : Neighborhood V E := {O₀ with Ω := S.Ω, bar_subset := hbar}
  have hr : O₀.IsRural := edgelessCuff_rural U.Ω
  refine ⟨O, ⟨⟨⟨hG ▸ le_rfl, hle, ?_, ?_, disjoint_empty _⟩, hbar⟩, rfl, rfl, ?_⟩,
    hr.restrict_outer rfl rfl hbar (fun _ _ _ hc => (hres.isClockwise3_iff.mp hc).2.2.2)⟩
  · exact union_eq_left.mpr U.bar_subset |>.trans (congrArg Graph.vertexSet hG)
  · exact (union_empty _).trans (congrArg Graph.edgeSet hG)
  · exact (inter_eq_right.mpr U.bar_subset).symm

private theorem extension_subgaps {Ω Ω' : CyclicPerm V} {a b u : V}
    (ha : a ∈ Ω.bar) (hb : b ∈ Ω.bar) (hab : Ω.interval a b = ∅)
    (hbar : Ω'.bar = Ω.bar ∪ {u}) (hres : Ω'.IsRestriction Ω.bar Ω)
    (hcw : Ω'.IsClockwise3 a u b) : Ω'.interval a u = ∅ ∧ Ω'.interval u b = ∅ := by
  have h := Ω'.isClockwise3_iff.mp hcw
  have hu : u ∈ Ω'.interval a b :=
    ⟨⟨h.2.2.2.2.1, by simp [h.1.symm, h.2.2.1]⟩, hcw⟩
  have onlyNew {w : V} (hw : w ∈ Ω'.interval a b) : w = u := by
    rcases (hbar ▸ hw.1.1 : w ∈ Ω.bar ∪ {u}) with hw' | hw'
    · have hin : w ∈ Ω.interval a b := by
        rw [hres.interval_eq ha hb]
        exact ⟨hw, hw'⟩
      exact (hab ▸ hin).elim
    · exact hw'
  constructor
  · refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    have hw' := onlyNew (Ω'.interval_subset_interval_left hu hw)
    exact Ω'.not_mem_interval_right a u (hw' ▸ hw)
  · refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    have hw' := onlyNew (Ω'.interval_subset_interval_right hu hw)
    exact Ω'.not_mem_interval_left u b (hw' ▸ hw)

/-- An extra foot inside a drawn circuit can obstruct realising a given
truncation as a cut of the fixed nest drawing. The truncation here keeps the
whole graph, with a rural edgeless exterior and one additional boundary foot.
The obstruction concerns that specified truncation and drawing. -/
theorem exists_depth79_truncation_with_interior_foot (hconn : S.IsKConnected 6)
    (hS : ¬ S.IsRuralSociety) (hsize : S.Ω.bar.ncard ≤ 158)
    {a b : V} (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (hab : a ≠ b)
    (hgap : S.Ω.interval a b = ∅) {T : Society V E}
    (htr : IsPlanarTruncation S T N) (P : Presentation N) {s : ℕ} (hs : 2 ≤ s)
    {C : Fin s → Graph V E} (hC : N.IsNest P C) :
    ∃ U O, IsPlanarTruncation S U O ∧ U.G = S.G ∧
      U.HasLinearDecompositionOfDepthLE 79 ∧ ¬ U.IsRuralSociety ∧
      ¬ ∃ D : Set EuclideanPlane, IsClosedDisc D ∧ P.Γ.drawing.U ⊆ D ∧
        ∀ v ∈ U.Ω.bar ∩ V(N.G), graphDrawingVertexSet P.Γ v ⊆ frontier D := by
  obtain ⟨J, D, hJ, hD, horder, _⟩ := exists_tight_nest P hC
  let i : Fin s := ⟨0, by omega⟩
  let j : Fin s := ⟨1, by omega⟩
  obtain ⟨e, he⟩ := (hJ i).1.edgeSet_nonempty
  obtain ⟨v, _, hv⟩ := (J i).exists_isLink_of_mem_edgeSet he
  have hvN : v ∈ V(N.G) := (hJ i).1.1.vertexSet_mono hv.left_mem
  let x := vertexPt P.Γ v
  have hxJ : x ∈ graphDrawingSubgraphU P.Γ (J i) :=
    vertexPt_mem_subgraphU P.Γ hv.left_mem (hJ i).1.1
  have hij : i < j := by change 0 < 1; omega
  have hx : x ∈ interior (D j) := horder i j hij (discBd_subset _ ((hJ i).2.2 ▸ hxJ))
  have hvertex : x ∈ graphDrawingVertexSet P.Γ v := (mem_vertexSet_iff P.Γ hvN).mpr rfl
  have hvbar : v ∉ S.Ω.bar := by
    intro h
    have hbd := (P.mem_bd_Δ_iff v hvN).mpr (htr.2.2.2.1.symm ▸ h) hvertex
    have hint := interior_mono (hD j).2 hx
    rw [subBd_eq_discBd_plane P.isClosedDisc_Δ] at hbd
    rw [interior_eq_discInt_plane P.isClosedDisc_Δ] at hint
    exact hint.2 hbd
  obtain ⟨U, hG, hbar, hres, _⟩ := S.exists_extension ha hb hab
    (htr.2.1.vertexSet_mono hvN) hvbar hgap
  obtain ⟨O, hcomp, hR⟩ := composition_of_boundary_extension hG hres
  have hU : ¬ U.IsRuralSociety := fun h => hS (Paper2.ExtLinkages.rural_of_rural_core
    (fun k hk => hconn k (by omega)) hcomp hR h)
  have hcard : U.Ω.bar.ncard ≤ 159 := by
    rw [hbar]
    exact (ncard_union_le _ _).trans (by rw [ncard_singleton]; omega)
  have hdepth : U.HasLinearDecompositionOfDepthLE 79 := by
    apply U.theorem_8_1_proof (Or.inl ⟨v, hbar ▸ Or.inr rfl⟩)
    intro F hF
    have := twice_transaction_card_le_boundary hF
    omega
  refine ⟨U, O, isPlanarTruncation_of_composition hcomp hR, hG, hdepth, hU, ?_⟩
  rintro ⟨B, hB, hcover, hfeet⟩
  have hDsub : D j ⊆ B := subset_of_discBd_subset hB (hJ j).2.1
    ((hJ j).2.2 ▸ (graphDrawingSubgraphU_subset_U P.Γ (J j)).trans hcover)
  have hxB := interior_mono hDsub hx
  have hxfront := hfeet v ⟨hbar ▸ Or.inr rfl, hvN⟩ hvertex
  rw [hB.isCompact.isClosed.frontier_eq] at hxfront
  exact hxfront.2 hxB

/-- Moving one edge inside a retained ring to the rural exterior can
obstruct a fixed drawing even when every extra foot has an exterior edge.
The two extra feet are consecutive in the extended boundary order. -/
theorem exists_nonisolated_interior_feet (hconn : S.IsKConnected 6)
    (hS : ¬ S.IsRuralSociety) (hsize : S.Ω.bar.ncard ≤ 157)
    {a b : V} (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (hab : a ≠ b)
    (habgap : S.Ω.interval a b = ∅)
    {T : Society V E} (htr : IsPlanarTruncation S T N) (P : Presentation N)
    {C : Graph V E} (hC : IsGraphCircuit N.G C) {R : Set EuclideanPlane}
    (hR : IsClosedDisc R) (hRC : discBd R = graphDrawingSubgraphU P.Γ C)
    {e : E} {u v : V} (he : N.G.IsLink e u v) (huv : u ≠ v) (heC : e ∉ E(C))
    (hint : vertexPt P.Γ u ∈ interior R) (hu₀ : u ∉ S.Ω.bar) (hv₀ : v ∉ S.Ω.bar) :
    ∃ U O, IsPlanarTruncation S U O ∧ U.HasLinearDecompositionOfDepthLE 79 ∧
      ¬ U.IsRuralSociety ∧ C ≤ U.G ∧
      (∀ w ∈ U.Ω.bar \ S.Ω.bar, O.G.Inc e w) ∧
      ¬ ∃ D : Set EuclideanPlane, IsClosedDisc D ∧ graphDrawingSubgraphU P.Γ C ⊆ D ∧
        ∀ w ∈ U.Ω.bar ∩ V(N.G), graphDrawingVertexSet P.Γ w ⊆ frontier D := by
  have heS := he.mono htr.2.1
  obtain ⟨S₁, hG₁, hbar₁, hres₁, hc₁⟩ :=
    S.exists_extension ha hb hab heS.left_mem hu₀ habgap
  have hu₁ : u ∈ S₁.Ω.bar := hbar₁ ▸ Or.inr rfl
  have hb₁ := hres₁.bar_subset hb
  have hv₁ : v ∉ S₁.Ω.bar := by simp [hbar₁, hv₀, huv.symm]
  have hub := (S₁.Ω.isClockwise3_iff.mp hc₁).2.2.1
  have hg₁ := (extension_subgaps ha hb habgap hbar₁ hres₁ hc₁).2
  obtain ⟨S₂, _, hbar₂, hres₂, hc₂⟩ :=
    S₁.exists_extension hu₁ hb₁ hub (hG₁.symm ▸ heS.right_mem) hv₁ hg₁
  let Ω := S₂.Ω
  have hΩ : Ω.bar = S.Ω.bar ∪ {u, v} := by
    rw [show Ω.bar = S₂.Ω.bar from rfl, hbar₂, hbar₁, union_assoc]
    ext w
    simp [or_left_comm]
  have hgap := (extension_subgaps hu₁ hb₁ hg₁ hbar₂ hres₂ hc₂).1
  have houter : S.Ω.bar ⊆ Ω.bar := hres₁.bar_subset.trans hres₂.bar_subset
  have hu : u ∈ Ω.bar := hΩ ▸ Or.inr (mem_insert _ _)
  have hv : v ∈ Ω.bar := hΩ ▸ Or.inr (mem_insert_of_mem _ rfl)
  have hbar : Ω.bar ⊆ V(S.G) := hΩ ▸ union_subset S.bar_subset (pair_subset heS.left_mem heS.right_mem)
  let U₀ := S.deleteEdge e
  let U : Society V E := {U₀ with Ω := Ω, bar_subset := hbar}
  let H := (S.G.induce Ω.bar).restrict {e}
  have hH : H ≤ S.G := restrict_le.trans (induce_le hbar)
  have heH : H.IsLink e u v := ⟨mem_singleton e, heS, hu, hv⟩
  have hE : E(H) = {e} := inter_subset_right.antisymm (singleton_subset_iff.mpr heH.edge_mem)
  let O₀ : Neighborhood V E := ⟨H, Ω, Ω, Ω.finite_bar, S.finite_E.subset hH.edgeSet_mono,
    Subset.rfl, Subset.rfl⟩
  let O : Neighborhood V E := {O₀ with Ω := S.Ω, bar_subset := houter}
  have hO : O₀.IsRural := (edgelessCuff_rural (E := E) Ω).add_boundary_edge rfl rfl
    (noEdge_le_iff.mpr Subset.rfl) rfl (by
      change E(H) = insert e E(Graph.noEdge Ω.bar E)
      rw [edgeSet_noEdge, hE]
      ext f
      simp) (notMem_empty e) heH hu hv huv hgap
  have hOr : O.IsRural := hO.restrict_outer rfl rfl houter fun _ _ _ h =>
    (hres₂.isClockwise3_iff.mp (hres₁.isClockwise3_iff.mp h).2.2.2).2.2.2
  have hsep : S.IsComposition U O := by
    refine ⟨⟨⟨restrict_le, hH, union_eq_left.mpr hbar, ?_, ?_⟩, houter⟩, rfl, rfl,
      (inter_eq_right.mpr hbar).symm⟩
    · change E(S.G.restrict (E(S.G) \ {e})) ∪ E(H) = E(S.G)
      rw [edgeSet_restrict, inter_eq_right.mpr sdiff_subset, hE]
      exact sdiff_union_of_subset (singleton_subset_iff.mpr heS.edge_mem)
    · change Disjoint (E(S.G.restrict (E(S.G) \ {e}))) E(H)
      rw [edgeSet_restrict, inter_eq_right.mpr sdiff_subset, hE]
      exact disjoint_sdiff_left
  have htr' := isPlanarTruncation_of_composition hsep hOr
  have hnr : ¬ U.IsRuralSociety := fun h => hS (Paper2.ExtLinkages.rural_of_rural_core
    (fun k hk => hconn k (by omega)) hsep hOr h)
  have hCu : C ≤ U.G := by
    have hCS := hC.1.trans htr.2.1
    refine (Compatible.of_le_le hCS (show U.G ≤ S.G from restrict_le)).le_iff.mpr
      ⟨hCS.vertexSet_mono, ?_⟩
    change E(C) ⊆ E(S.G.restrict (E(S.G) \ {e}))
    rw [edgeSet_restrict, inter_eq_right.mpr sdiff_subset]
    exact fun f hf => ⟨hCS.edgeSet_mono hf, fun h => heC (mem_singleton_iff.mp h ▸ hf)⟩
  have hcard : Ω.bar.ncard ≤ 159 := by
    rw [hΩ]
    refine (ncard_union_le _ _).trans ?_
    rw [ncard_pair huv]
    omega
  have hdepth : U.HasLinearDecompositionOfDepthLE 79 := by
    apply U.theorem_8_1_proof (Or.inl ⟨u, hu⟩)
    intro F hF
    have := twice_transaction_card_le_boundary hF
    change 2 * F.ncard ≤ Ω.bar.ncard at this
    omega
  refine ⟨U, O, htr', hdepth, hnr, hCu, ?_, ?_⟩
  · intro w hw
    rcases (hΩ ▸ hw.1 : w ∈ S.Ω.bar ∪ {u, v}).resolve_left hw.2 with rfl | rfl
    · exact heH.inc_left
    · exact heH.inc_right
  · rintro ⟨D, hD, hdraw, hfeet⟩
    have hRD : R ⊆ D := subset_of_discBd_subset hD hR (hRC ▸ hdraw)
    have hpt : vertexPt P.Γ u ∈ graphDrawingVertexSet P.Γ u := (mem_vertexSet_iff P.Γ he.left_mem).mpr rfl
    have hb := hfeet u ⟨hu, he.left_mem⟩ hpt
    rw [hD.isCompact.isClosed.frontier_eq] at hb
    exact hb.2 (interior_mono hRD hint)

/-- A higher ring's boundary can miss the interior of an outside cap
while agreeing with the old cut along the cap's exterior bank. This
example uses closed rectangles in real coordinates. -/
theorem outside_cap_can_meet_higher_ring_on_old_bank :
    ∃ (K L R T : Set (ℝ × ℝ)), IsClosedDisc K ∧ IsClosedDisc L ∧
      IsClosedDisc (K ∪ L) ∧ IsClosedDisc R ∧ IsClosedDisc T ∧
      R ⊆ interior T ∧ K ∪ L ⊆ T ∧ interior L ⊆ Rᶜ ∧
      K ∩ L ⊆ frontier R ∧ Disjoint (interior L) (frontier T) ∧
      ∃ z ∈ (frontier (K ∪ L) ∩ frontier T) ∩ L,
        ∃ O, IsOpen O ∧ z ∈ O ∧ O ∩ (K ∪ L) = O ∩ T := by
  let K : Set (ℝ × ℝ) := Icc (-1) 0 ×ˢ Icc (-1) 1
  let L : Set (ℝ × ℝ) := Icc 0 2 ×ˢ Icc (-1) 1
  let D : Set (ℝ × ℝ) := Icc (-1) 2 ×ˢ Icc (-1) 1
  let R : Set (ℝ × ℝ) := Icc (-2) 0 ×ˢ Icc (-2) 2
  let T : Set (ℝ × ℝ) := Icc (-3) 2 ×ˢ Icc (-3) 3
  have hD : K ∪ L = D := by
    ext z
    change ((-1 ≤ z.1 ∧ z.1 ≤ 0) ∧ (-1 ≤ z.2 ∧ z.2 ≤ 1) ∨
      (0 ≤ z.1 ∧ z.1 ≤ 2) ∧ (-1 ≤ z.2 ∧ z.2 ≤ 1)) ↔
      (-1 ≤ z.1 ∧ z.1 ≤ 2) ∧ (-1 ≤ z.2 ∧ z.2 ≤ 1)
    constructor
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨⟨hx.1, by linarith [hx.2]⟩, hy⟩
      · exact ⟨⟨by linarith [hx.1], hx.2⟩, hy⟩
    · rintro ⟨hx, hy⟩
      by_cases h : z.1 ≤ 0
      · exact Or.inl ⟨⟨hx.1, h⟩, hy⟩
      · exact Or.inr ⟨⟨le_of_not_ge h, hx.2⟩, hy⟩
  have rect_disc (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
      IsClosedDisc (Icc a b ×ˢ Icc c d) := GM16.isClosedDisc_real_rectangle hab hcd
  have hTc : IsClosed T := isClosed_Icc.prod isClosed_Icc
  have hDc : IsClosed D := isClosed_Icc.prod isClosed_Icc
  have hRc : IsClosed R := isClosed_Icc.prod isClosed_Icc
  have hTi : interior T = Ioo (-3 : ℝ) 2 ×ˢ Ioo (-3 : ℝ) 3 := by
    dsimp only [T]
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hDi : interior D = Ioo (-1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1 := by
    dsimp only [D]
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hLi : interior L = Ioo (0 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1 := by
    dsimp only [L]
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hRi : interior R = Ioo (-2 : ℝ) 0 ×ˢ Ioo (-2 : ℝ) 2 := by
    dsimp only [R]
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  refine ⟨K, L, R, T, rect_disc _ _ _ _ (by norm_num) (by norm_num),
    rect_disc _ _ _ _ (by norm_num) (by norm_num),
    hD.symm ▸ rect_disc _ _ _ _ (by norm_num) (by norm_num),
    rect_disc _ _ _ _ (by norm_num) (by norm_num), rect_disc _ _ _ _ (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTi]
    rintro z ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  · rw [hD]
    rintro z ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], hx.2⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  · rw [hLi]
    exact fun z hz h => hz.1.1.not_ge h.1.2
  · rw [hRc.frontier_eq, hRi]
    rintro z ⟨⟨hxK, hyK⟩, ⟨hxL, _⟩⟩
    exact ⟨⟨⟨by linarith [hxK.1], hxK.2⟩, ⟨by linarith [hyK.1], by linarith [hyK.2]⟩⟩,
      fun h => h.1.2.not_ge hxL.1⟩
  · rw [hLi, hTc.frontier_eq, hTi, Set.disjoint_left]
    rintro z ⟨hx, hy⟩ ⟨_, hz⟩
    exact hz ⟨⟨by linarith [hx.1], hx.2⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  · rw [hD]
    let p : ℝ × ℝ := (2, 0)
    let O : Set (ℝ × ℝ) := Ioi 1 ×ˢ Ioo (-1) 1
    have hpD : p ∈ frontier D := by
      rw [hDc.frontier_eq, hDi]
      exact ⟨by norm_num [p, D], fun h => (lt_irrefl _ h.1.2)⟩
    have hpT : p ∈ frontier T := by
      rw [hTc.frontier_eq, hTi]
      exact ⟨by norm_num [p, T], fun h => (lt_irrefl _ h.1.2)⟩
    refine ⟨p, ⟨⟨hpD, hpT⟩, by norm_num [p, L]⟩, O, isOpen_Ioi.prod isOpen_Ioo,
      by norm_num [p, O], ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hx, hy⟩
      exact ⟨hz, ⟨by linarith [hx.1], hx.2⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    · rintro ⟨hz, hx, _⟩
      have hz₁ : 1 < z.1 := hz.1
      exact ⟨hz, ⟨by linarith, hx.2⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩

/-- The pointwise traverser budget does not control the literal
intersections of the bags of the same arc assignment. -/
theorem gap_budget_79_does_not_bound_bag_intersections :
    ∃ a : BoundaryArcs (Fin 4 × Fin 26) 3,
      (∀ j, (a.traversers univ j).ncard = 78) ∧
      ∀ j, {v | j ∈ a.slots v ∧ j + 1 ∈ a.slots v}.ncard = 104 := by
  let a : BoundaryArcs (Fin 4 × Fin 26) 3 := ⟨fun v => v.1 + 1, Prod.fst⟩
  have hgap (i j : Fin 4) : i ∈ arcGaps (j + 1) j ↔ i ≠ j := by
    fin_cases i <;> fin_cases j <;> simp [arcGaps, Fin.le_def, Fin.lt_def]
  have hslot (i j : Fin 4) : i ∈ arcSlots (j + 1) j := by
    fin_cases i <;> fin_cases j <;> simp [arcSlots, Fin.le_def]
  refine ⟨a, ?_, ?_⟩
  · intro j
    have he : a.traversers univ j = ({j} : Set (Fin 4))ᶜ ×ˢ (univ : Set (Fin 26)) := by
      ext v
      exact ⟨fun h => ⟨(hgap _ _).mp h.2 |>.symm, mem_univ _⟩,
        fun h => ⟨mem_univ _, (hgap _ _).mpr (fun he => h.1 he.symm)⟩⟩
    rw [he, ncard_prod, ncard_compl, ncard_singleton, ncard_univ, Nat.card_fin, Nat.card_fin]
  · intro j
    have he : {v | j ∈ a.slots v ∧ j + 1 ∈ a.slots v} = univ :=
      eq_univ_of_forall fun v => ⟨hslot _ _, hslot _ _⟩
    rw [he, ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]

end Paper2.ExtKNTW18Nest
