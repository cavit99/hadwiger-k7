module

public import Paper2.ExtKNTW18.Society
import GraphMinor.GM07.CuffLayers
import GraphMinor.GM08.Section8Defs
import GraphMinor.GM09.EarCompare
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.RuralClean
import GraphMinor.GM11.RadialChord

/-! The common-end case of KNTW Lemma 9.2. Adjoin the boundary arc to the
drawing of the two bumps. A circuit on the exterior region through that
arc supplies a bump outside the interiors of both discs cut off by the
original bumps. -/

@[expose] public section

open Set Graph Topology GraphMinor GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM11

private theorem exists_region_boundary_path
    {T : Type} [TopologicalSpace T] [T2Space T] [ConnectedSpace T]
    (hT : IsClosedSurface T) {G H : Drawing T} {e r s : Set T} {a b : T}
    (hGH : G.V = H.V) (hE : G.E = insert e H.E) (hab : a ≠ b)
    (he : G.toGraph.IsLink e a b) (hr : G.EdgeRegionIncident e r)
    (hs : G.EdgeRegionIncident e s) (hrs : r ≠ s) :
    ∃ P : Drawing T, P.IsPathBetween a b ∧ P.IsSubdrawing H ∧ P.U ⊆ closure r := by
  have heN : e ∈ (boundaryDrawing G {r}).E := mem_boundaryDrawing_E.mpr
    ⟨⟨r, rfl, hr⟩, s, ⟨hs.2.1, fun h => hrs (mem_singleton_iff.mp h).symm⟩, hs⟩
  obtain ⟨C, hC, hCN, heC⟩ := exists_circuit_N hT {r} e heN
  have hCG := hCN.trans (Drawing.span_isSubdrawing G _ _)
  have he' := (hCG.isLink_iff heC).mpr he
  obtain ⟨P, Q, hP, hQ, hPC, hQC, _, _, _, hPQ, hunion⟩ :=
    hC.exists_two_paths he'.2.1 he'.2.2.1 hab
  have result {L : Drawing T} (hL : L.IsPathBetween a b) (hLC : L.IsSubdrawing C)
      (hle : e ∉ L.E) : ∃ P : Drawing T, P.IsPathBetween a b ∧ P.IsSubdrawing H ∧ P.U ⊆ closure r := by
    have hLG := hLC.trans hCG
    refine ⟨L, hL, ⟨hGH ▸ hLG.1, fun f hf => ?_⟩, ?_⟩
    · exact (show f ∈ insert e H.E from hE ▸ hLG.2 hf).resolve_left (fun heq => hle (heq ▸ hf))
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (GM07.boundary_subset_regions hT ((hLC.trans hCN).U_subset hx))
      exact (mem_singleton_iff.mp hy) ▸ hxy
  by_cases hp : e ∈ P.E
  · exact result hQ hQC (Set.disjoint_left.mp hPQ hp)
  · exact result hP hPC hp

private theorem region_closure_at
    {T : Type} [TopologicalSpace T] [T2Space T] [ConnectedSpace T] (hT : IsClosedSurface T)
    {G : Drawing T} {Y : Set T} {f : T} (hY : Y ⊆ G.Uᶜ) (hf : f ∈ closure Y) :
    ∃ r ∈ G.R, (r ∩ Y).Nonempty ∧ f ∈ closure r := by
  let R := {r ∈ G.R | (r ∩ Y).Nonempty}
  have hR : R.Finite := (finite_R hT G).subset (sep_subset _ _)
  have hsub : Y ⊆ ⋃ r ∈ R, r := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := exists_region_of_notMem (hY hx)
    exact mem_iUnion₂.mpr ⟨r, ⟨hr, x, hxr, hx⟩, hxr⟩
  have hf' := closure_mono hsub hf
  rw [hR.closure_biUnion] at hf'
  obtain ⟨r, hr, hfr⟩ := mem_iUnion₂.mp hf'
  exact ⟨r, hr.1, hr.2, hfr⟩

private theorem outer_path_in_drawing
    {T : Type} [TopologicalSpace T] [T2Space T] [ConnectedSpace T]
    (hT : IsClosedSurface T) {H : Drawing T} {D A C₁ C₂ : Set T} {p q : T}
    (hD : IsClosedDisc D) (hA : IsLineWithEnds A p q) (hp : p ∈ H.V) (hq : q ∈ H.V)
    (hpq : p ≠ q) (hHA : H.U ∩ A ⊆ {p, q}) (hH : H.U ⊆ D) (hAb : A ⊆ discBd D)
    (hC₁ : IsClosedDisc C₁) (hC₂ : IsClosedDisc C₂) (hs₁ : C₁ ⊆ D) (hs₂ : C₂ ⊆ D)
    (hb₁ : A ⊆ discBd C₁) (hc₁ : discBd C₁ ⊆ H.U ∪ A) (hc₂ : discBd C₂ ⊆ H.U ∪ A) :
    ∃ L : Drawing T, L.IsPathBetween p q ∧ L.IsSubdrawing H ∧
      Disjoint L.U (discInt C₁ ∪ discInt C₂) := by
  have hlc : LocallyConnectedSpace T := IsClosedSurface.locallyConnectedSpace hT
  let N := lineDrawing hA hpq
  have hMeet : H.U ∩ N.U ⊆ H.V ∩ N.V := by
    intro x hx
    rcases hHA hx with rfl | rfl
    · exact ⟨hp, Or.inl rfl⟩
    · exact ⟨hq, Or.inr rfl⟩
  let G := H.glue N hMeet
  let e := A \ {p, q}
  have hGU : G.U = H.U ∪ A := rfl
  have hGV : G.V = H.V := union_eq_left.mpr (pair_subset hp hq)
  have hGE : G.E = insert e H.E := by
    rw [show G.E = H.E ∪ N.E from Drawing.glue_E hMeet, show N.E = {e} from lineDrawing_E hA hpq, union_singleton]
  have he : e ∈ G.E := hGE ▸ mem_insert e H.E
  have hlink : G.toGraph.IsLink e p q := by
    refine ⟨he, hGV.symm ▸ hp, hGV.symm ▸ hq, ?_⟩
    rw [show closure e = A from closure_sdiff_pair hA, hGV]
    apply subset_antisymm
    · exact fun x hx => hHA ⟨H.V_subset_U hx.2, hx.1⟩
    · rintro _ (rfl | rfl)
      · exact ⟨hA.left_mem, hp⟩
      · exact ⟨hA.right_mem, hq⟩
  obtain ⟨f, hf⟩ := he.1
  have hfH : f ∉ H.U := fun h => hf.2 (hHA ⟨h, hf.1⟩)
  have fExterior : f ∈ closure Dᶜ := by
    have hfr : f ∈ frontier D := (IsClosedDisc.frontier_eq_discBd hT hD).symm ▸ hAb hf.1
    rw [closure_compl]
    exact hfr.2
  have hExterior : Dᶜ ⊆ G.Uᶜ := by
    rw [hGU]
    exact compl_anti (union_subset hH (hAb.trans (Surface.discBd_subset _)))
  obtain ⟨r, hr, ⟨z, hzr, hzD⟩, hfr⟩ := region_closure_at hT hExterior fExterior
  have fInterior : f ∈ closure (discInt C₁ \ H.U) := by
    have hfc := hC₁.subset_closure_discInt (Surface.discBd_subset _ (hb₁ hf.1))
    rw [mem_closure_iff] at hfc ⊢
    intro O hO hfO
    obtain ⟨z, hz, hzi⟩ := hfc (O ∩ H.Uᶜ) (hO.inter H.isClosed_U.isOpen_compl) ⟨hfO, hfH⟩
    exact ⟨z, hz.1, hzi, hz.2⟩
  have hInterior : discInt C₁ \ H.U ⊆ G.Uᶜ := by
    rw [hGU]
    rintro w ⟨hw, hwn⟩ (hwH | hwA)
    · exact hwn hwH
    · exact hw.2 (hb₁ hwA)
  obtain ⟨s, hs, ⟨w, hws, hwC⟩, hfs⟩ := region_closure_at hT hInterior fInterior
  have out {C : Set T} (hC : IsClosedDisc C) (hsub : C ⊆ D) (hCb : discBd C ⊆ G.U) :
      r ⊆ Cᶜ := by
    have hd : Disjoint r (discBd C) := disjoint_left.mpr fun _ hx hy => region_subset hr hx (hCb hy)
    rcases hC.side (fun x => (hT.2.2 x).isManifoldPoint) (region_isPreconnected hr) hd with hi | ho
    · exact (hzD (hsub (hi hzr).1)).elim
    · exact fun _ hx hy => Set.disjoint_left.mp ho hx hy
  have hout₁ := out hC₁ hs₁ (hGU.symm ▸ hc₁)
  have hout₂ := out hC₂ hs₂ (hGU.symm ▸ hc₂)
  have hrs : r ≠ s := fun heq => hout₁ (heq.symm ▸ hws) hwC.1.1
  obtain ⟨P, hP, hPH, hPr⟩ := exists_region_boundary_path hT hGV hGE hpq hlink
    ⟨he, hr, f, hf, hfr⟩ ⟨he, hs, f, hf, hfs⟩ hrs
  refine ⟨P, hP, hPH, disjoint_left.mpr ?_⟩
  intro w hw hw'
  rcases hw' with hw₁ | hw₂
  · exact (closure_minimal (hout₁.trans (compl_anti (discInt_subset C₁))) (hC₁.isOpen_discInt fun x => (hT.2.2 x).isManifoldPoint).isClosed_compl
      (hPr hw)) hw₁
  · exact (closure_minimal (hout₂.trans (compl_anti (discInt_subset C₂))) (hC₂.isOpen_discInt fun x => (hT.2.2 x).isManifoldPoint).isClosed_compl
      (hPr hw)) hw₂

private theorem cap_of_chord
    {T : Type} [TopologicalSpace T] [T2Space T] {D A C : Set T} {p q : T}
    (hD : IsClosedDisc D) (hA : IsLineWithEnds A p q) (hC : IsLineWithEnds C p q)
    (hAb : A ⊆ discBd D) (hCD : C ⊆ D) (hCb : C ∩ discBd D = {p, q}) :
    ∃ E ⊆ D, IsClosedDisc E ∧ discBd E = A ∪ C ∧
      ∀ X ⊆ D, IsPreconnected X → Disjoint X C → (X ∩ A).Nonempty → X ⊆ E := by
  have hAC : A ∩ C ⊆ {p, q} := fun _ h => hCb ▸ (⟨h.2, hAb h.1⟩ : _ ∈ C ∩ discBd D)
  obtain ⟨E, ⟨hED, hE, hEb, _⟩, _⟩ :=
    disc_oArc D (A ∪ C) hD (union_subset (hAb.trans (Surface.discBd_subset _)) hCD)
      (GM11.isOArc_union hA hC hAC)
  refine ⟨E, hED, hE, hEb, ?_⟩
  have hbd : discBd E ∩ discBd D = A := by
    rw [hEb, union_inter_distrib_right, inter_eq_left.mpr hAb, hCb, union_eq_left.mpr]
    exact pair_subset hA.left_mem hA.right_mem
  obtain ⟨_, _, hOpp⟩ := disc_difference E D A p q hE hD hED hA hbd
  have hOC : closure (D \ E) ∩ E ⊆ C := by
    rw [hOpp, hEb]
    rintro w ⟨(hw | hw), hn⟩
    · have h : w ∈ ({p, q} : Set T) := by by_contra h; exact hn ⟨hw, h⟩
      rcases h with rfl | rfl
      · exact hC.left_mem
      · exact hC.right_mem
    · exact hw
  intro X hX hpre hdis hXA w hw
  by_contra hwE
  have hsub : X ⊆ closure (D \ E) ∪ E := fun z hz =>
    by
      by_cases he : z ∈ E
      · exact Or.inr he
      · exact Or.inl (subset_closure ⟨hX hz, he⟩)
  obtain ⟨z, hzX, hzA⟩ := hXA
  rw [isPreconnected_closed_iff] at hpre
  obtain ⟨a, haX, haO, haE⟩ := hpre _ _ isClosed_closure hE.isCompact.isClosed hsub
    ⟨w, hw, subset_closure ⟨hX hw, hwE⟩⟩ ⟨z, hzX, Surface.discBd_subset _ (hEb ▸ Or.inl hzA)⟩
  exact disjoint_left.mp hdis haX (hOC ⟨haO, haE⟩)

private theorem pull_path_of_subdrawing {V E T : Type} [TopologicalSpace T] [T2Space T]
    {G : Graph V E} (Γ : GraphDrawing G T) {P : Drawing T} {a b : V(G)}
    (hP : P.IsPathBetween (Γ.iso.vertexEquiv a).1 (Γ.iso.vertexEquiv b).1)
    (hPG : P.IsSubdrawing Γ.drawing) (hab : a ≠ b) :
    ∃ L, IsGraphPathWithEnds G L a.1 b.1 ∧
      ∀ v : V(G), v.1 ∈ V(L) → (Γ.iso.vertexEquiv v).1 ∈ P.V := by
  classical
  let fv (w : T) := if hw : w ∈ P.V then (Γ.iso.vertexEquiv.symm ⟨w, hPG.1 hw⟩).1 else a.1
  obtain ⟨W, _, hVW, hEW⟩ := hP
  have haP : (Γ.iso.vertexEquiv a).1 ∈ P.V := hVW ▸ W.start_mem_support
  have hbP : (Γ.iso.vertexEquiv b).1 ∈ P.V := hVW ▸ W.end_mem_support
  have hE : P.E.Nonempty := by
    have helper {u v : T} (W : GraphWalk P.toGraph u v) (hne : u ≠ v) : P.E.Nonempty := by
      cases W with
      | nil => exact (hne rfl).elim
      | cons hw _ => exact ⟨_, hw.1⟩
    exact helper W (fun h => hab (Γ.iso.vertexEquiv.injective (Subtype.ext h)))
  let fe (e : Set T) := if he : e ∈ P.E then (Γ.iso.edgeEquiv.symm ⟨e, hPG.2 he⟩).1 else
    (Γ.iso.edgeEquiv.symm ⟨hE.choose, hPG.2 hE.choose_spec⟩).1
  have hv (v : T) (hv : v ∈ P.V) : fv v ∈ V(G) := by
    simp only [fv, dite_eq_left hv]
    exact (Γ.iso.vertexEquiv.symm ⟨v, hPG.1 hv⟩).2
  have hl {e u v} (h : P.toGraph.IsLink e u v) : G.IsLink (fe e) (fv u) (fv v) := by
    rw [show fe e = (Γ.iso.edgeEquiv.symm ⟨e, hPG.2 h.1⟩).1 from dite_eq_left h.1,
      show fv u = (Γ.iso.vertexEquiv.symm ⟨u, hPG.1 h.2.1⟩).1 from dite_eq_left h.2.1,
      show fv v = (Γ.iso.vertexEquiv.symm ⟨v, hPG.1 h.2.2.1⟩).1 from dite_eq_left h.2.2.1]
    apply (Γ.iso.isLink_iff (Γ.iso.edgeEquiv.symm ⟨e, hPG.2 h.1⟩)
      (Γ.iso.vertexEquiv.symm ⟨u, hPG.1 h.2.1⟩)
      (Γ.iso.vertexEquiv.symm ⟨v, hPG.1 h.2.2.1⟩)).mpr
    simpa only [Equiv.apply_symm_apply] using (hPG.isLink_iff h.1).mp h
  let Q := GraphMinor.GM08.mapGraphWalk fv fe hv hl W
  obtain ⟨L, hL, hvL, _⟩ := exists_isGraphPathWithEnds_of_walk Q
  have end_eq (v : V(G)) (hv : (Γ.iso.vertexEquiv v).1 ∈ P.V) : fv (Γ.iso.vertexEquiv v).1 = v.1 := by
    dsimp only [fv]
    rw [dite_eq_left hv]
    exact congrArg Subtype.val (Γ.iso.vertexEquiv.symm_apply_apply v)
  have hx := end_eq a haP
  have hy := end_eq b hbP
  refine ⟨L, hx ▸ hy ▸ hL, fun v hh => ?_⟩
  have hq := hvL hh
  change v.1 ∈ Q.support at hq
  have hsup : Q.support = W.support.map fv := GraphMinor.GM08.mapGraphWalk_support fv fe hv hl W
  obtain ⟨z, hz, hf⟩ := List.mem_map.mp (hsup ▸ hq)
  have hzP : z ∈ P.V := hVW ▸ hz
  have heq : v = Γ.iso.vertexEquiv.symm ⟨z, hPG.1 hzP⟩ := Subtype.ext (by
    simpa only [fv, dite_eq_left hzP] using hf.symm)
  simpa [heq] using hzP

namespace Paper2.ExtKNTW18

/-- Two bumps with common ends in a rural society have an exterior bump
in their union. A path from their open boundary interval that avoids either
original bump cannot reach the exterior bump at an interior vertex. -/
theorem exists_rural_outer_bump {V E : Type} {S : Society V E} (hS : S.IsRuralSociety)
    {J K : Graph V E} {a b : V} (hJ : IsBump S J a b) (hK : IsBump S K a b) :
    ∃ L, IsBump S L a b ∧ L ≤ subgraphUnion S.G J K ∧
      ∀ {A : Graph V E} {s t : V}, IsGraphPathWithEnds S.G A s t → s ∈ S.Ω.interval a b →
        t ∉ S.Ω.bar →
        (Disjoint V(A) V(J) ∨ Disjoint V(A) V(K)) → t ∉ V(L) := by
  classical
  obtain ⟨Ω₀, hΩ₀, _, hN⟩ := hS
  obtain ⟨D, hclean, _, _⟩ := Neighborhood.IsRural.exists_clean hN
  let Γ := D.Γ
  let ν := vertexPt Γ
  let Δ := D.Δ
  have hΔ : IsClosedDisc Δ := D.isClosedDisc_Δ
  have hΓ : Γ.drawing.U ⊆ Δ := D.U_subset.trans sdiff_subset
  obtain ⟨φ, _, hφ⟩ := D.agrees_Δ
  change DrawingAgreesWithOArcHomeo Γ S.Ω (subBd Δ) φ at hφ
  have hp {v : V} (hv : v ∈ V(S.G)) : ν v ∈ graphDrawingVertexSet Γ v := by
    rw [vertexSet_eq_vertexPt Γ hv]
    exact rfl
  have hab := hJ.1.2.1
  have haG := hJ.1.1.le.vertexSet_mono hJ.1.1.left_mem
  have hbG := hJ.1.1.le.vertexSet_mono hJ.1.1.right_mem
  have hab' : ν a ≠ ν b := fun h => hab (vertexPt_injOn Γ haG hbG h)
  let za := φ.symm ⟨ν a, hφ.1 a hJ.1.2.2.1 (hp haG)⟩
  let zb := φ.symm ⟨ν b, hφ.1 b hJ.1.2.2.2 (hp hbG)⟩
  have hza : (φ za).1 = ν a := congrArg Subtype.val (φ.apply_symm_apply _)
  have hzb : (φ zb).1 = ν b := congrArg Subtype.val (φ.apply_symm_apply _)
  have hzne : za ≠ zb := fun h => hab' (hza.symm.trans (h ▸ hzb))
  let A := range (fun t : unitInterval => (φ (Circle.path za zb t)).1)
  have hArc : IsLineWithEnds A (ν a) (ν b) := by
    have hline := GM11.isLine_range
      ((continuous_subtype_val.comp φ.continuous).comp (Circle.path za zb).continuous)
      (Subtype.val_injective.comp (φ.injective.comp (Circle.path_injective_of_ne hzne)))
    simpa only [A, Function.comp_def, Path.source, Path.target, hza, hzb] using hline
  have hAb : A ⊆ discBd Δ := by
    rw [← subBd_eq_discBd_plane hΔ]
    rintro w ⟨t, rfl⟩
    exact (φ (Circle.path za zb t)).2
  have hfoot {s : V} (hs : s ∈ S.Ω.interval a b) : ν s ∈ A := by
    have hsV := S.bar_subset hs.1.1
    let zs := φ.symm ⟨ν s, hφ.1 s hs.1.1 (hp hsV)⟩
    have hzs : (φ zs).1 = ν s := congrArg Subtype.val (φ.apply_symm_apply _)
    have hzns : za ≠ zs := fun h => hs.1.2 (Or.inl ((vertexPt_injOn Γ haG hsV)
      (hza.symm.trans (h ▸ hzs))).symm)
    have hangle := angleDiff_lt_of_isClockwise3 hφ hs.2
      (hza.symm ▸ hp haG) (hzs.symm ▸ hp hsV) (hzb.symm ▸ hp hbG)
    obtain ⟨t, _, ht⟩ := (mem_circleOpenArc_iff_angleDiff hzne).mpr ⟨Circle.angleDiff_pos hzns, hangle⟩
    exact ⟨t, (congrArg (fun z => (φ z).1) ht).trans hzs⟩
  have bd {H : Graph V E} (hH : H ≤ S.G) {X : Set V}
      (hX : V(H) ∩ S.Ω.bar ⊆ X) :
      graphDrawingSubgraphU Γ H ∩ discBd Δ ⊆ ν '' X := by
    rintro s ⟨hsH, hsb⟩
    have hsg : s ∈ Γ.drawing.U ∩ subBd Δ :=
      ⟨graphDrawingSubgraphU_subset_U Γ H hsH, (subBd_eq_discBd_plane hΔ).symm ▸ hsb⟩
    have hclean' : Γ.drawing.U ∩ subBd Δ = ⋃ v ∈ S.Ω.bar, graphDrawingVertexSet Γ v := hclean
    rw [hclean'] at hsg
    obtain ⟨v, hv, hsv⟩ := mem_iUnion₂.mp hsg
    have hsV : s ∈ Γ.drawing.V := by
      rw [vertexSet_eq_vertexPt Γ (S.bar_subset hv)] at hsv
      exact hsv.symm ▸ vertexPt_mem_V Γ (S.bar_subset hv)
    obtain ⟨w, hw, hsw⟩ := graphDrawingSubgraphU_inter_V Γ hH hsH hsV
    have hvw := graphDrawingVertexSet_inj Γ hsw hsv
    subst w
    rw [vertexSet_eq_vertexPt Γ (S.bar_subset hv)] at hsv
    exact ⟨v, hX ⟨hw, hv⟩, hsv.symm⟩
  let U (H : Graph V E) := graphDrawingSubgraphU Γ H
  have chord {B : Graph V E} (hB : IsBump S B a b) :
      IsLineWithEnds (U B) (ν a) (ν b) ∧ U B ∩ discBd Δ = {ν a, ν b} := by
    have hline := (isLineWithEnds_graphDrawingSubgraphU Γ hB.1.1 hab).1
    rw [vertexEquiv_eq_vertexPt, vertexEquiv_eq_vertexPt] at hline
    refine ⟨hline, subset_antisymm ?_ ?_⟩
    · simpa only [image_pair] using bd hB.1.1.le hB.2
    · rintro w (rfl | rfl)
      · exact ⟨hline.left_mem, hAb hArc.left_mem⟩
      · exact ⟨hline.right_mem, hAb hArc.right_mem⟩
  have u_le (B : Graph V E) : U B ⊆ Δ := (graphDrawingSubgraphU_subset_U Γ B).trans hΓ
  obtain ⟨CJ, hCJsub, hCJ, hCJbd, hCJarm⟩ :=
    cap_of_chord hΔ hArc (chord hJ).1 hAb (u_le J) (chord hJ).2
  obtain ⟨CK, hCKsub, hCK, hCKbd, hCKarm⟩ :=
    cap_of_chord hΔ hArc (chord hK).1 hAb (u_le K) (chord hK).2
  let H := subgraphUnion S.G J K
  have hH : H ≤ S.G := subgraphUnion_le hJ.1.1.le hK.1.1.le
  have hHU : U H = U J ∪ U K := graphDrawingSubgraphU_subgraphUnion Γ hJ.1.1.le hK.1.1.le
  obtain ⟨ΓH, hΓH, _, _, hΓHv, _, _, _⟩ := GraphDrawing.ofSubgraph Γ hH
  have hΓH' : ΓH.drawing.U = U H := hΓH
  let T := OnePoint EuclideanPlane
  let i : EuclideanPlane → T := (↑)
  have hTi : IsOpenEmbedding i := OnePoint.isOpenEmbedding_coe
  have hT : IsClosedSurface T := (GM11.IsSphere.isClosedSurface ⟨Homeomorph.refl _⟩).1
  have hiH : ∀ v : V(H), (ΓH.iso.vertexEquiv v).1 = ν v.1 := fun v =>
    (hΓHv v).trans (vertexEquiv_eq_vertexPt Γ _)
  have hcpt : IsCompact ΓH.drawing.U := hΔ.isCompact.of_isClosed_subset ΓH.drawing.isClosed_U
    (hΓH.symm ▸ u_le H)
  obtain ⟨ΓT, hΓT, _, hΓTv⟩ := GM09.GraphDrawing.transport ΓH hcpt hiH hTi.continuous
    hTi.injective.injOn
  let I := hTi.toOpenPartialHomeomorph
  have pushDisc {X : Set EuclideanPlane} (hX : IsClosedDisc X) :
      IsClosedDisc (i '' X) ∧ discBd (i '' X) = i '' discBd X := by
    apply hX.image hTi.continuous.continuousOn
      (I.continuousOn_invFun.mono (fun z hz => by simpa only [I, IsOpenEmbedding.toOpenPartialHomeomorph_target] using (image_subset_range i X hz)))
    exact fun x _ => I.left_inv (by simp [I, IsOpenEmbedding.toOpenPartialHomeomorph])
  have hJH : J ≤ H := le_subgraphUnion_left hJ.1.1.le hK.1.1.le
  have haH : a ∈ V(H) := hJH.vertexSet_mono hJ.1.1.left_mem
  have hbH : b ∈ V(H) := hJH.vertexSet_mono hJ.1.1.right_mem
  have hta : i (ν a) ∈ ΓT.drawing.V := (hΓTv ⟨a, haH⟩) ▸ (ΓT.iso.vertexEquiv ⟨a, haH⟩).2
  have htb : i (ν b) ∈ ΓT.drawing.V := (hΓTv ⟨b, hbH⟩) ▸ (ΓT.iso.vertexEquiv ⟨b, hbH⟩).2
  have hAint : ΓT.drawing.U ∩ i '' A ⊆ {i (ν a), i (ν b)} := by
    rw [hΓT, hΓH', ← image_inter hTi.injective, ← image_pair]
    apply image_mono
    rw [hHU, union_inter_distrib_right]
    exact union_subset (inter_subset_inter_right _ hAb |>.trans (chord hJ).2.subset)
      (inter_subset_inter_right _ hAb |>.trans (chord hK).2.subset)
  have hU₁ : discBd (i '' CJ) ⊆ ΓT.drawing.U ∪ i '' A := by
    rw [(pushDisc hCJ).2, hCJbd, hΓT, hΓH', hHU, image_union, image_union]
    exact union_subset subset_union_right (subset_union_left.trans subset_union_left)
  have hU₂ : discBd (i '' CK) ⊆ ΓT.drawing.U ∪ i '' A := by
    rw [(pushDisc hCK).2, hCKbd, hΓT, hΓH', hHU, image_union, image_union]
    exact union_subset subset_union_right (subset_union_right.trans subset_union_left)
  obtain ⟨P, hP, hPH, hPout⟩ := outer_path_in_drawing hT (pushDisc hΔ).1
    (hArc.map_of_embedding hTi.isEmbedding)
    hta htb (hTi.injective.ne hab') hAint (by rw [hΓT, hΓH']; exact image_mono (u_le H))
    (by rw [(pushDisc hΔ).2]; exact image_mono hAb)
    (pushDisc hCJ).1 (pushDisc hCK).1 (image_mono hCJsub) (image_mono hCKsub)
    (by rw [(pushDisc hCJ).2, hCJbd]; exact image_mono subset_union_left) hU₁ hU₂
  obtain ⟨L, hL, hLP⟩ := pull_path_of_subdrawing ΓT (a := ⟨a, haH⟩) (b := ⟨b, hbH⟩) (by rwa [hΓTv, hΓTv])
    hPH (fun h => hab (congrArg Subtype.val h))
  refine ⟨L, ⟨⟨hL.mono hH, hab, hJ.1.2.2.1, hJ.1.2.2.2⟩, ?_⟩, hL.le, ?_⟩
  · rintro w ⟨hwL, hw⟩
    have hwH := hL.le.vertexSet_mono hwL
    have hiw := ΓT.drawing.V_subset_U (hΓTv ⟨w, hwH⟩ ▸ (ΓT.iso.vertexEquiv ⟨w, hwH⟩).2)
    rw [hΓT, hΓH'] at hiw
    obtain ⟨z, hz, he⟩ := hiw
    have hwU : ν w ∈ U H := hTi.injective he ▸ hz
    have hwbd : ν w ∈ discBd Δ := (subBd_eq_discBd_plane hΔ) ▸ hφ.1 w hw (hp (hH.vertexSet_mono hwH))
    have hpair : ν w ∈ ({ν a, ν b} : Set EuclideanPlane) := by
      have h : ν w ∈ U H ∩ discBd Δ := ⟨hwU, hwbd⟩
      rw [hHU, union_inter_distrib_right, (chord hJ).2, (chord hK).2, union_self] at h
      exact h
    exact hpair.elim (fun he => Or.inl (vertexPt_injOn Γ (S.bar_subset hw) haG he))
      (fun he => Or.inr (vertexPt_injOn Γ (S.bar_subset hw) hbG he))
  · intro B s t hB hs ht hdis htL
    have htP := P.V_subset_U (hΓTv ⟨t, hL.le.vertexSet_mono htL⟩ ▸
      hLP ⟨t, hL.le.vertexSet_mono htL⟩ htL)
    have htB : ν t ∈ U B := graphDrawingVertexSet_subset_subgraphU_of_mem Γ hB.right_mem
      (hp (hB.le.vertexSet_mono hB.right_mem))
    have hsB : ν s ∈ U B := graphDrawingVertexSet_subset_subgraphU_of_mem Γ hB.left_mem
      (hp (hB.le.vertexSet_mono hB.left_mem))
    have htA : ν t ∉ A := by
      intro h
      have hb : ν t ∈ subBd Δ := (subBd_eq_discBd_plane hΔ).symm ▸ hAb h
      have hh : graphDrawingVertexSet Γ t ⊆ subBd Δ := by
        rwa [vertexSet_eq_vertexPt Γ (hB.le.vertexSet_mono hB.right_mem), singleton_subset_iff]
      exact ht ((D.mem_bd_Δ_iff t (hB.le.vertexSet_mono hB.right_mem)).mp hh)
    have core {I C : Set EuclideanPlane} (hC : IsClosedDisc C) (hCb : discBd C = A ∪ I)
        (hI : Disjoint (U B) I)
        (hcap : ∀ X ⊆ Δ, IsPreconnected X → Disjoint X I → (X ∩ A).Nonempty → X ⊆ C) :
        i (ν t) ∈ discInt (i '' C) := by
      have htC := hcap _ (u_le B) (isPreconnected_graphDrawingSubgraphU Γ hB) hI
        ⟨ν s, hsB, hfoot hs⟩ htB
      refine ⟨⟨_, htC, rfl⟩, ?_⟩
      rw [(pushDisc hC).2, hCb, image_union]
      rintro (h | h)
      · obtain ⟨z, hz, he⟩ := h
        exact htA (hTi.injective he ▸ hz)
      · obtain ⟨z, hz, he⟩ := h
        exact disjoint_left.mp hI htB (hTi.injective he ▸ hz)
    rcases hdis with hdis | hdis
    · exact disjoint_left.mp hPout htP (Or.inl (core hCJ hCJbd
        (disjoint_subgraphU_of_disjoint_vertexSet Γ hB.le hJ.1.1.le hdis) hCJarm))
    · exact disjoint_left.mp hPout htP (Or.inr (core hCK hCKbd
        (disjoint_subgraphU_of_disjoint_vertexSet Γ hB.le hK.1.1.le hdis) hCKarm))

end Paper2.ExtKNTW18
