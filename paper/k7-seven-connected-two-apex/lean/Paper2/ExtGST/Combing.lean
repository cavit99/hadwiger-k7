module

public import Paper2.ExtGST.PaddedEdges
public import Paper2.ExtGST.DrawingClean
public import Paper2.ExtGST.HostGraph

@[expose] public section

namespace Paper2.ExtGST

open Set Graph SimpleGraph GraphMinor Surface GM09 GM22 HighTangle

set_option maxHeartbeats 1000000 in
/-- Middle-five combing, with finite bounds supplied by GM XXII (4.1). -/
theorem gst2022_middleFive : Paper2.HighTangle.GST2022_middleFive := by
  intro k
  obtain ⟨h, hh, h41⟩ := GraphMinor.GM22.theorem_4_1_proof.{0, 0, 0} (2 * k)
  have hpos : 0 < h := hh
  refine ⟨2 * h + 13, 8 * h + 6, by omega, by omega, ?_⟩
  intro V _ G p q hp hq A X Y L hX _ hTerm
  classical
  let S := OnePoint EuclideanPlane
  let iV : S ↪ S ⊕ V := Function.Embedding.inl
  let iE : Set S ↪ Set S ⊕ Sym2 V := Function.Embedding.inl
  have hDraw : ∃ D : GraphDrawing (subgraphGraph A.compass) S,
      D.drawing.U = sph '' A.image A.compass ∧
      (∀ x : V(subgraphGraph A.compass), (D.iso.vertexEquiv x).val = sph (A.drawing.pt x.val)) ∧
      ∀ u v (h : (subgraphGraph A.compass).IsLink s(u, v) u v),
        closure (D.iso.edgeEquiv ⟨s(u, v), h.edge_mem⟩).val = sph '' A.drawing.line u v := by
    have hex := exists_sphericalCompass_with_edges A A.compass
    generalize he : A.compass ⊓ A.compass = C at hex
    have hC : C = A.compass := he.symm.trans (inf_idem _)
    rwa [hC] at hex
  obtain ⟨M, _, hPos, hArc⟩ := hDraw
  let D := M.drawing
  let f := extendLabels M.iso.vertexEquiv
  let g := extendLabels M.iso.edgeEquiv
  let P := sph '' forbiddenBelt A (by omega)
  let D₀ := drawingAvoiding D P
  let Γ := D.toEmbeddedGraph iV iE
  let Γ₀ := D₀.toEmbeddedGraph iV iE
  let Kₛ := exteriorLinkage A L
  let K := (subgraphGraph Kₛ).mapEmbed f g
  let H := graphUnion Γ K
  let H₀ := graphUnion Γ₀ K
  let W := (subgraphGraph L.carrier).mapEmbed f g
  let Z := X ∪ range L.finish
  have hΓ : (subgraphGraph A.compass).mapEmbed f g = Γ := mapEmbed_drawing_eq _ M
  have hHost : (subgraphGraph (A.compass ⊔ Kₛ)).mapEmbed f g = H := by
    rw [mapEmbed_subgraphGraph_sup, hΓ]
  have hW : W ≤ H := hHost ▸ mapEmbed_mono f g
    (subgraphGraph_mono (carrier_le_compass_sup_exteriorLinkage A L))
  have hΓ₀Γ : Γ₀ ≤ Γ := toEmbeddedGraph_mono iV iE (drawingAvoiding_isSubdrawing D P)
  have hΓH : Γ ≤ H := le_graphUnion_left Γ K
  have hKH : K ≤ H := hHost ▸ mapEmbed_mono f g (subgraphGraph_mono le_sup_right)
  have hComp : Γ.Compatible K := Compatible.of_le_le hΓH hKH
  have hComp₀ : Γ₀.Compatible K := Compatible.of_le_le (hΓ₀Γ.trans hΓH) hKH
  have hH₀H : H₀ ≤ H := by
    refine ⟨union_subset (hΓ₀Γ.trans hΓH).vertexSet_mono hKH.vertexSet_mono, ?_⟩
    intro e u v hl
    exact ((isLink_graphUnion_of_compatible hComp₀).1 hl).elim
      (fun hl' => (hΓ₀Γ.trans hΓH).isLink_mono hl') (fun hl' => hKH.isLink_mono hl')
  have hΓ₀H₀ : Γ₀ ≤ H₀ := le_graphUnion_left Γ₀ K
  have hKH₀ : K ≤ H₀ := le_graphUnion_right hComp₀
  have hLabel (v : V) (hv : v ∈ A.compass.verts) : f v = Sum.inl (sph (A.drawing.pt v)) :=
    (extendLabels_apply M.iso.vertexEquiv hv).trans (congrArg Sum.inl (hPos ⟨v, hv⟩))
  have hVmem {v : V} (hv : v ∈ A.compass.verts) : sph (A.drawing.pt v) ∈ D.V := by
    rw [← hPos ⟨v, hv⟩]
    exact (M.iso.vertexEquiv ⟨v, hv⟩).property
  have hEdge {u v : V} (ha : A.compass.Adj u v) :
      ∃ e ∈ D.E, g s(u, v) = Sum.inl e ∧ closure e = sph '' A.drawing.line u v := by
    have hl : (subgraphGraph A.compass).IsLink s(u, v) u v := subgraphGraph_isLink.2 ⟨rfl, ha⟩
    let e := M.iso.edgeEquiv ⟨s(u, v), hl.edge_mem⟩
    exact ⟨e.val, e.property, extendLabels_apply M.iso.edgeEquiv hl.edge_mem, hArc u v hl⟩
  have hDrawEdge {e : Set S} (he : e ∈ D.E) :
      ∃ u v, A.compass.Adj u v ∧ closure e = sph '' A.drawing.line u v := by
    let d := M.iso.edgeEquiv.symm ⟨e, he⟩
    obtain ⟨u, v, hl⟩ := (subgraphGraph A.compass).exists_isLink_of_mem_edgeSet d.property
    obtain ⟨heq, ha⟩ := subgraphGraph_isLink.1 hl
    have heq' : (⟨s(u, v), (heq ▸ hl).edge_mem⟩ : E(subgraphGraph A.compass)) = d :=
      Subtype.ext heq.symm
    have hc := hArc u v (heq ▸ hl)
    rw [heq', M.iso.edgeEquiv.apply_symm_apply] at hc
    exact ⟨u, v, ha, hc⟩
  have hKedges : Disjoint E(Γ) E(K) := by
    rw [← hΓ, edgeSet_mapEmbed, edgeSet_mapEmbed, edgeSet_subgraphGraph, edgeSet_subgraphGraph]
    exact disjoint_image_of_injective g.injective (exteriorLinkage_disjoint_edges A L).symm
  let rims :=
    A.drawing.cycleImage (A.ring ⟨0, by omega⟩).support.dropLast ∪
      A.drawing.cycleImage (A.ring ⟨p - 1, by omega⟩).support.dropLast
  have hRimPts : sph '' rims ⊆ sph '' A.image (persistentCompass A) := by
    apply Set.image_mono
    dsimp only [rims]
    rw [← ring_image_eq_cycleImage, ← ring_image_eq_cycleImage, persistentCompass, image_sup, image_iSup]
    refine union_subset ?_ ?_
    · exact fun _ hx => Or.inl (mem_iUnion.2
        ⟨⟨⟨0, by omega⟩, Or.inl (by change 0 < p / 2 - 2; omega)⟩, hx⟩)
    · exact fun _ hx => Or.inl (mem_iUnion.2
        ⟨⟨⟨p - 1, by omega⟩, Or.inr (by change p / 2 + 2 < p - 1; omega)⟩, hx⟩)
  have hRims : iV ⁻¹' (V(Γ) ∩ V(K)) ⊆ sph '' rims := by
    intro x hx
    obtain ⟨v, hv, hvx⟩ := hx.2
    have hvC : v ∈ A.compass.verts := by
      by_contra hn
      rw [extendLabels_apply_of_notMem M.iso.vertexEquiv hn] at hvx
      change Sum.inr v = (Sum.inl x : S ⊕ V) at hvx
      cases hvx
    have he := Sum.inl.inj ((hLabel v hvC).symm.trans hvx)
    refine ⟨A.drawing.pt v, ?_, he⟩
    have hContact := exteriorLinkage_contact A L ⟨hv, hvC⟩
    change A.drawing.pt v ∈ _ ∪ _
    rw [← ring_image_eq_cycleImage, ← ring_image_eq_cycleImage]
    exact hContact.elim (fun hc => Or.inl (Or.inl (mem_image_of_mem _ ⟨hc, hvC⟩)))
      (fun hc => Or.inr (Or.inl (mem_image_of_mem _ ⟨hc, hvC⟩)))
  have hDis : Disjoint (sph '' A.image (persistentCompass A)) P :=
    disjoint_image_of_injective isOpenEmbedding_sph.injective
      (persistentCompass_avoids_forbiddenBelt A (by omega))
  have hSkele : sph '' A.image (persistentCompass A) ⊆ D₀.U := by
    rintro _ ⟨x, hx, rfl⟩
    have hxOff := disjoint_left.1 hDis (mem_image_of_mem sph hx)
    rw [image_eq_gr] at hx
    rcases hx with ⟨v, hv, rfl⟩ | ⟨_, ⟨u, v, he, ha, rfl⟩, hx⟩
    · apply D₀.V_subset_U
      rw [drawingAvoiding_V]
      exact ⟨hVmem hv.2, hxOff⟩
    · obtain ⟨e, heD, _, hcl⟩ := hEdge ha
      have he₀ : e ∈ D₀.E := by
        rw [drawingAvoiding_E]
        change e ∈ D.E ∧ Disjoint (closure e) P
        rw [hcl]
        exact ⟨heD, hDis.mono_left (Set.image_mono fun y hy =>
          (image_eq_gr A _).symm ▸ Or.inr ⟨_, ⟨u, v, he, ha, rfl⟩, hy⟩)⟩
      exact D₀.closure_subset_U he₀ (hcl.symm ▸ mem_image_of_mem sph hx)
  have hVint : V(Γ₀) ∩ V(K) = V(Γ) ∩ V(K) := by
    refine subset_antisymm (inter_subset_inter_left _ hΓ₀Γ.vertexSet_mono) ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
    refine ⟨⟨x, ?_, rfl⟩, hxK⟩
    rw [drawingAvoiding_V]
    exact ⟨hx, disjoint_left.1 hDis (hRimPts (hRims ⟨⟨x, hx, rfl⟩, hxK⟩))⟩
  have hInter : subgraphInter H₀ Γ₀ K = subgraphInter H Γ K := by
    refine Graph.ext hVint fun e u v => ?_
    constructor
    · intro hl
      have he := hl.edge_mem
      rw [edgeSet_subgraphInter hΓ₀H₀ hKH₀] at he
      exact (disjoint_left.1 hKedges (hΓ₀Γ.edgeSet_mono he.1) he.2).elim
    · intro hl
      have he := hl.edge_mem
      rw [edgeSet_subgraphInter hΓH hKH] at he
      exact (disjoint_left.1 hKedges he.1 he.2).elim
  let T := insulatedSet D₀ (iV ⁻¹' (V(Γ₀) ∩ V(K))) h
  have hPad : sph '' paddedBelt A (by omega) ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    apply paddedBelt_isInsulated hpos A hp hq hSkele ?_ hx
    rw [hVint]
    exact hRims
  have hVar : IsVariant D₀ D T := by
    apply drawingAvoiding_variant D _ _
    · exact (Set.image_mono fun x hx => middleFive_subset_paddedBelt A (by omega) hx.1).trans hPad
    · intro e he hMeet
      obtain ⟨u, v, ha, hcl⟩ := hDrawEdge he
      rw [hcl] at hMeet ⊢
      obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, heq⟩ := hMeet
      have eq := isOpenEmbedding_sph.injective heq
      exact (Set.image_mono (line_subset_paddedBelt A (by omega) ha ⟨x, hx, eq ▸ hy.1⟩)).trans hPad
  have hZ : Z ⊆ Kₛ.verts := by
    intro x hx
    have hOff : x ∉ A.compass.verts := disjoint_left.1 hTerm <|
      hx.elim Or.inl (fun ⟨z, hz⟩ => Or.inr (hz ▸ L.finish_mem z))
    apply mem_exteriorLinkage_verts_of_notMem_compass A L _ hOff
    rcases hx with hx | ⟨z, rfl⟩
    · exact (le_iSup (fun i => (L.walk i).toSubgraph) ⟨x, hx⟩).1
        (L.walk ⟨x, hx⟩).start_mem_verts_toSubgraph
    · exact (le_iSup (fun i => (L.walk i).toSubgraph) z).1 (L.walk z).end_mem_verts_toSubgraph
  have hZk : (f '' Z).ncard ≤ 2 * k := by
    rw [ncard_image_of_injective _ f.injective]
    have hRange : (range L.finish).ncard ≤ X.ncard := by
      simpa only [image_univ, ncard_univ, Nat.card_coe_set_eq] using
        (ncard_image_le (f := L.finish) (s := (univ : Set X)))
    exact (ncard_union_le _ _).trans (by omega)
  have hZK : f '' Z ⊆ V(K) := Set.image_mono hZ
  have hHF : V(H).Finite := hHost ▸ (toFinite _).image f
  have hHE : E(H).Finite := hHost ▸ (toFinite _).image g
  obtain ⟨W₀, hW₀, hEff, _⟩ := h41 S GM09.isClosedSurface_sphere.isSurface
    H₀ Γ₀ K H Γ W (hHF.subset hH₀H.vertexSet_mono) (hHE.subset hH₀H.edgeSet_mono) hHF hHE
    hΓ₀H₀ hKH₀ rfl rfl hΓH hKH rfl rfl hInter D₀ D iV iE rfl rfl hVar _ hZK hZk hW
  have hOrig := hW₀.trans hH₀H
  obtain ⟨hBack, hBackLe⟩ := mapEmbed_comapEmbed_of_le f g (hHost.symm ▸ hOrig)
  let Q := W₀.comapEmbed f g
  let B := asSimpleSubgraph hBackLe
  have hQ : Q ≤ subgraphGraph B := (subgraphGraph_asSimpleSubgraph hBackLe).ge
  have hEff₀ : HasSameEffectOn Q (subgraphGraph L.carrier) Z :=
    (hasSameEffectOn_mapEmbed_iff f g).1 (hBack.symm ▸ hEff)
  refine combed_linkage_of_sameEffectOn A (by omega) L hQ hEff₀
    ((asSimpleSubgraph_le hBackLe).trans (sup_le_sup_left (exteriorLinkage_le A L) _)) ?_
  have hAvoid : Disjoint (A.image B) (forbiddenBelt A (by omega)) := by
    refine disjoint_left.2 fun x hx hxBad => ?_
    have hBad : sph x ∈ P := mem_image_of_mem sph hxBad
    rw [image_eq_gr] at hx
    rcases hx with ⟨v, ⟨hvB, hvC⟩, rfl⟩ | ⟨_, ⟨u, v, he, ha, rfl⟩, hx⟩
    · have hv : f v ∈ V(H₀) := hW₀.vertexSet_mono hvB
      have hvK : f v ∉ V(K) := by
        intro h
        have hvΓ : f v ∈ V(Γ) := hLabel v hvC ▸ ⟨_, hVmem hvC, rfl⟩
        have hvBoth : f v ∈ V(Γ) ∩ V(K) := ⟨hvΓ, h⟩
        rw [hLabel v hvC] at hvBoth
        have hR : sph (A.drawing.pt v) ∈ sph '' rims := hRims hvBoth
        exact disjoint_left.1 hDis (hRimPts hR) hBad
      obtain ⟨y, hy, hy'⟩ := hv.resolve_right hvK
      have hyEq : y = sph (A.drawing.pt v) := Sum.inl.inj (hy'.trans (hLabel v hvC))
      exact disjoint_left.1 (drawingAvoiding_disjoint D P) (D₀.V_subset_U (hyEq ▸ hy)) hBad
    · have hL : H₀.IsLink (g s(u, v)) (f u) (f v) := hW₀.isLink_mono he
      obtain ⟨e, heD, hTag, hcl⟩ := hEdge ha
      have hEK : g s(u, v) ∉ E(K) := fun h =>
        disjoint_left.1 hKedges (hTag ▸ ⟨e, heD, rfl⟩) h
      have hL₀ := ((isLink_graphUnion_of_compatible hComp₀).1 hL).resolve_right
        (fun hl => hEK hl.edge_mem)
      obtain ⟨e', he', heq⟩ := hL₀.edge_mem
      have ee := Sum.inl.inj (heq.trans hTag)
      exact disjoint_left.1 (drawingAvoiding_disjoint D P)
        (D₀.closure_subset_U (ee ▸ he') (hcl.symm ▸ mem_image_of_mem sph hx)) hBad
  intro x hx
  by_contra hn
  exact disjoint_left.1 hAvoid hx.1 ⟨hx.2, hn⟩

end Paper2.ExtGST
