module

public import Paper2.HighTangle.ReceiverRailedAnnulus
public import GraphMinor.Planar.Defs
import GraphMinor.GM09.Section10f
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM16.DiscPlaneCoordinates

@[expose] public section

namespace Paper2.HighTangle

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface

/-- A labelled subgraph lies in the drawn portion of the host when all
its vertices avoid the undrawn remainder. -/
theorem receiver_cut_below_drawn_graph {V : Type} {G : SimpleGraph V} {L T : Graph V (Sym2 V)}
    (host : L ≤ Graph.ofSimpleGraph G) (rest : T ≤ Graph.ofSimpleGraph G)
    (cover : L.edgeSet ∪ T.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (B : G.Subgraph) (vertices : B.verts ⊆ L.vertexSet) (apart : Disjoint B.verts T.vertexSet) :
    receiverLabelSubgraph B ≤ L := by
  refine (Compatible.of_le_le (receiverLabelSubgraph_le B) host).le_iff.2 ⟨vertices, ?_⟩
  intro e he
  obtain ⟨u, v, link⟩ := (receiverLabelSubgraph B).exists_isLink_of_mem_edgeSet he
  rcases cover.symm ▸ (receiverLabelSubgraph_le B).edgeSet_mono he with h | h
  · exact h
  · have t := (rest.isLink_iff h).2 ((receiverLabelSubgraph_le B).isLink_mono link)
    exact (disjoint_left.1 apart link.left_mem t.left_mem).elim

/-- The inside piece of an obstruction combed in the new collar remains
in that collar. Every retained edge is either an original obstruction
edge outside the remainder or an edge inserted within the compass. -/
theorem receiver_cut_below_new_collar {V : Type} {G : SimpleGraph V}
    {U W N : Graph V (Sym2 V)} (host : U ≤ Graph.ofSimpleGraph G)
    (wU : W ≤ U) (nU : N ≤ U) (cover : subgraphUnion U W N = U)
    {B F A : G.Subgraph} (original : F ≤ receiverHostSubgraph host)
    (compass : receiverLabelSubgraph A ≤ N) (contained : B ≤ F ⊔ A)
    (apart : Disjoint B.verts W.vertexSet) : receiverLabelSubgraph B ≤ N := by
  have coversV : W.vertexSet ∪ N.vertexSet = U.vertexSet := by rw [← vertexSet_subgraphUnion, cover]
  have coversE : W.edgeSet ∪ N.edgeSet = U.edgeSet := by rw [← edgeSet_subgraphUnion wU nU, cover]
  have left : receiverLabelSubgraph B ≤ Graph.ofSimpleGraph G := receiverLabelSubgraph_le B
  have right : N ≤ Graph.ofSimpleGraph G := nU.trans host
  refine (Compatible.of_le_le left right).le_iff.2 ⟨?_, ?_⟩
  · intro v hv
    have inN : v ∈ F.verts ∨ v ∈ A.verts := contained.1 hv
    rcases inN with h | h
    · exact (show v ∈ W.vertexSet ∪ N.vertexSet from coversV.symm ▸ original.1 h).resolve_left
        (disjoint_left.1 apart hv)
    · exact compass.vertexSet_mono h
  · intro e he
    obtain ⟨u, v, h⟩ := (receiverLabelSubgraph B).exists_isLink_of_mem_edgeSet he
    have label := (left.isLink_mono h).1
    have pair : B.Adj u v := by
      rw [← receiverHostSubgraph_labelSubgraph B]
      change (receiverLabelSubgraph B).IsLink s(u, v) u v
      exact label ▸ h
    rcases Subgraph.sup_adj.1 (contained.2 pair) with hF | hA
    · have old : U.IsLink s(u, v) u v := original.2 hF
      rcases coversE.symm ▸ old.edge_mem with hw | hn
      · have bad := (wU.isLink_iff hw).2 old
        exact (disjoint_left.1 apart h.left_mem bad.left_mem).elim
      · exact label.symm ▸ hn
    · rw [label]
      exact compass.edgeSet_mono ((receiverLabelSubgraph_edgeSet A).symm ▸ A.mem_edgeSet.2 hA)

/-- Give the actual inward part plane coordinates. Its only points on
the cut circle are the active ports, with the original vertex labels.
All discs on the drawn side of the omitted hole use the same chart. -/
theorem receiver_draw_cut_shore {V S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S] {G : SimpleGraph V} {L Q : Graph V (Sym2 V)}
    (surface : IsClosedSurface S) (sphere : IsSphere S) (Γ : GraphDrawing L S)
    {B : G.Subgraph} {ports : Set V}
    (below : receiverLabelSubgraph B ≤ L) (rim : Q ≤ L)
    {A H : Set S} (disc : IsClosedDisc A) (hole : IsClosedDisc H)
    (apart : Disjoint A H) (clear : Γ.drawing.U ⊆ (interior H)ᶜ)
    (boundary : frontier A = graphDrawingSubgraphU Γ Q)
    (portsRim : B.verts ∩ Q.vertexSet = ports)
    (strict : ∀ v : B.verts, v.val ∉ ports →
      (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.2⟩).val ∈ interior A)
    (incident : ∀ ⦃u v⦄, B.Adj u v → u ∉ ports ∨ v ∉ ports) :
    ∃ (d : PlaneEmbedding B.spanningCoe B.verts) (e : S → ℂ) (inv : ℂ → S),
      Continuous e ∧ InjOn e (interior H)ᶜ ∧
      ContinuousOn inv (e '' (interior H)ᶜ) ∧ LeftInvOn inv e (interior H)ᶜ ∧
      IsClosedDisc (e '' A) ∧ interior (e '' A) = e '' interior A ∧
      d.U = e '' graphDrawingSubgraphU Γ (receiverLabelSubgraph B) ∧
      d.U ⊆ interior (e '' A) ∪ d.pt '' ports ∧
      (∀ v : B.verts, d.pt v.val = e (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.2⟩).val) ∧
      ∀ C ⊆ (interior H)ᶜ, IsClosedDisc C →
        IsClosedDisc (e '' C) ∧ discBd (e '' C) = e '' discBd C := by
  let D := (interior H)ᶜ
  let R := receiverLabelSubgraph B
  obtain ⟨hD, _⟩ := sphere_exterior_disc surface sphere hole
  have aD : A ⊆ D := fun _ ha hi => disjoint_left.1 apart ha (interior_subset hi)
  obtain ⟨f, g, continuous, injective, contG, invG, discs⟩ := GM16.exists_plane_disc_coordinates hD
  obtain ⟨Γ', hU, _, loc, _, _, traces⟩ := GM09.GraphDrawing.transportOn Γ
    Γ.drawing.isClosed_U.isCompact continuous.continuousOn (injective.mono clear)
  obtain ⟨hA, hBd⟩ := discs A aD disc
  have frontierA : frontier (f '' A) = f '' frontier A := by
    rw [frontier_eq_discBd_plane hA, ← subBd_eq_discBd_plane hA, hBd,
      GM14.IsClosedDisc.frontier_eq_discBd surface disc]
  have border : subBd (f '' A) = graphDrawingSubgraphU Γ' Q := by
    rw [subBd_eq_discBd_plane hA, ← frontier_eq_discBd_plane hA, frontierA, boundary, traces]
  have interiorA : interior (f '' A) = f '' interior A := by
    have source : A \ frontier A = interior A := by
      rw [disc.isClosed.frontier_eq, sdiff_sdiff_cancel_left interior_subset]
    have target : (f '' A) \ frontier (f '' A) = interior (f '' A) := by
      rw [(isClosed_of_isClosedDisc hA).frontier_eq, sdiff_sdiff_cancel_left interior_subset]
    rw [← target, frontierA, ← source,
      InjOn.image_sdiff_subset (injective.mono aD) (disc.isClosed.frontier_subset)]
  obtain ⟨I, O, separation, _, insideRim, insideV, _, iU, oU⟩ :=
    GM09.exists_separation_of_disc Γ' isClosed_univ (subset_univ _) rim hA (subset_univ _) border
  have vertexInside (v : B.verts) (hv : v.val ∉ ports) :
      (Γ'.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.2⟩).val ∈ interior (f '' A) :=
    (loc ⟨v.val, below.vertexSet_mono v.2⟩).symm ▸ interiorA.symm ▸ mem_image_of_mem f (strict v hv)
  have strictIn (v : B.verts) (hv : v.val ∉ ports) : v.val ∈ I.vertexSet := by
    apply insideV v.val (below.vertexSet_mono v.2)
    rw [graphDrawingVertexSet_eq_singleton Γ' (below.vertexSet_mono v.2), singleton_subset_iff,
      subBd_eq_discBd_plane hA, ← frontier_eq_discBd_plane hA]
    exact ⟨interior_subset (vertexInside v hv), fun h => h.2 (vertexInside v hv)⟩
  have strictOut (v : B.verts) (hv : v.val ∉ ports) : v.val ∉ O.vertexSet := by
    intro h
    have point : (Γ'.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.2⟩).val ∈ graphDrawingSubgraphU Γ' O :=
      graphDrawingVertexSet_subset_subgraphU_of_mem Γ' h ⟨below.vertexSet_mono v.2, rfl⟩
    exact (oU point).2 (vertexInside v hv)
  have inside : R ≤ I := by
    refine (Compatible.of_le_le below separation.1).le_iff.2 ⟨?_, ?_⟩
    · intro v hv
      by_cases hp : v ∈ ports
      · have hq : v ∈ Q.vertexSet := (portsRim.symm ▸ hp : v ∈ B.verts ∩ Q.vertexSet).2
        exact insideRim.vertexSet_mono hq
      · exact strictIn ⟨v, hv⟩ hp
    · intro x hx
      obtain ⟨u, v, link⟩ := R.exists_isLink_of_mem_edgeSet hx
      have edge : B.Adj u v := by
        rw [← receiverHostSubgraph_labelSubgraph B]
        change R.IsLink s(u, v) u v
        exact ((receiverLabelSubgraph_le B).isLink_mono link).1 ▸ link
      rcases separation.2.2.2.1.symm ▸ below.edgeSet_mono hx with hi | ho
      · exact hi
      · have onO := (separation.2.1.isLink_iff ho).2 (below.isLink_mono link)
        exact ((incident edge).elim (fun h => strictOut ⟨u, link.left_mem⟩ h onO.left_mem)
          (fun h => strictOut ⟨v, link.right_mem⟩ h onO.right_mem)).elim
  have edgeApart : Disjoint R.edgeSet Q.edgeSet := by
    refine disjoint_left.2 fun q hR hQ => ?_
    obtain ⟨u, v, link⟩ := R.exists_isLink_of_mem_edgeSet hR
    have edge : B.Adj u v := by
      rw [← receiverHostSubgraph_labelSubgraph B]
      change R.IsLink s(u, v) u v
      exact ((receiverLabelSubgraph_le B).isLink_mono link).1 ▸ link
    have qLink := (rim.isLink_iff hQ).2 (below.isLink_mono link)
    exact (incident edge).elim (fun h => h (portsRim ▸ ⟨link.left_mem, qLink.left_mem⟩))
      (fun h => h (portsRim ▸ ⟨link.right_mem, qLink.right_mem⟩))
  let c := complexPlane.toHomeomorph.symm
  let e := c ∘ f
  have images (X : Set S) : e '' X = c '' (f '' X) := image_comp c f X
  let inv := g ∘ c.symm
  have invMaps : MapsTo c.symm (e '' D) (f '' D) := by
    rw [images]
    rintro _ ⟨u, hu, rfl⟩
    rwa [c.symm_apply_apply]
  have invE : LeftInvOn inv e D := fun z hz =>
    show g (c.symm (c (f z))) = z by rw [c.symm_apply_apply]; exact invG hz
  obtain ⟨ΓR, _, supportR, _, posR, _, _, rTrace⟩ := GM09.GraphDrawing.ofSubgraph Γ' below
  have compact : IsCompact ΓR.drawing.U := (hD.isCompact.image continuous).of_isClosed_subset
    ΓR.drawing.isClosed_U (supportR.trans (hU.symm ▸ image_mono clear))
  obtain ⟨γ, _, _, posC, _, _, complexTrace⟩ := GM09.GraphDrawing.transportOn ΓR
    compact c.continuous.continuousOn c.injective.injOn
  have coords := receiver_plane_embedding_on_host_labels (receiverLabelSubgraph_le B) γ
  rw [receiverHostSubgraph_labelSubgraph] at coords
  change ∃ d : PlaneEmbedding B.spanningCoe B.verts,
    d.U = graphDrawingSubgraphU γ R ∧
    (∀ v : R.vertexSet, d.pt v.val = (γ.iso.vertexEquiv v).val) ∧
    ∀ u v, d.line u v = closure (graphDrawingEdgeSet γ s(u, v)) at coords
  obtain ⟨d, dU, dPt, _⟩ := coords
  have dU' : d.U = e '' graphDrawingSubgraphU Γ R := by
    rw [dU, complexTrace, rTrace R le_rfl, traces R, images]
  have point (v : B.verts) :
      d.pt v.val = e (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.2⟩).val := by
    exact (dPt v).trans ((posC v).trans
      (congrArg c ((posR v).trans (loc ⟨v.val, below.vertexSet_mono v.2⟩))))
  have hE : InjOn e D := fun _ hu _ hv he => injective hu hv (c.injective he)
  have eContinuous : Continuous e := c.continuous.comp continuous
  refine ⟨d, e, inv, eContinuous, hE, contG.comp c.symm.continuous.continuousOn invMaps, invE,
    (disc.image_injOn eContinuous.continuousOn (hE.mono aD)).1,
    ?_, dU', ?_, point, fun C sub hC => hC.image_injOn eContinuous.continuousOn (hE.mono sub)⟩
  · rw [images, ← c.image_interior, interiorA, images]
  · rw [dU, complexTrace, rTrace R le_rfl]
    rintro _ ⟨z, hz, rfl⟩
    by_cases hi : z ∈ interior (f '' A)
    · exact Or.inl (by rw [images, ← c.image_interior]; exact mem_image_of_mem c hi)
    · have hA' := iU (graphDrawingSubgraphU_mono Γ' inside hz)
      have hzRim : z ∈ graphDrawingSubgraphU Γ' Q := by
        rw [← border, subBd_eq_discBd_plane hA, ← frontier_eq_discBd_plane hA]
        exact ⟨subset_closure hA', hi⟩
      obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1
        (graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ' below rim edgeApart ▸
          (show z ∈ graphDrawingSubgraphU Γ' R ∩ graphDrawingSubgraphU Γ' Q from ⟨hz, hzRim⟩))
      have hp : v ∈ ports := portsRim ▸ hv
      have eq := mem_singleton_iff.1
        (graphDrawingVertexSet_eq_singleton Γ' (below.vertexSet_mono hv.1) ▸ hzv)
      exact Or.inr ⟨v, hp, (point ⟨v, hv.1⟩).trans
        (congrArg c ((loc ⟨v, below.vertexSet_mono hv.1⟩).symm.trans eq.symm))⟩

end Paper2.HighTangle
