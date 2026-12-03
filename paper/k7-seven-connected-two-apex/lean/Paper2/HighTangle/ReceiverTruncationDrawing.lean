module

public import Paper2.HighTangle.ReceiverTruncationCap
import GraphMinor.GM16.AnnulusPresentation
import GraphMinor.Surface.EdgeLens

@[expose] public section

namespace Paper2.HighTangle

open Set Function Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface

variable {V E S : Type} [TopologicalSpace S] [T2Space S] [Nonempty S]

/-- Clean the given presentation, retaining the map of every labelled
subgraph and every disc in its nest. -/
theorem receiver_clean_chosen_presentation {N : Neighborhood V E} (P : Presentation N) :
    ∃ (P' : Presentation N) (ρ : EuclideanPlane → EuclideanPlane),
      P'.Δ = P.Δ ∧ P'.Δ₀ = ρ '' P.Δ₀ ∧ ContinuousOn ρ P.Δ ∧ InjOn ρ P.Δ ∧
      MapsTo ρ P.Δ P'.Δ ∧
      (P'.Γ.drawing.U ∩ subBd P'.Δ = ⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P'.Γ v) ∧
      ∀ R, graphDrawingSubgraphU P'.Γ R = ρ '' graphDrawingSubgraphU P.Γ R := by
  obtain ⟨φ, cw, agree⟩ := P.agrees_Δ
  obtain ⟨ρ, _, Γ', Δ₀', cont, _, _, inj, imageSubset, innerImage, innerSubset, _, support,
    _, _, traces, clean, _, boundary, innerBoundary, agree', innerAgree⟩ :=
    exists_clean_presentation_of_restrict_outer N.bar_subset (Subset.rfl : N.Ω.bar ⊆ N.Ω.bar)
      (fun _ _ _ h => h) P.Γ P.Δ P.Δ₀ P.isClosedDisc_Δ P.Δ₀_subset_Δ P.U_subset
      P.mem_bd_Δ_iff P.mem_bd_Δ₀_iff φ agree P.agrees_Δ₀
  let P' : Presentation N := ⟨Γ', P.Δ, Δ₀', P.isClosedDisc_Δ, innerSubset, support,
    boundary, innerBoundary, ⟨φ, cw, agree'⟩, innerAgree⟩
  exact ⟨P', ρ, rfl, innerImage, cont, inj, image_subset_iff.1 imageSubset, clean, traces⟩

/-- A planar truncation with a chosen clean presentation extends the
drawn cut up to its new boundary. Both sides retain their labelled traces. -/
theorem receiver_draw_chosen_truncation [Finite V] {G : SimpleGraph V}
    (surface : IsClosedSurface S) (degree : MinDegree G 6)
    {K : Graph V (Sym2 V)} {E U : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (truncation : IsPlanarTruncation E U N) (edgeApart : Disjoint N.G.edgeSet U.G.edgeSet)
    (P : Presentation N) (innerDisc : IsClosedDisc P.Δ₀)
    (clean : P.Γ.drawing.U ∩ subBd P.Δ = ⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P.Γ v)
    (inside : GraphDrawing K S) (hK : K ≤ Graph.ofSimpleGraph G) (hE : E.G ≤ Graph.ofSimpleGraph G)
    (allV : K.vertexSet ∪ E.G.vertexSet = univ)
    (allE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (apart : Disjoint K.edgeSet E.G.edgeSet) (rim : K.vertexSet ∩ E.G.vertexSet = E.Ω.bar)
    (A : Set S) {B : Set S} (disc : IsClosedDisc B)
    (drawn : inside.drawing.U ⊆ A) (meet : A ∩ B ⊆ discBd B)
    {ν : V → S} {φ : Circle ≃ₜ discBd B}
    (registered : ∀ v : K.vertexSet, (inside.iso.vertexEquiv v).val = ν v.val)
    (order : AgreesWithOArcHomeo ν E.Ω (discBd B) φ) :
    let L := subgraphUnion (Graph.ofSimpleGraph G) K N.G
    ∃ (joint : GraphDrawing L S) (f : EuclideanPlane → S) (ψ : Circle ≃ₜ discBd (f '' P.Δ₀))
      (μ : V → S),
      L ≤ Graph.ofSimpleGraph G ∧ U.G ≤ Graph.ofSimpleGraph G ∧
      L.vertexSet ∪ U.G.vertexSet = univ ∧
      L.edgeSet ∪ U.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet ∧
      Disjoint L.edgeSet U.G.edgeSet ∧ L.vertexSet ∩ U.G.vertexSet = U.Ω.bar ∧
      IsClosedDisc (f '' P.Δ₀) ∧ joint.drawing.U ⊆ (interior (f '' P.Δ₀))ᶜ ∧
      AgreesWithOArcHomeo μ U.Ω (discBd (f '' P.Δ₀)) ψ ∧
      (∀ v : L.vertexSet, (joint.iso.vertexEquiv v).val = μ v.val) ∧
      ContinuousOn f P.Δ ∧ InjOn f P.Δ ∧ MapsTo f P.Δ B ∧
      (∀ R ≤ K, graphDrawingSubgraphU joint R = graphDrawingSubgraphU inside R) ∧
      (∀ R ≤ N.G, graphDrawingSubgraphU joint R = f '' graphDrawingSubgraphU P.Γ R) := by
  classical
  intro L
  obtain ⟨left, right, host, noCommon, shared, newRim, newV, newE, _, _⟩ :=
    receiver_truncation_union_degrees degree K E U N hK hE allV allE apart rim truncation
  obtain ⟨uE, nE, _, orderN, orderU, _, _⟩ := truncation
  have uHost := uE.trans hE
  have cutApart : Disjoint L.edgeSet U.G.edgeSet := by
    rw [edgeSet_subgraphUnion hK (nE.trans hE), disjoint_union_left]
    exact ⟨apart.mono_right uE.edgeSet_mono, edgeApart⟩
  obtain ⟨χ, _, hχ⟩ := P.agrees_Δ
  have src := agreesWithOArcHomeo_of_drawingAgreesWithOArcHomeo P.Γ N.bar_subset
    (fun v hv => (vertexEquiv_eq_vertexPt P.Γ ⟨v, hv⟩).symm) hχ
  have dst : AgreesWithOArcHomeo ν N.Ω (discBd B) φ := orderN.symm ▸ order
  have νinj : InjOn ν N.Ω.bar := by
    intro x hx y hy eq
    have xK : x ∈ K.vertexSet := (shared.symm ▸ hx).1
    have yK : y ∈ K.vertexSet := (shared.symm ▸ hy).1
    exact congrArg Subtype.val (inside.iso.vertexEquiv.injective (Subtype.ext
      ((registered ⟨x, xK⟩).trans (eq.trans (registered ⟨y, yK⟩).symm))))
  obtain ⟨e₀, he₀⟩ := receiver_match_society_boundaries src dst
    ((vertexPt_injOn P.Γ).mono N.bar_subset) νinj
  let e : discBd P.Δ ≃ₜ discBd B :=
    (Homeomorph.setCongr (subBd_eq_discBd_plane P.isClosedDisc_Δ).symm).trans e₀
  have align (v : V) (hv : v ∈ N.Ω.bar) (z : discBd P.Δ) (hz : z.val = vertexPt P.Γ v) :
      (e z).val = ν v := by
    change (e₀ ((Homeomorph.setCongr (subBd_eq_discBd_plane P.isClosedDisc_Δ).symm) z)).val = _
    have same : (Homeomorph.setCongr (subBd_eq_discBd_plane P.isClosedDisc_Δ).symm) z =
        (⟨vertexPt P.Γ v, src.1 v hv⟩ : subBd P.Δ) := Subtype.ext hz
    rw [same]
    exact he₀ v hv
  have hV : K.vertexSet ∪ N.G.vertexSet = L.vertexSet := (vertexSet_subgraphUnion ..).symm
  have hEdges : K.edgeSet ∪ N.G.edgeSet = L.edgeSet := (edgeSet_subgraphUnion hK (nE.trans hE)).symm
  obtain ⟨_, joint, f, _, support, _, cont, inj, range, outerTrace, vertices, traceK,
    traceN, g, invCont, inv⟩ := receiver_glue_registered_presentation_with_traces
      inside P clean left right hV hEdges noCommon shared A disc drawn meet e registered align
  let D := f '' P.Δ₀
  have contained : D ⊆ B := image_subset_iff.2 (range.mono_left P.Δ₀_subset_Δ)
  obtain ⟨hD, bd⟩ := innerDisc.image_injOn (cont.mono P.Δ₀_subset_Δ) (inj.mono P.Δ₀_subset_Δ)
  have openImage : interior D = f '' interior P.Δ₀ := by
    have source : interior P.Δ₀ = P.Δ₀ \ discBd P.Δ₀ := by
      rw [interior_eq_discInt_plane innerDisc]
      rfl
    have target : interior D = D \ discBd D := by
      rw [← GM14.IsClosedDisc.frontier_eq_discBd surface hD, frontier, hD.isClosed.closure_eq,
        sdiff_sdiff_cancel_left interior_subset]
    rw [source, target, bd]
    exact (InjOn.image_sdiff_subset (inj.mono P.Δ₀_subset_Δ) (discBd_subset _)).symm
  have clear : joint.drawing.U ⊆ (interior D)ᶜ := by
    rw [support]
    intro z hz hzi
    rcases hz with h | h
    · have hz := meet ⟨drawn h, contained (interior_subset hzi)⟩
      have hf := GM14.IsClosedDisc.frontier_eq_discBd surface disc
      exact ((hf.symm ▸ hz : z ∈ frontier B).2) (interior_mono contained hzi)
    · rw [outerTrace] at h
      rw [openImage] at hzi
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨y, hy, eq⟩ := hzi
      exact (P.U_subset hx).2 (inj (P.Δ₀_subset_Δ (interior_subset hy)) (P.U_subset hx).1 eq ▸ hy)
  obtain ⟨χ₀, agree₀⟩ : ∃ χ₀ : Circle ≃ₜ subBd P.Δ₀,
      DrawingAgreesWithOArcHomeo P.Γ N.Ω₀ (subBd P.Δ₀) χ₀ := by
    rcases P.agrees_Δ₀ with ⟨hempty, _⟩ | ⟨_, χ₀, _, hχ₀⟩
    · obtain ⟨h⟩ := innerDisc
      let z := h ⟨0, by simp [ClosedUnitDisc]⟩
      exact (show z.val ∈ (∅ : Set EuclideanPlane) from hempty ▸ z.property).elim
    · exact ⟨χ₀, hχ₀⟩
  have innerBd : subBd P.Δ₀ ⊆ P.Δ :=
    (subBd_eq_discBd_plane innerDisc ▸ discBd_subset _).trans P.Δ₀_subset_Δ
  have innerImage : discBd D = f '' subBd P.Δ₀ := by
    rw [bd, subBd_eq_discBd_plane innerDisc]
  obtain ⟨ψ, hψ⟩ := GM16.transport_circle_parametrization cont
    (invCont.mono (image_subset_iff.2 range)) inv innerBd innerImage χ₀
  let μ (v : V) : S := if hv : v ∈ L.vertexSet then (joint.iso.vertexEquiv ⟨v, hv⟩).val
    else Classical.choice (inferInstance : Nonempty S)
  have μPos (v : N.G.vertexSet) : μ v.val = f (vertexPt P.Γ v.val) :=
    (dite_eq_left (right.vertexSet_mono v.2)).trans (vertices v)
  have src₀ := agreesWithOArcHomeo_of_drawingAgreesWithOArcHomeo P.Γ N.bar₀_subset
    (fun v hv => (vertexEquiv_eq_vertexPt P.Γ ⟨v, hv⟩).symm) agree₀
  have horder : AgreesWithOArcHomeo μ N.Ω₀ (discBd D) ψ := by
    refine ⟨fun v hv => innerImage.symm ▸ (μPos ⟨v, N.bar₀_subset hv⟩).symm ▸
      mem_image_of_mem f (src₀.1 v hv), ?_⟩
    intro x y z cw
    obtain ⟨a, b, c, hab, hbc, hca, hx, hy, hz⟩ := src₀.2 x y z cw
    have bars := (CyclicPerm.isClockwise3_iff.mp cw).2.2.2
    exact ⟨a, b, c, hab, hbc, hca,
      (hψ _).trans ((congrArg f hx).trans (μPos ⟨x, N.bar₀_subset bars.1⟩).symm),
      (hψ _).trans ((congrArg f hy).trans (μPos ⟨y, N.bar₀_subset bars.2.1⟩).symm),
      (hψ _).trans ((congrArg f hz).trans (μPos ⟨z, N.bar₀_subset bars.2.2.1⟩).symm)⟩
  refine ⟨joint, f, ψ, μ, host, uHost, newV, newE, cutApart, newRim, hD, clear, orderU ▸ horder,
    ?_, cont, inj, range, traceK, traceN⟩
  rintro ⟨v, hv⟩
  change _ = (if h : v ∈ L.vertexSet then (joint.iso.vertexEquiv ⟨v, h⟩).val
    else Classical.choice (inferInstance : Nonempty S))
  rw [dite_eq_left hv]

/-- Keep the drawn neighbourhood intact by assigning shared edges to
it. The remaining society retains its vertices and cyclic order. -/
theorem receiver_assign_truncation_edges_to_neighborhood {S U : Society V E} {N : Neighborhood V E}
    (truncation : IsPlanarTruncation S U N) :
    ∃ W : Society V E, IsPlanarTruncation S W N ∧
      W.G.vertexSet = U.G.vertexSet ∧ W.Ω = U.Ω ∧ Disjoint N.G.edgeSet W.G.edgeSet := by
  obtain ⟨us, ns, cover, outer, inner, shared, rural⟩ := truncation
  let W : Society V E := ⟨U.G.deleteEdges N.G.edgeSet, U.Ω, U.finite_V,
    U.finite_E.subset sdiff_subset, U.bar_subset⟩
  have wu : W.G ≤ U.G := Graph.deleteEdges_le
  have ws := wu.trans us
  have verts : W.G.vertexSet = U.G.vertexSet := rfl
  have edges : W.G.edgeSet = U.G.edgeSet \ N.G.edgeSet := rfl
  have same : subgraphUnion S.G W.G N.G = subgraphUnion S.G U.G N.G := by
    refine (Compatible.of_le_le (subgraphUnion_le ws ns) (subgraphUnion_le us ns)).ext ?_ ?_
    · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, verts]
    · rw [edgeSet_subgraphUnion ws ns, edgeSet_subgraphUnion us ns, edges]
      ext e
      simp only [mem_union, mem_sdiff]
      tauto
  exact ⟨W, ⟨ws, ns, same.trans cover, outer, inner, verts.symm ▸ shared, rural⟩, verts, rfl,
    edges.symm ▸ disjoint_sdiff_left.symm⟩

/-- Extend an exact receiver cut through the chosen nest of its outside
society. The map takes each original labelled circuit to its trace in
the enlarged drawing. -/
theorem receiver_draw_nested_truncation [Finite V] {G : SimpleGraph V}
    (surface : IsClosedSurface S) (degree : MinDegree G 6)
    {K : Graph V (Sym2 V)} {E : Society V (Sym2 V)} {r : ℕ} (nested : IsNestedSociety E r)
    (inside : GraphDrawing K S) (hK : K ≤ Graph.ofSimpleGraph G) (hE : E.G ≤ Graph.ofSimpleGraph G)
    (allV : K.vertexSet ∪ E.G.vertexSet = univ)
    (allE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (apart : Disjoint K.edgeSet E.G.edgeSet) (rim : K.vertexSet ∩ E.G.vertexSet = E.Ω.bar)
    (A : Set S) {B : Set S} (disc : IsClosedDisc B)
    (drawn : inside.drawing.U ⊆ A) (meet : A ∩ B ⊆ discBd B)
    {ν : V → S} {φ : Circle ≃ₜ discBd B}
    (registered : ∀ v : K.vertexSet, (inside.iso.vertexEquiv v).val = ν v.val)
    (order : AgreesWithOArcHomeo ν E.Ω (discBd B) φ) :
    ∃ (W : Society V (Sym2 V)) (N : Neighborhood V (Sym2 V)) (P : Presentation N)
      (C : Fin r → Graph V (Sym2 V)),
      let L := subgraphUnion (Graph.ofSimpleGraph G) K N.G
      ∃ (joint : GraphDrawing L S) (f : EuclideanPlane → S) (ψ : Circle ≃ₜ discBd (f '' P.Δ₀))
        (μ : V → S),
        IsPlanarTruncation E W N ∧ IsClosedDisc P.Δ₀ ∧ N.IsNest P C ∧
        L ≤ Graph.ofSimpleGraph G ∧ W.G ≤ Graph.ofSimpleGraph G ∧
        L.vertexSet ∪ W.G.vertexSet = univ ∧
        L.edgeSet ∪ W.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet ∧
        Disjoint L.edgeSet W.G.edgeSet ∧ L.vertexSet ∩ W.G.vertexSet = W.Ω.bar ∧
        IsClosedDisc (f '' P.Δ₀) ∧ joint.drawing.U ⊆ (interior (f '' P.Δ₀))ᶜ ∧
        AgreesWithOArcHomeo μ W.Ω (discBd (f '' P.Δ₀)) ψ ∧
        (∀ v : L.vertexSet, (joint.iso.vertexEquiv v).val = μ v.val) ∧
        ContinuousOn f P.Δ ∧ InjOn f P.Δ ∧ MapsTo f P.Δ B ∧
        (∀ R ≤ K, graphDrawingSubgraphU joint R = graphDrawingSubgraphU inside R) ∧
        (∀ R ≤ N.G, graphDrawingSubgraphU joint R = f '' graphDrawingSubgraphU P.Γ R) := by
  obtain ⟨U, N, trunc, P, C, innerDisc, nest⟩ := nested
  obtain ⟨W, trunc', _, _, edgeApart⟩ := receiver_assign_truncation_edges_to_neighborhood trunc
  obtain ⟨P', ρ, _, innerImage, ρcont, ρinj, ρrange, clean, traces⟩ :=
    receiver_clean_chosen_presentation P
  have innerDisc' : IsClosedDisc P'.Δ₀ := innerImage.symm ▸
    (innerDisc.image_injOn (ρcont.mono P.Δ₀_subset_Δ) (ρinj.mono P.Δ₀_subset_Δ)).1
  obtain ⟨joint, f, ψ, μ, host, wHost, coverV, coverE, disj, overlap, cap, clear, horder,
    pos, cont, inj, rng, traceK, traceN⟩ := receiver_draw_chosen_truncation surface degree trunc'
      edgeApart P' innerDisc' clean inside hK hE allV allE apart rim A disc drawn meet registered order
  have imageInner : (f ∘ ρ) '' P.Δ₀ = f '' P'.Δ₀ := by rw [innerImage, image_image]; rfl
  let ψ' : Circle ≃ₜ discBd ((f ∘ ρ) '' P.Δ₀) :=
    ψ.trans (Homeomorph.setCongr (congrArg (fun X : Set S => discBd X) imageInner.symm))
  have same (z : Circle) : (ψ' z).val = (ψ z).val := rfl
  refine ⟨W, N, P, C, joint, f ∘ ρ, ψ', μ, trunc', innerDisc, nest,
    host, wHost, coverV, coverE, disj, overlap, imageInner.symm ▸ cap, imageInner.symm ▸ clear,
    ?_, pos, cont.comp ρcont ρrange, inj.comp ρinj ρrange, rng.comp ρrange, traceK, ?_⟩
  · refine ⟨fun v hv => imageInner.symm ▸ horder.1 v hv, ?_⟩
    intro x y z cw
    obtain ⟨a, b, c, hab, hbc, hca, hx, hy, hz⟩ := horder.2 x y z cw
    exact ⟨a, b, c, hab, hbc, hca, (same _).trans hx, (same _).trans hy, (same _).trans hz⟩
  · intro R hR
    rw [traceN R hR, traces R, image_image]
    rfl

end Paper2.HighTangle
