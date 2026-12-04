module

public import Paper2.HighTangle.ReceiverTruncationCap
import GraphMinor.GM16.AnnulusPresentation
import GraphMinor.Surface.EdgeLens
import GraphMinor.GM09.Section11a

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
      (∀ R ≤ N.G, graphDrawingSubgraphU joint R = f '' graphDrawingSubgraphU P.Γ R) ∧
      (∀ z ∈ graphDrawingSubgraphU joint N.G ∩ discBd B,
        ∃ v ∈ E.Ω.bar, z ∈ graphDrawingVertexSet joint v) := by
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
    traceN, traceRim, g, invCont, inv⟩ := receiver_glue_registered_presentation_with_traces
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
    ?_, cont, inj, range, traceK, traceN, fun z hz => by simpa only [orderN] using traceRim z hz⟩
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
        (∀ R ≤ N.G, graphDrawingSubgraphU joint R = f '' graphDrawingSubgraphU P.Γ R) ∧
        (∀ z ∈ graphDrawingSubgraphU joint N.G ∩ discBd B,
          ∃ v ∈ E.Ω.bar, z ∈ graphDrawingVertexSet joint v) := by
  obtain ⟨U, N, trunc, P, C, innerDisc, nest⟩ := nested
  obtain ⟨W, trunc', _, _, edgeApart⟩ := receiver_assign_truncation_edges_to_neighborhood trunc
  obtain ⟨P', ρ, _, innerImage, ρcont, ρinj, ρrange, clean, traces⟩ :=
    receiver_clean_chosen_presentation P
  have innerDisc' : IsClosedDisc P'.Δ₀ := innerImage.symm ▸
    (innerDisc.image_injOn (ρcont.mono P.Δ₀_subset_Δ) (ρinj.mono P.Δ₀_subset_Δ)).1
  obtain ⟨joint, f, ψ, μ, host, wHost, coverV, coverE, disj, overlap, cap, clear, horder,
    pos, cont, inj, rng, traceK, traceN, traceRim⟩ := receiver_draw_chosen_truncation surface degree trunc'
      edgeApart P' innerDisc' clean inside hK hE allV allE apart rim A disc drawn meet registered order
  have imageInner : (f ∘ ρ) '' P.Δ₀ = f '' P'.Δ₀ := by rw [innerImage, image_image]; rfl
  let ψ' : Circle ≃ₜ discBd ((f ∘ ρ) '' P.Δ₀) :=
    ψ.trans (Homeomorph.setCongr (congrArg (fun X : Set S => discBd X) imageInner.symm))
  have same (z : Circle) : (ψ' z).val = (ψ z).val := rfl
  refine ⟨W, N, P, C, joint, f ∘ ρ, ψ', μ, trunc', innerDisc, nest,
    host, wHost, coverV, coverE, disj, overlap, imageInner.symm ▸ cap, imageInner.symm ▸ clear,
    ?_, pos, cont.comp ρcont ρrange, inj.comp ρinj ρrange, rng.comp ρrange, traceK, ?_, traceRim⟩
  · refine ⟨fun v hv => imageInner.symm ▸ horder.1 v hv, ?_⟩
    intro x y z cw
    obtain ⟨a, b, c, hab, hbc, hca, hx, hy, hz⟩ := horder.2 x y z cw
    exact ⟨a, b, c, hab, hbc, hca, (same _).trans hx, (same _).trans hy, (same _).trans hz⟩
  · intro R hR
    rw [traceN R hR, traces R, image_image]
    rfl

/-- Keep the obstructed society as a labelled subgraph of the host and
draw its own witness nest. The first rural neighbourhood attaches that
society to the selected receiver. The second supplies the working band. -/
theorem receiver_draw_obstructed_truncation [Finite V] {G : SimpleGraph V}
    (surface : IsClosedSurface S) (degree : MinDegree G 6)
    {K : Graph V (Sym2 V)} {E U : Society V (Sym2 V)} {M : Neighborhood V (Sym2 V)}
    (truncation : IsPlanarTruncation E U M) (edgeApart : Disjoint M.G.edgeSet U.G.edgeSet)
    (nonempty : U.Ω.bar.Nonempty) {r : ℕ} (nested : IsNestedSociety U r)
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
      let L₀ := subgraphUnion (Graph.ofSimpleGraph G) K M.G
      let L := subgraphUnion (Graph.ofSimpleGraph G) L₀ N.G
      ∃ (drawing : GraphDrawing L S) (f : EuclideanPlane → S) (A₀ : Set S),
        IsPlanarTruncation U W N ∧ N.IsNest P C ∧ K ≤ L ∧ N.G ≤ L ∧
        L ≤ Graph.ofSimpleGraph G ∧ U.G ≤ Graph.ofSimpleGraph G ∧ W.G ≤ Graph.ofSimpleGraph G ∧
        L.vertexSet ∪ W.G.vertexSet = univ ∧
        L.edgeSet ∪ W.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet ∧
        L.vertexSet ∩ W.G.vertexSet = W.Ω.bar ∧
        (∀ v : L.vertexSet, v.val ∈ W.G.vertexSet → (drawing.iso.vertexEquiv v).val ∈ f '' P.Δ₀) ∧
        IsClosedDisc (f '' P.Δ₀) ∧ drawing.drawing.U ⊆ (interior (f '' P.Δ₀))ᶜ ∧
        IsClosedDisc A₀ ∧ A₀ ⊆ B ∧ Disjoint (graphDrawingSubgraphU drawing K) (interior A₀) ∧
        MapsTo f P.Δ A₀ ∧
        (∀ v ∈ U.Ω.bar, graphDrawingVertexSet drawing v ⊆ discBd A₀) ∧
        ContinuousOn f P.Δ ∧ InjOn f P.Δ ∧
        (∀ R ≤ K, graphDrawingSubgraphU drawing R = graphDrawingSubgraphU inside R) ∧
        (∀ R ≤ N.G, graphDrawingSubgraphU drawing R = f '' graphDrawingSubgraphU P.Γ R) ∧
        (∀ z ∈ graphDrawingSubgraphU drawing N.G ∩ discBd A₀,
          ∃ v ∈ U.Ω.bar, z ∈ graphDrawingVertexSet drawing v) ∧
        ∃ (μ₀ : V → S) (ξ₀ : Circle ≃ₜ discBd A₀),
          AgreesWithOArcHomeo μ₀ U.Ω (discBd A₀) ξ₀ ∧
          (∀ v ∈ U.Ω.bar, graphDrawingVertexSet drawing v = {μ₀ v}) ∧
          Disjoint (graphDrawingSubgraphU drawing L₀) (interior A₀) := by
  obtain ⟨first, clean, _, _⟩ := truncation.2.2.2.2.2.2.exists_clean
  have firstInner : IsClosedDisc first.Δ₀ := by
    rcases first.agrees_Δ₀ with ⟨_, empty⟩ | ⟨closed, _, _, _⟩
    · have emptyU : U.Ω.bar = ∅ := by rw [← truncation.2.2.2.2.1, empty]
      exact False.elim (Set.not_nonempty_empty (emptyU ▸ nonempty))
    · exact closed
  obtain ⟨middle, g, ξ, η, host₀, uHost, allV₀, allE₀, apart₀, rim₀, hA₀, empty, order₀, reg₀,
    _, _, firstMaps, oldTrace, _, _⟩ := receiver_draw_chosen_truncation surface degree truncation edgeApart
      first firstInner clean inside hK hE allV allE apart rim A disc drawn meet registered order
  let A₀ := g '' first.Δ₀
  let L₀ := subgraphUnion (Graph.ofSimpleGraph G) K M.G
  have meet₀ : (interior A₀)ᶜ ∩ A₀ ⊆ discBd A₀ := by
    intro x hx
    rw [← GM14.IsClosedDisc.frontier_eq_discBd surface hA₀]
    exact ⟨subset_closure hx.2, hx.1⟩
  obtain ⟨W, N, P, C, joint, f, ψ, μ, truncated, _, nest, host, rest, allV', allE', _, rim', closed,
    clear, order', loc, cont, inj, stays, middleTrace, nestTrace, nestRim⟩ :=
      receiver_draw_nested_truncation surface degree nested middle host₀ uHost allV₀ allE₀ apart₀ rim₀
        (interior A₀)ᶜ hA₀ empty meet₀ reg₀ order₀
  have left := le_subgraphUnion_left hK (truncation.2.1.trans hE)
  have collar := le_subgraphUnion_right host₀ (truncated.2.1.trans uHost)
  have middleL := le_subgraphUnion_left host₀ (truncated.2.1.trans uHost)
  have sub : A₀ ⊆ B := image_subset_iff.2 (firstMaps.mono_left first.Δ₀_subset_Δ)
  have retained : ∀ R ≤ K, graphDrawingSubgraphU joint R = graphDrawingSubgraphU inside R :=
    fun R hR => (middleTrace R (hR.trans left)).trans (oldTrace R hR)
  have protectedSide : Disjoint (graphDrawingSubgraphU joint K) (interior A₀) := by
    rw [retained K le_rfl]
    refine disjoint_left.2 fun x hx h => ?_
    have bd := meet ⟨drawn (graphDrawingSubgraphU_subset_drawing_U inside K hx), sub (interior_subset h)⟩
    exact ((GM14.IsClosedDisc.frontier_eq_discBd surface disc).symm ▸ bd : x ∈ frontier B).2 (interior_mono sub h)
  refine ⟨W, N, P, C, joint, f, A₀, truncated, nest, left.trans middleL, collar,
    host, uHost, rest, allV', allE', rim', ?_, closed, clear, hA₀, sub, protectedSide, stays, ?_, cont, inj,
    retained, nestTrace, nestRim, η, ξ, order₀, ?_, ?_⟩
  · intro v hv
    exact (loc v).symm ▸ discBd_subset _ (order'.1 _ (rim' ▸ ⟨v.2, hv⟩))
  · intro v hv
    have hv₀ := (show v ∈ (subgraphUnion (Graph.ofSimpleGraph G) K M.G).vertexSet ∩ U.G.vertexSet from rim₀.symm ▸ hv).1
    have hpoint : graphDrawingVertexSet joint v = graphDrawingVertexSet middle v := by
      have eq := middleTrace (singleVertexSubgraph (subgraphUnion (Graph.ofSimpleGraph G) K M.G) v)
        (singleVertexSubgraph_le hv₀)
      simpa [graphDrawingSubgraphU] using eq
    rw [hpoint, graphDrawingVertexSet_eq_singleton middle hv₀, singleton_subset_iff, reg₀ ⟨v, hv₀⟩]
    exact order₀.1 v hv
  · intro v hv
    have hv₀ := (show v ∈ L₀.vertexSet ∩ U.G.vertexSet from rim₀.symm ▸ hv).1
    have hpoint : graphDrawingVertexSet joint v = graphDrawingVertexSet middle v := by
      have eq := middleTrace (singleVertexSubgraph L₀ v) (singleVertexSubgraph_le hv₀)
      simpa [graphDrawingSubgraphU] using eq
    rw [hpoint, graphDrawingVertexSet_eq_singleton middle hv₀, reg₀ ⟨v, hv₀⟩]
  · rw [middleTrace L₀ le_rfl]
    exact disjoint_left.2 fun _ hx hi => empty (graphDrawingSubgraphU_subset_drawing_U middle L₀ hx) hi

end Paper2.HighTangle
