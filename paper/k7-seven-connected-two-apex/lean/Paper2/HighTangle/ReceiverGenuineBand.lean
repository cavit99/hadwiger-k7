module

public import Paper2.HighTangle.AnnulusComplement
public import Paper2.HighTangle.ReceiverCombedForest
public import Paper2.HighTangle.ReceiverTruncationDrawing
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section10f
import GraphMinor.GM09.Section11b
import GraphMinor.GM16.DiscPlaneCoordinates
import GraphMinor.Planar.Defs

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V S : Type} [TopologicalSpace S] [T2Space S] [Nonempty S] [CompactSpace S]

omit [Nonempty S] [CompactSpace S] in
/-- Select the junction-free band in the glued host surface. The points
to avoid may come from any part of the host drawing. -/
theorem receiver_select_transported_band {L : Graph V (Sym2 V)} (Γ : GraphDrawing L S)
    (surface : IsClosedSurface S) {N : Neighborhood V (Sym2 V)} (P : Presentation N)
    (p q : ℕ) (C : Fin (82 * (p + 2 * q + 15)) → Graph V (Sym2 V)) (nest : N.IsNest P C)
    (f : EuclideanPlane → S) (cont : ContinuousOn f P.Δ) (inj : InjOn f P.Δ)
    (trace : ∀ R ≤ N.G, graphDrawingSubgraphU Γ R = f '' graphDrawingSubgraphU P.Γ R)
    (J : Set S) (finite : J.Finite) (size : J.ncard ≤ 80) :
    ∃ (D : Fin (82 * (p + 2 * q + 15)) → Set S) (i j : Fin (82 * (p + 2 * q + 15))),
      (∀ k, IsClosedDisc (D k) ∧ discBd (D k) = graphDrawingSubgraphU Γ (C k)) ∧
      (∀ k l, k < l → D k ⊆ interior (D l)) ∧
      f '' P.Δ₀ ⊆ interior (D i) ∧ D j ⊆ interior (f '' P.Δ) ∧
      j.val + 1 = i.val + (p + 2 * q + 10) ∧ Disjoint (D j \ interior (D i)) J := by
  obtain ⟨A, discs, bounds, strict⟩ := receiver_strict_nested_discs P C nest
  have shape {Q : Set EuclideanPlane} (closed : IsClosedDisc Q) (sub : Q ⊆ P.Δ) :
      IsClosedDisc (f '' Q) ∧ discBd (f '' Q) = f '' discBd Q ∧
        interior (f '' Q) = f '' interior Q := by
    obtain ⟨outDisc, bd⟩ := closed.image_injOn (cont.mono sub) (inj.mono sub)
    have source : interior Q = Q \ discBd Q := by rw [interior_eq_discInt_plane closed]; rfl
    have target : interior (f '' Q) = f '' Q \ discBd (f '' Q) := by
      rw [← GM14.IsClosedDisc.frontier_eq_discBd surface outDisc, frontier,
        outDisc.isClosed.closure_eq, sdiff_sdiff_cancel_left interior_subset]
    refine ⟨outDisc, bd, ?_⟩
    rw [source, target, bd]
    exact (InjOn.image_sdiff_subset (inj.mono sub) (discBd_subset _)).symm
  let D (k : Fin (82 * (p + 2 * q + 15))) := f '' A k
  have shapes (k : Fin (82 * (p + 2 * q + 15))) := shape (discs k).1 (bounds k).2
  have strict' (k l : Fin (82 * (p + 2 * q + 15))) (hkl : k < l) : D k ⊆ interior (D l) := by
    change f '' A k ⊆ interior (f '' A l)
    rw [(shapes l).2.2]
    exact image_mono (strict k l hkl)
  obtain ⟨i, j, hi, hj, width, avoid⟩ := receiver_junction_free_band p q D strict' J finite size
  refine ⟨D, i, j, ?_, strict', ?_, ?_, width, avoid⟩
  · intro k
    refine ⟨(shapes k).1, ?_⟩
    change discBd (f '' A k) = _
    rw [(shapes k).2.1, ← frontier_eq_discBd_plane (discs k).1, (discs k).2,
      trace (C k) (nest.1 k).1]
  · let lo : Fin (82 * (p + 2 * q + 15)) := ⟨0, by omega⟩
    exact (image_mono (bounds lo).1).trans (strict' lo i hi)
  · let high : Fin (82 * (p + 2 * q + 15)) := ⟨j.val + 1, hj⟩
    exact (strict' j high (Nat.lt_succ_self _)).trans (interior_mono (image_mono (bounds high).2))

/-- A ring of the drawn nest enclosing the remaining hole cuts off a
genuine receiver disc. Every host edge incident with a vertex strictly
on the receiver side belongs to this drawn disc. -/
theorem receiver_genuine_disc_of_transported_ring {G : SimpleGraph V}
    (surface : IsClosedSurface S) (sphere : IsSphere S)
    {L K T : Graph V (Sym2 V)} (Γ : GraphDrawing L S)
    (host : L ≤ Graph.ofSimpleGraph G) (rest : T ≤ Graph.ofSimpleGraph G)
    (cover : L.edgeSet ∪ T.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    {B D : Set S} (hole : IsClosedDisc B) (disc : IsClosedDisc D)
    (clear : Γ.drawing.U ⊆ (interior B)ᶜ) (bInside : B ⊆ interior D)
    (shared : ∀ v : L.vertexSet, v.val ∈ T.vertexSet → (Γ.iso.vertexEquiv v).val ∈ B)
    (hK : K ≤ L) (boundary : discBd D = graphDrawingSubgraphU Γ K) :
    ∃ (X Y : Graph V (Sym2 V)) (Δ : GraphDrawing X S) (left : X ≤ L),
      IsGraphSeparation L X Y ∧ X.vertexSet ∩ Y.vertexSet = K.vertexSet ∧ K ≤ X ∧
      Δ.drawing.U ⊆ (interior D)ᶜ ∧
      (∀ R ≤ X, graphDrawingSubgraphU Δ R = graphDrawingSubgraphU Γ R) ∧
      (∀ v : X.vertexSet, (Δ.iso.vertexEquiv v).val = (Γ.iso.vertexEquiv
        ⟨v.val, left.vertexSet_mono v.2⟩).val) ∧
      (∀ ⦃e v w⦄, v ∈ X.vertexSet \ K.vertexSet →
        (Graph.ofSimpleGraph G).IsLink e v w → X.IsLink e v w) ∧
      ∀ R ≤ L, graphDrawingSubgraphU Γ R ⊆ Dᶜ → R ≤ X := by
  let A := (interior B)ᶜ
  let C := (interior D)ᶜ
  obtain ⟨hA, _⟩ := sphere_exterior_disc surface sphere hole
  obtain ⟨hC, hCb⟩ := sphere_exterior_disc surface sphere disc
  have cSub : C ⊆ A := compl_subset_compl.2 (interior_subset.trans bInside)
  obtain ⟨f, _, cont, inj, _, _, coords⟩ := GM16.exists_plane_disc_coordinates hA
  have compact := Γ.drawing.isClosed_U.isCompact
  obtain ⟨Γ', support, _, _, _, _, traces⟩ := GM09.GraphDrawing.transportOn Γ compact
    cont.continuousOn (inj.mono clear)
  obtain ⟨d, db⟩ := coords C cSub hC
  have db' : subBd (f '' C) = graphDrawingSubgraphU Γ' K := by
    rw [db, hCb, boundary, traces K]
  have support' : Γ'.drawing.U ⊆ f '' A := by rw [support]; exact image_mono clear
  obtain ⟨X, Y, split, xy, kSub, _, _, inner, exterior⟩ := GM09.exists_separation_of_disc Γ'
    (hA.isCompact.image cont).isClosed support' hK d (image_mono cSub) db'
  obtain ⟨Δ, dU, _, _, dPos, _, _, dTrace⟩ := GM09.GraphDrawing.ofSubgraph Γ split.1
  have stays : graphDrawingSubgraphU Γ X ⊆ C := by
    intro z hz
    have zA : z ∈ A := clear (graphDrawingSubgraphU_subset_drawing_U Γ X hz)
    have hfz : f z ∈ f '' C := inner ((traces X).symm ▸ mem_image_of_mem f hz)
    obtain ⟨w, hw, eq⟩ := hfz
    exact (inj (cSub hw) zA eq) ▸ hw
  refine ⟨X, Y, Δ, split.1, split, xy, kSub, dU.symm ▸ stays, dTrace, dPos, ?_, ?_⟩
  · intro e v w hv hlink
    have vL := split.1.vertexSet_mono hv.1
    have vC : (Γ.iso.vertexEquiv ⟨v, vL⟩).val ∈ C :=
      stays (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv.1 ⟨vL, rfl⟩)
    have vNotT : v ∉ T.vertexSet := fun ht => vC (bInside (shared ⟨v, vL⟩ ht))
    have vNotY : v ∉ Y.vertexSet := fun hy => hv.2 (xy ▸ ⟨hv.1, hy⟩)
    have eL : e ∈ L.edgeSet := (cover.symm ▸ hlink.edge_mem : e ∈ L.edgeSet ∪ T.edgeSet).resolve_right
      (fun he => vNotT ((rest.isLink_iff he).2 hlink).left_mem)
    have linkL := (host.isLink_iff eL).2 hlink
    have eX : e ∈ X.edgeSet := (split.2.2.2.1.symm ▸ eL : e ∈ X.edgeSet ∪ Y.edgeSet).resolve_right
      (fun he => vNotY ((split.2.1.isLink_iff he).2 linkL).left_mem)
    exact (split.1.isLink_iff eX).2 linkL
  · have yLocation : graphDrawingSubgraphU Γ Y ⊆ D := by
      intro z hz
      by_contra hn
      have hzC : z ∈ C := fun h => hn (interior_subset h)
      have bdNot : z ∉ discBd C := by
        rw [hCb, ← GM14.IsClosedDisc.frontier_eq_discBd surface disc]
        exact fun hz' => hn (disc.isClosed.frontier_subset hz')
      have hzImage : f z ∈ f '' C := mem_image_of_mem f hzC
      have hzBd : f z ∉ discBd (f '' C) := by
        rw [← subBd_eq_discBd_plane d, db]
        rintro ⟨w, hw, eq⟩
        exact bdNot (inj (cSub (discBd_subset _ hw)) (cSub hzC) eq ▸ hw)
      have hint : f z ∈ interior (f '' C) := (interior_eq_discInt_plane d).symm ▸ ⟨hzImage, hzBd⟩
      exact (exterior ((traces Y).symm ▸ mem_image_of_mem f hz)).2 hint
    intro R hR inR
    refine (Compatible.of_le_le hR split.1).le_iff.mpr ⟨?_, ?_⟩
    · intro v hv
      refine (split.2.2.1.symm ▸ hR.vertexSet_mono hv : v ∈ X.vertexSet ∪ Y.vertexSet).resolve_right ?_
      intro hy
      let z := (Γ.iso.vertexEquiv ⟨v, hR.vertexSet_mono hv⟩).val
      have pt : z ∈ graphDrawingVertexSet Γ v := ⟨hR.vertexSet_mono hv, rfl⟩
      exact inR (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv pt)
        (yLocation (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hy pt))
    · intro e he
      refine (split.2.2.2.1.symm ▸ hR.edgeSet_mono he : e ∈ X.edgeSet ∪ Y.edgeSet).resolve_right ?_
      intro hy
      obtain ⟨z, hz⟩ := graphDrawingEdgeSet_nonempty Γ (hR.edgeSet_mono he)
      exact inR (Or.inr (mem_iUnion₂.2 ⟨e, he, subset_closure hz⟩))
        (yLocation (Or.inr (mem_iUnion₂.2 ⟨e, hy, subset_closure hz⟩)))

omit [CompactSpace S] in
/-- Cap the genuine receiver disc at its ring. Every old vertex off
the ring still has degree at least six in the capped graph. -/
theorem receiver_cap_genuine_disc [Finite V] {G : SimpleGraph V}
    (surface : IsClosedSurface S) (sphere : IsSphere S) (degree : MinDegree G 6)
    {X R : Graph V (Sym2 V)} (Γ : GraphDrawing X S)
    (host : X ≤ Graph.ofSimpleGraph G)
    {D : Set S} (disc : IsClosedDisc D) (clear : Γ.drawing.U ⊆ (interior D)ᶜ)
    (boundary : discBd D = graphDrawingSubgraphU Γ R)
    (genuine : ∀ ⦃e v w⦄, v ∈ X.vertexSet \ R.vertexSet →
      (Graph.ofSimpleGraph G).IsLink e v w → X.IsLink e v w) :
    let B : Set X.vertexSet := {v | v.val ∈ R.vertexSet}
    let H := addExteriorVertex X.toSimpleGraph B
    Paper2.IsPlanar H ∧ ∀ v ∉ some '' B, v ≠ none → 6 ≤ Paper2.degree H v := by
  intro B H
  obtain ⟨e, pos⟩ := receiver_toSimpleGraph_label_iso host
  let Δ := GraphDrawing.ofIso e Γ
  have empty : Disjoint Δ.drawing.U (interior D) := disjoint_left.2 fun _ hx => clear hx
  have tips (v : X.vertexSet) (hv : v ∈ B) :
      (SurfaceGraphDrawing.ofGraphDrawing Δ).vertexPoint v ∈ discBd D := by
    change (Γ.iso.vertexEquiv (e.vertexEquiv ⟨v, mem_univ v⟩)).val ∈ discBd D
    rw [pos, boundary]
    exact graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv ⟨v.2, rfl⟩
  refine ⟨receiver_planar_cap surface sphere Δ disc empty B tips, ?_⟩
  intro w nw n0
  cases w with
  | none => exact (n0 rfl).elim
  | some v =>
    have hvr : v.val ∉ R.vertexSet := fun hv => nw ⟨v, hv, rfl⟩
    let A := Subtype.val '' X.toSimpleGraph.neighborSet v
    have complete : G.neighborSet v.val ⊆ A := by
      intro w hw
      have link : (Graph.ofSimpleGraph G).IsLink s(v.val, w) v.val w := by
        rw [Graph.ofSimpleGraph_isLink]
        exact ⟨rfl, hw⟩
      have eX := genuine ⟨v.2, hvr⟩ link
      exact ⟨⟨w, eX.right_mem⟩, ⟨fun eq => (G.ne_of_adj hw) (congrArg Subtype.val eq), _, eX⟩, rfl⟩
    have lower : Paper2.degree G v.val ≤ Paper2.degree X.toSimpleGraph v := by
      change (G.neighborSet v.val).ncard ≤ (X.toSimpleGraph.neighborSet v).ncard
      rw [← ncard_image_of_injective (X.toSimpleGraph.neighborSet v) Subtype.val_injective]
      exact ncard_le_ncard complete
    have upper : Paper2.degree X.toSimpleGraph v ≤ Paper2.degree H (some v) := by
      change (X.toSimpleGraph.neighborSet v).ncard ≤ (H.neighborSet (some v)).ncard
      rw [← ncard_image_of_injective (X.toSimpleGraph.neighborSet v) (Option.some_injective _)]
      exact ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact hw)
    exact (degree v.val).trans (lower.trans upper)

end Paper2.HighTangle
