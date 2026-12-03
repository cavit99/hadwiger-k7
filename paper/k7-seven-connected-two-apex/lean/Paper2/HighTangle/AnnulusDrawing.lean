module

public import Paper2.HighTangle.AnnulusGraft
public import Paper2.HighTangle.AnnulusMinimum

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface GM11 GM09.PlanarNests SimpleGraph Set

variable {S : Type} [TopologicalSpace S] [T2Space S]

private abbrev drawingGraph (H : Drawing S) := H.toGraph.toSimpleGraph

private abbrev drawnVertices {H : Drawing S} (C : Drawing S) : Set H.V :=
  Subtype.val ⁻¹' C.V

private noncomputable def drawingWalk {H : Drawing S} {u v : H.V} :
    (drawingGraph H).Walk u v → GraphWalk H.toGraph u.val v.val
  | .nil => .nil u.property
  | .cons h p => .cons (Classical.choose_spec h.2) (drawingWalk p)

omit [T2Space S] in
private theorem drawingWalk_support {H : Drawing S} {u v : H.V} (p : (drawingGraph H).Walk u v) :
    (drawingWalk p).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | @cons u a v h p ih =>
    change u.val :: (drawingWalk p).support = u.val :: p.support.map Subtype.val
    rw [ih]
    rfl

private theorem drawn_simple_path {H : Drawing S} {u v : H.V} (p : (drawingGraph H).Walk u v)
    (hp : p.IsPath) :
    ∃ P : Drawing S, P.IsSubdrawing H ∧ P.IsPathBetween u.val v.val ∧
      P.V = Subtype.val '' walkVertices p := by
  let w := drawingWalk p
  have hw : w.IsSimple := by
    change w.support.Nodup
    rw [drawingWalk_support]
    exact hp.support_nodup.map Subtype.val_injective
  refine ⟨walkDrawing H w, walkDrawing_isSubdrawing .., walkDrawing_isPathBetween H hw, ?_⟩
  rw [walkDrawing_V, drawingWalk_support]
  ext z
  exact List.mem_map

omit [T2Space S] in
private theorem simple_path_of_drawing {H : Drawing S} {u v : S}
    (w : GraphWalk H.toGraph u v) (hw : w.IsSimple) :
    ∃ p : (drawingGraph H).Walk ⟨u, w.mem_vertexSet_of_mem_support w.start_mem_support⟩ ⟨v, w.mem_vertexSet_of_mem_support w.end_mem_support⟩,
      p.IsPath ∧ w.support = p.support.map Subtype.val := by
  induction w with
  | nil hu => exact ⟨.nil, Walk.IsPath.nil, rfl⟩
  | @cons u a v e h p ih =>
    have hnd : (u :: p.support).Nodup := hw
    obtain ⟨q, hq, he⟩ := ih (List.nodup_cons.1 hnd).2
    have hua : u ≠ a := fun h => (List.nodup_cons.1 hnd).1 (h.symm ▸ p.start_mem_support)
    refine ⟨.cons ⟨fun h' => hua (congrArg Subtype.val h'), e, h⟩ q, ?_, ?_⟩
    · apply (Walk.isPath_def _).2
      change (⟨u, h.left_mem⟩ :: q.support).Nodup
      refine List.nodup_cons.2 ⟨fun hu => (List.nodup_cons.1 hnd).1 ?_, hq.support_nodup⟩
      rw [he]
      exact List.mem_map_of_mem hu
    · change u :: p.support = u :: q.support.map Subtype.val
      rw [he]

omit [T2Space S] in
private theorem drawing_vertex_of_point {H C : Drawing S} (hC : C.IsSubdrawing H)
    {x : H.V} (hx : x.val ∈ C.U) : x.val ∈ C.V := by
  by_contra hn
  obtain ⟨e, he, hxe⟩ := C.exists_edge_of_mem hx hn
  exact ((hC.2 he).2.1 hxe).2 x.property

omit [T2Space S] in
private theorem disc_separator_of_drawing {H C K : Drawing S}
    (hC : C.IsSubdrawing H) (hK : K.IsSubdrawing H)
    {D : Set S} (hD : IsClosed D) (hbd : frontier D = C.U)
    (hKconn : IsPreconnected K.U) (hin : (K.U ∩ interior D).Nonempty)
    (hout : (K.U \ D).Nonempty) : (C.V ∩ K.V).Nonempty := by
  by_contra hn
  have hdisV : Disjoint C.V K.V := Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hn)
  have hdisE := disjoint_E_of_disjoint_V hC hK hdisV
  have hdis : Disjoint C.U K.U := by
    rw [Set.disjoint_iff_inter_eq_empty, GM14.U_inter_of_disjoint hC hK hdisE]
    exact Set.disjoint_iff_inter_eq_empty.1 hdisV
  have hcov : K.U ⊆ interior D ∪ Dᶜ := by
    intro z hz
    by_cases h : z ∈ D
    · left
      by_contra hn
      have hf : z ∈ frontier D := by rw [frontier, hD.closure_eq]; exact ⟨h, hn⟩
      exact Set.disjoint_left.1 hdis (hbd ▸ hf) hz
    · exact Or.inr h
  rcases IsPreconnected.subset_or_subset isOpen_interior hD.isOpen_compl
    (disjoint_left.2 fun _ h h' => h' (interior_subset h)) hcov hKconn with hi | ho
  · obtain ⟨z, hz, hzo⟩ := hout
    exact hzo (interior_subset (hi hz))
  · obtain ⟨z, hz, hzi⟩ := hin
    exact ho hz (interior_subset hzi)

private theorem simple_path_crosses_disc {H C : Drawing S} (hC : C.IsSubdrawing H)
    {D : Set S} (hD : IsClosed D) (hbd : frontier D = C.U)
    {u v : H.V} (p : (drawingGraph H).Walk u v) (hp : p.IsPath)
    (hu : u.val ∈ interior D) (hv : v.val ∉ D) :
    (drawnVertices (H := H) C ∩ walkVertices p).Nonempty := by
  obtain ⟨P, hP, hp', hvP⟩ := drawn_simple_path p hp
  obtain ⟨z, hzC, hzP⟩ := disc_separator_of_drawing hC hP hD hbd
    (IsDrawingPath.isPreconnected_U ⟨u.val, v.val, hp'⟩)
    ⟨u.val, P.V_subset_U (path_start_mem hp'), hu⟩
    ⟨v.val, P.V_subset_U (path_start_mem (Drawing.IsPathBetween.symm hp')), hv⟩
  rw [hvP] at hzP
  obtain ⟨z', hz', rfl⟩ := hzP
  exact ⟨z', hzC, hz'⟩

private theorem drawing_disc_boundary {H C : Drawing S} (hC : C.IsSubdrawing H)
    {D : Set S} (hD : IsClosed D) (hbd : frontier D = C.U) :
    boundary (drawingGraph H) (Subtype.val ⁻¹' interior D) ⊆ drawnVertices (H := H) C := by
  rintro v ⟨hv, u, hu, hvu⟩
  by_contra hnv
  have hvD : v.val ∉ D := by
    intro hv'
    apply hnv
    apply drawing_vertex_of_point hC
    rw [← hbd, frontier, hD.closure_eq]
    exact ⟨hv', hv⟩
  have hp := hvu.symm.isPath_toWalk
  obtain ⟨w, hw, hw'⟩ := simple_path_crosses_disc hC hD hbd hvu.symm.toWalk hp hu hvD
  change w ∈ [u, v] at hw'
  rcases List.mem_cons.1 hw' with rfl | hw'
  · change w.val ∈ C.V at hw
    have hfront : w.val ∈ frontier D := hbd.symm ▸ C.V_subset_U hw
    rw [frontier] at hfront
    exact hfront.2 hu
  · have he : w = v := List.mem_singleton.1 hw'
    exact hnv (he ▸ hw)


private theorem support_take_index {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {r : ℕ} (hr : r ≤ p.length) {v : V} (hv : v ∈ (p.take r).support) :
    ∃ j ≤ r, p.getVert j = v := by
  rw [Walk.support_take] at hv
  obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.1 hv
  have hj' : j ≤ r := by rw [List.length_take] at hj; omega
  exact ⟨j, hj', (p.getVert_eq_support_getElem (hj'.trans hr)).trans (List.getElem_take ▸ hvj)⟩

private theorem support_drop_index {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {r : ℕ} (hr : r ≤ p.length) {v : V} (hv : v ∈ (p.drop r).support) :
    ∃ j, r ≤ j ∧ j ≤ p.length ∧ p.getVert j = v := by
  rw [Walk.drop_support_eq_support_drop_min, min_eq_left hr] at hv
  obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.1 hv
  have hj' : r + j ≤ p.length := by rw [List.length_drop, Walk.length_support] at hj; omega
  refine ⟨r + j, by omega, hj', ?_⟩
  rw [p.getVert_eq_support_getElem hj']
  exact (List.getElem_drop ..).symm.trans hvj

/-- Section 2, Lemma 2.2. An unlabelled linkage through a nested annulus
can be rerouted with the same terminal sets and with a path intersection
at each of the surviving rings. The input terminals on the inner side
may be anywhere strictly inside the first circuit. -/
theorem nested_annulus_rerouting [ConnectedSpace S]
    (dkw : DKW2012_5_1) (hS : IsClosedSurface S) {H : Drawing S}
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hH : H.U ⊆ Δ)
    {t s : ℕ} (ht : 0 < t)
    (R : Fin (t + s + 3) → Drawing S)
    (hRN : IsDiscNest H Δ (R 0) (R (Fin.last (t + s + 2))) R)
    (hRbd : ∀ j, Disjoint (R j).U (discBd Δ))
    (hRcard : ∀ j, 2 ≤ (R j).V.ncard)
    (X Y : Fin t ↪ H.V)
    (hX : ∀ i, (X i).val ∈ interior (GM14.discIns Δ (R 0)))
    (hY : H.U ∩ discBd Δ = range (Subtype.val ∘ Y))
    (P₀ : SourceLinkage H.toGraph.toSimpleGraph (range X) (range Y))
    (hP₀ : Function.Bijective (fun x : range X => (⟨P₀.finish x, P₀.finish_mem x⟩ : range Y))) :
    ∃ (C : Fin s → Drawing S) (P : Fin t → Drawing S) (Y' : Fin t ↪ S),
      (∀ j, (C j).IsSubdrawing H ∧ (C j).IsCircuit ∧
        (C j).U ⊆ Δ \ discBd Δ ∧
        GM14.discIns Δ (R 0) ⊆ GM14.discIns Δ (C j) \ (C j).U) ∧
      (Pairwise fun i j => Disjoint (C i).V (C j).V) ∧
      (Monotone fun j => GM14.discIns Δ (C j)) ∧ range Y' = range (Subtype.val ∘ Y) ∧
      (∀ i, (P i).IsSubdrawing H ∧ (P i).IsPathBetween (X i).val (Y' i)) ∧
      (Pairwise fun i j => Disjoint (P i).V (P j).V) ∧
      ∀ i j, IsDrawingPath (Drawing.inf H (C j) (P i)) := by
  classical
  let _ : Finite ↥H.V := H.finite_V.to_subtype
  let K : SimpleGraph H.V := {
    Adj := fun u v => u ≠ v ∧ ∃ i e, e ∈ (R i).E ∧ H.toGraph.IsLink e u.val v.val
    symm := ⟨fun _ _ ⟨hne, i, e, he, h⟩ => ⟨hne.symm, i, e, he, h.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hKG : K ≤ drawingGraph H := fun _ _ ⟨hne, _, e, _, h⟩ => ⟨hne, e, h⟩
  have hRingConn (i) : (K.induce (drawnVertices (H := H) (R i))).Connected := by
    let D := R i
    have hD : D.IsSubdrawing H := (hRN.1 i).1
    have hDC : D.IsCircuit := (hRN.1 i).2.1
    have hDconn : (drawingGraph D).Connected := by
      have hne : Nonempty ↥D.V := by
        obtain ⟨z, W, _, _, hV, _⟩ := hDC
        exact ⟨⟨z, hV.symm ▸ W.start_mem_support⟩⟩
      refine @SimpleGraph.Connected.mk ↥D.V (drawingGraph D) ?_ hne
      intro u v
      obtain ⟨w, hw, _⟩ := exists_simple_walk_in_circuit hDC (N := D) ⟨Subset.rfl, Subset.rfl⟩ u.property v.property
      obtain ⟨p, _, _⟩ := simple_path_of_drawing w hw
      exact p.reachable
    let inc : drawingGraph D →g K.induce (drawnVertices D) := {
      toFun := fun v => ⟨⟨v.val, hD.1 v.property⟩, v.property⟩
      map_rel' := fun {u v} ⟨hne, e, h⟩ =>
        ⟨fun heq => hne (Subtype.ext (congrArg (Subtype.val : H.V → S) heq)), i, e, h.1, (hD.isLink_iff h.1).1 h⟩ }
    exact hDconn.map inc (fun v => ⟨⟨v.val.val, v.property⟩, rfl⟩)
  have hRingSupport (i) : drawnVertices (H := H) (R i) ⊆ K.support := by
    intro v hv
    obtain ⟨w, hw, hvw⟩ : ∃ w ∈ (R i).V, w ≠ v.val := by
      by_contra! h
      have h' : (R i).V ⊆ {v.val} := fun z hz => h z hz
      have hle := Set.ncard_le_ncard h' (finite_singleton _)
      rw [ncard_singleton] at hle
      have := hRcard i
      omega
    let w' : H.V := ⟨w, (hRN.1 i).1.1 hw⟩
    obtain ⟨p⟩ := (hRingConn i).preconnected ⟨v, hv⟩ ⟨w', hw⟩
    let inc : K.induce (drawnVertices (R i)) →g K := (SimpleGraph.Embedding.induce _).toHom
    exact mem_support_of_reachable (fun h => hvw (congrArg Subtype.val h.symm)) (p.map inc).reachable
  let inside (i : Fin (t + s + 3)) := GM14.discIns Δ (R i)
  have hProps (i) := hRN.disc_props hS hΔ i
  have hInside (i) : interior (inside i) = inside i \ (R i).U := by
    rw [← (hProps i).2.2.2.1, frontier, (hProps i).2.2.2.2.1.closure_eq]
    exact (sdiff_sdiff_eq_self interior_subset).symm
  have hInterior {i j : Fin (t + s + 3)} (hij : i < j) : (inside i) ⊆ interior (inside j) := by
    rw [hInside]
    exact (hRN.discIns_subset_diff hS hΔ hij).2
  have hRootInside (i) {v : H.V} (hv : v ∈ range X) : v.val ∈ interior (inside i) := by
    obtain ⟨k, rfl⟩ := hv
    by_cases hi : i = 0
    · simpa [hi] using hX k
    · exact hInterior (Fin.pos_iff_ne_zero.2 hi) (interior_subset (hX k))
  have hYOut (i) {v : H.V} (hv : v ∈ range Y) : v.val ∉ inside i := by
    intro hvI
    have hvBd : v.val ∈ discBd Δ := by
      apply (show v.val ∈ H.U ∩ discBd Δ from hY.symm ▸ ?_).2
      obtain ⟨k, rfl⟩ := hv
      exact ⟨k, rfl⟩
    by_cases hvR : v.val ∈ (R i).U
    · exact Set.disjoint_left.1 (hRbd i) hvR hvBd
    · have hInt : v.val ∈ interior Δ := interior_mono (hProps i).1
        (hInside i ▸ ⟨hvI, hvR⟩)
      rw [← GM14.IsClosedDisc.frontier_eq_discBd hS hΔ, frontier] at hvBd
      exact hvBd.2 hInt
  have hReach (P : SourceLinkage (drawingGraph H) (range X) (range Y))
      (v : H.V) (hv : v ∈ K.support) :
      ∃ x : range X, ∃ u ∈ (P.walk x).support, K.Reachable v u := by
    obtain ⟨w, _, i, e, he, h⟩ := hv
    let x : range X := ⟨X ⟨0, ht⟩, mem_range_self _⟩
    obtain ⟨u, hui, hu⟩ := simple_path_crosses_disc (hRN.1 i).1
      (hProps i).2.2.2.2.1 (hProps i).2.2.2.1
      (P.walk x) (P.isPath x) (hRootInside i x.property) (hYOut i (P.finish_mem x))
    let inc : K.induce (drawnVertices (R i)) →g K := (SimpleGraph.Embedding.induce _).toHom
    obtain ⟨p⟩ := (hRingConn i).preconnected ⟨v, ((hRN.1 i).1.isLink_iff he).2 h |>.2.1⟩ ⟨u, hui⟩
    exact ⟨x, u, hu, (p.map inc).reachable⟩
  have hNoTerm (v : H.V) (hv : v ∈ range X ∪ range Y) (u : H.V) (h : K.Adj v u) : False := by
    obtain ⟨_, i, e, he, hl⟩ := h
    have hv' := (((hRN.1 i).1.isLink_iff he).2 hl).2.1
    rcases hv with hv | hv
    · have hin := hRootInside i hv
      rw [hInside] at hin
      exact hin.2 ((R i).V_subset_U hv')
    · exact hYOut i hv ((hProps i).2.2.2.2.2 ((R i).V_subset_U hv'))
  have hxcard : (range X).ncard = t := by simp [ncard_range_of_injective X.injective]
  let middle (i : Fin ((range X).ncard + 2)) : Fin (t + s + 3) :=
    ⟨i.val + 1, by have := i.isLt; omega⟩
  let C' := fun i => drawnVertices (H := H) (R (middle i))
  let I' := fun i => (Subtype.val : H.V → S) ⁻¹' interior (inside (middle i))
  have zone (i : Fin (t + s + 3)) (u v : H.V) (h : K.Adj u v) :
      (u ∈ drawnVertices (R i) ↔ v ∈ drawnVertices (R i)) ∧
      (u.val ∈ interior (inside i) ↔ v.val ∈ interior (inside i)) := by
    obtain ⟨_, j, e, he, hl⟩ := h
    have h' := ((hRN.1 j).1.isLink_iff he).2 hl
    have same (w : H.V) (hw : w.val ∈ (R j).V) :
        (w ∈ drawnVertices (R i) ↔ j = i) ∧ (w.val ∈ interior (inside i) ↔ j < i) := by
      refine ⟨⟨fun hw' => ?_, fun h => h ▸ hw⟩, ⟨fun hw' => ?_, fun h => ?_⟩⟩
      · by_contra h
        exact Set.disjoint_left.1 (hRN.2.1 h) hw hw'
      · by_contra h
        have hle : i ≤ j := le_of_not_gt h
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Set.disjoint_left.1 (hRN.discIns_subset_diff hS hΔ hlt).1
            (interior_subset hw') ((R j).V_subset_U hw)
        · exact (hInside i ▸ hw').2 ((R i).V_subset_U hw)
      · exact hInterior h ((hProps j).2.2.2.2.2 ((R j).V_subset_U hw))
    exact ⟨(same u h'.2.1).1.trans (same v h'.2.2.1).1.symm,
      (same u h'.2.1).2.trans (same v h'.2.2.1).2.symm⟩
  obtain ⟨P, hP, hNo⟩ := exists_annular_linkage_without_return (V := ↥H.V) (G := drawingGraph H) dkw P₀ hP₀ K.edgeSet
    (fun _ h => edgeSet_mono hKG h)
    (by rw [fromEdgeSet_edgeSet]; exact fun P _ => hReach P)
    (by rw [fromEdgeSet_edgeSet]; exact hNoTerm) C' I'
    (by rw [fromEdgeSet_edgeSet]; exact fun i => hRingConn (middle i))
    (by rw [fromEdgeSet_edgeSet]; exact fun i => hRingSupport (middle i))
    (by
      intro i j hne
      apply (hRN.2.1 ?_).preimage _
      intro h
      apply hne
      apply Fin.ext
      have he := congrArg Fin.val h
      change i.val + 1 = j.val + 1 at he
      omega)
    (by
      intro i
      refine Set.disjoint_left.2 fun v hv hw => ?_
      change v.val ∈ interior (inside (middle i)) at hv
      exact (hInside (middle i) ▸ hv).2 ((R (middle i)).V_subset_U hw))
    (fun i => drawing_disc_boundary (hRN.1 (middle i)).1 (hProps (middle i)).2.2.2.2.1
      (hProps (middle i)).2.2.2.1)
    (fun i _ h => hRootInside (middle i) h)
    (by
      intro i
      refine Set.disjoint_left.2 fun v hv hs => ?_
      exact hYOut (middle i) hv (hs.elim (fun h => interior_subset (show v.val ∈ interior (inside (middle i)) from h)) (fun hc =>
        (hProps (middle i)).2.2.2.2.2 ((R (middle i)).V_subset_U hc))))
    (by rw [fromEdgeSet_edgeSet]; exact fun i => zone (middle i))
  let x (i : Fin t) : range X := ⟨X i, mem_range_self i⟩
  let p (i : Fin t) := P.walk (x i)
  let cut (i : Fin t) : ℕ := Nat.findGreatest
    (fun j => ((p i).getVert j).val ∈ (R 0).V) (p i).length
  have hCut (i : Fin t) : cut i ≤ (p i).length := Nat.findGreatest_le _
  have hCutMem (i : Fin t) : ((p i).getVert (cut i)).val ∈ (R 0).V := by
    obtain ⟨u, hu, hp⟩ := simple_path_crosses_disc (hRN.1 0).1
      (hProps 0).2.2.2.2.1 (hProps 0).2.2.2.1 (p i) (P.isPath (x i))
      (hX i) (hYOut 0 (P.finish_mem (x i)))
    obtain ⟨j, he, hj⟩ := Walk.mem_support_iff_exists_getVert.1 hp
    exact Nat.findGreatest_spec (P := fun j => ((p i).getVert j).val ∈ (R 0).V) hj
      (show ((p i).getVert j).val ∈ (R 0).V by rw [he]; exact hu)
  have hfibre (i : Fin t) (j : ℕ) (hj : cut i ≤ j) (hjp : j ≤ (p i).length)
      (hm : ((p i).getVert j).val ∈ (R 0).V) : j = cut i :=
    le_antisymm (Nat.le_findGreatest hjp hm) hj
  let gateV (i : Fin t) := (p i).getVert (cut i)
  have hXinj : Function.Injective x := fun _ _ h => X.injective (congrArg Subtype.val h)
  have hgateinj : Function.Injective (Subtype.val ∘ gateV) := by
    intro a b h
    by_contra hn
    have hb : gateV b ∈ (p b).support := (p b).getVert_mem_support _
    have he : gateV a = gateV b := Subtype.ext h
    exact Set.disjoint_left.1 (P.disjoint (hXinj.ne hn))
      (show gateV a ∈ (p a).support from (p a).getVert_mem_support _) (he.symm ▸ hb)
  let gate : Fin t ↪ S := ⟨Subtype.val ∘ gateV, hgateinj⟩
  let start : Fin t ↪ S := ⟨Subtype.val ∘ X, Subtype.val_injective.comp X.injective⟩
  let finish : Fin t ↪ S :=
    ⟨fun i => (P.finish (x i)).val, fun _ _ h => hXinj (hP.1 (Subtype.ext (Subtype.ext h)))⟩
  have hfinish : range finish = range (Subtype.val ∘ Y) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := P.finish_mem (x i)
      exact ⟨j, congrArg Subtype.val hj⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨u, he⟩ := hP.2 ⟨Y i, mem_range_self i⟩
      obtain ⟨k, hk⟩ := u.property
      exact ⟨k, congrArg (fun u : range Y => u.val.val)
        ((congrArg (fun a : range X => (⟨P.finish a, P.finish_mem a⟩ : range Y)) (Subtype.ext hk)).trans he)⟩
  choose F hFH hFP hFV using fun i => drawn_simple_path ((p i).take (cut i)) ((P.isPath (x i)).take _)
  choose T hTH hTP hTV using fun i => drawn_simple_path ((p i).drop (cut i)) ((P.isPath (x i)).drop _)
  have Findex (i : Fin t) {v : S} (hv : v ∈ (F i).V) :
      ∃ j ≤ cut i, ((p i).getVert j).val = v := by
    obtain ⟨w, hw, hw'⟩ := (hFV i).subset hv
    obtain ⟨j, hj, he⟩ := support_take_index (p i) (hCut i) hw
    exact ⟨j, hj, (congrArg Subtype.val he).trans hw'⟩
  have Tindex (i : Fin t) {v : S} (hv : v ∈ (T i).V) :
      ∃ j, cut i ≤ j ∧ j ≤ (p i).length ∧ ((p i).getVert j).val = v := by
    obtain ⟨w, hw, hw'⟩ := (hTV i).subset hv
    obtain ⟨j, hj, hlen, he⟩ := support_drop_index (p i) (hCut i) hw
    exact ⟨j, hj, hlen, (congrArg Subtype.val he).trans hw'⟩
  have hSep (i j : Fin t) (hne : i ≠ j) {v : S} (a b : ℕ)
      (ha : ((p i).getVert a).val = v) (hb : ((p j).getVert b).val = v) : False :=
    Set.disjoint_left.1 (P.disjoint (hXinj.ne hne)) ((p i).getVert_mem_support a)
      (Subtype.ext (hb.trans ha.symm) ▸ (p j).getVert_mem_support b)
  let keep (j : Fin (s + 1)) : Fin (t + s + 3) :=
    if h : j.val = 0 then 0 else ⟨t + 2 + j.val, by omega⟩
  have hkeep0 : keep 0 = 0 := by simp [keep]
  have hkeep_lt {j : Fin (s + 1)} (hj : 0 < j.val) (i : Fin ((range X).ncard + 2)) : middle i < keep j := by
    change i.val + 1 < (keep j).val
    simp only [keep, dite_eq_right hj.ne']
    have := i.isLt
    omega
  have keepStrict : StrictMono keep := by
    intro i j hij
    have hh : i.val < j.val := hij
    change (keep i).val < (keep j).val
    have hj : j.val ≠ 0 := by omega
    by_cases hi : i.val = 0
    · simp only [keep, dite_eq_left hi, dite_eq_right hj]
      change 0 < t + 2 + j.val
      omega
    · simp only [keep, dite_eq_right hi, dite_eq_right hj]
      change t + 2 + i.val < t + 2 + j.val
      omega
  have hFC (i : Fin t) (j : Fin (s + 1)) (hj : 0 < j.val) : Disjoint (F i).U (R (keep j)).U := by
    have hV : Disjoint (F i).V (R (keep j)).V := by
      refine Set.disjoint_left.2 ?_
      intro v hvF hvR
      obtain ⟨k, hk, he⟩ := Findex i hvF
      have hkl : k < cut i := by
        by_contra hn
        have hk' : k = cut i := by omega
        subst k
        have hn₀ : (0 : Fin (t + s + 3)) ≠ keep j :=
          (lt_of_le_of_lt (Fin.zero_le _) (hkeep_lt hj 0)).ne
        exact (Set.disjoint_left.1 (hRN.2.1 hn₀) (hCutMem i) (he.symm ▸ hvR)).elim
      apply hNo (x i) k (cut i) hkl (hCut i)
      · intro u hs
        have hvOutside : v ∉ inside (middle u) := fun h =>
          Set.disjoint_left.1 (hRN.discIns_subset_diff hS hΔ (hkeep_lt hj u)).1 h
            ((R (keep j)).V_subset_U hvR)
        have hpInside : ((p i).getVert k).val ∈ inside (middle u) :=
          hs.elim (fun h => interior_subset (show ((p i).getVert k).val ∈ interior (inside (middle u)) from h))
            (fun hc => (hProps (middle u)).2.2.2.2.2 ((R (middle u)).V_subset_U hc))
        exact hvOutside (he ▸ hpInside)
      · intro u
        have hlt : (0 : Fin (t + s + 3)) < middle u := by change 0 < u.val + 1; omega
        exact hInterior hlt ((hProps 0).2.2.2.2.2 ((R 0).V_subset_U (hCutMem i)))
    rwa [Set.disjoint_iff_inter_eq_empty, GM14.U_inter_of_disjoint (hFH i) (hRN.1 (keep j)).1
      (disjoint_E_of_disjoint_V (hFH i) (hRN.1 (keep j)).1 hV), ← Set.disjoint_iff_inter_eq_empty]
  have hGates (i : Fin t) : gate i ∈ (R (keep 0)).V ∧ (T i).V ∩ (R (keep 0)).V = {gate i} := by
    rw [hkeep0]
    exact ⟨hCutMem i, subset_antisymm (fun v ⟨hv, hvR⟩ => by
      obtain ⟨j, hj, hlen, he⟩ := Tindex i hv
      exact (he.symm.trans (congrArg (fun k => ((p i).getVert k).val) (hfibre i j hj hlen (he.symm ▸ hvR)))))
      (fun _ h => (show _ = gate i from h).symm ▸ ⟨path_start_mem (hTP i), hCutMem i⟩)⟩
  have hFT (i j : Fin t) : (F i).V ∩ (T j).V ⊆ {gate i} ∩ {gate j} := by
    rintro v ⟨hvF, hvT⟩
    obtain ⟨k, hk, he⟩ := Findex i hvF
    obtain ⟨l, hl, hlp, he'⟩ := Tindex j hvT
    by_cases hne : i = j
    · subst j
      have hkl := (P.isPath (x i)).getVert_injOn (hk.trans (hCut i)) hlp (Subtype.ext (he.trans he'.symm))
      have hcut : k = cut i := by omega
      exact ⟨he.symm.trans (congrArg (fun k => ((p i).getVert k).val) hcut),
        he.symm.trans (congrArg (fun k => ((p i).getVert k).val) hcut)⟩
    · exact (hSep i j hne k l he he').elim
  rw [← hfinish] at hY
  obtain ⟨C, Q, Y', hC, hCdis, hCnest, hY', hQ, hQdis, hQP⟩ := reroute_annulus_from_clean_prefixes
    hS hΔ ht (R ∘ keep) F T start gate finish hY (fun i => hRN.1 (keep i))
    (fun i => hRbd (keep i)) (fun i j hne => hRN.2.1 (keepStrict.injective.ne hne))
    (hRN.2.2.1.comp keepStrict.monotone)
    (fun i => ⟨hFH i, hFP i⟩) (fun i => ⟨hTH i, hTP i, (hTH i).U_subset.trans hH⟩) hGates
    (fun i j hne => Set.disjoint_left.2 (fun v hi hj => by
      obtain ⟨a, _, ha⟩ := Findex i hi
      obtain ⟨b, _, hb⟩ := Findex j hj
      exact hSep i j hne a b ha hb))
    (fun i j hne => Set.disjoint_left.2 (fun v hi hj => by
      obtain ⟨a, _, _, ha⟩ := Tindex i hi
      obtain ⟨b, _, _, hb⟩ := Tindex j hj
      exact hSep i j hne a b ha hb)) hFT hFC
  exact ⟨C, Q, Y', fun j => by simpa only [Function.comp_apply, hkeep0] using hC j,
    hCdis, hCnest, hY'.trans hfinish, hQ, hQdis, hQP⟩


/-- Lemma 2.2 with the initial linkage given as drawn paths. Each new
circuit bounds a disc containing the smaller disc in its interior. -/
theorem annulus [ConnectedSpace S] (dkw : DKW2012_5_1) (hS : IsClosedSurface S)
    {H : Drawing S} {Δ Δ₀ : Set S} (hΔ : IsClosedDisc Δ) (hH : H.U ⊆ Δ)
    {t s : ℕ} (ht : 0 < t) (R : Fin (t + s + 3) → Drawing S)
    (hRN : IsDiscNest H Δ (R 0) (R (Fin.last (t + s + 2))) R)
    (hRbd : ∀ j, Disjoint (R j).U (discBd Δ))
    (hRcard : ∀ j, 2 ≤ (R j).V.ncard)
    (hInner : Δ₀ ⊆ GM14.discIns Δ (R 0))
    (X Y : Fin t ↪ S) (hX : ∀ i, X i ∈ interior Δ₀) (hY : H.U ∩ discBd Δ = range Y)
    (P₀ : Fin t → Drawing S)
    (hP : ∀ i, (P₀ i).IsSubdrawing H ∧ (P₀ i).IsPathBetween (X i) (Y i))
    (hPdis : Pairwise fun i j => Disjoint (P₀ i).V (P₀ j).V) :
    ∃ (C : Fin s → Drawing S) (P : Fin t → Drawing S) (Y' : Fin t ↪ S),
      (∀ j, (C j).IsSubdrawing H ∧ (C j).IsCircuit ∧ (C j).U ⊆ Δ \ discBd Δ ∧
        Δ₀ ⊆ interior (GM14.discIns Δ (C j))) ∧
      (Pairwise fun i j => Disjoint (C i).V (C j).V) ∧
      (Monotone fun j => GM14.discIns Δ (C j)) ∧ range Y' = range Y ∧
      (∀ i, (P i).IsSubdrawing H ∧ (P i).IsPathBetween (X i) (Y' i)) ∧
      (Pairwise fun i j => Disjoint (P i).V (P j).V) ∧
      ∀ i j, IsDrawingPath (Drawing.inf H (C j) (P i)) := by
  classical
  let start : Fin t ↪ H.V := ⟨fun i => ⟨X i, (hP i).1.1 (path_start_mem (hP i).2)⟩,
    fun _ _ h => X.injective (congrArg Subtype.val h)⟩
  let finish : Fin t ↪ H.V :=
    ⟨fun i => ⟨Y i, (hP i).1.1 (path_start_mem (Drawing.IsPathBetween.symm (hP i).2))⟩,
      fun _ _ h => Y.injective (congrArg Subtype.val h)⟩
  have walks (i : Fin t) : ∃ p : (drawingGraph H).Walk (start i) (finish i),
      p.IsPath ∧ (P₀ i).V = Subtype.val '' walkVertices p := by
    obtain ⟨p, hp, hV, _⟩ := (hP i).2
    obtain ⟨w, hw, _⟩ := (hP i).1.exists_walk_up p
    have hwSimple : w.IsSimple := by
      change w.support.Nodup
      rw [hw]
      exact hp
    obtain ⟨q, hq, hqs⟩ := simple_path_of_drawing w hwSimple
    refine ⟨q, hq, ?_⟩
    rw [hV, ← hw, hqs]
    ext v
    exact List.mem_map
  choose p hp hsupport using walks
  let ex := Equiv.ofInjective start start.injective
  let ey := Equiv.ofInjective finish finish.injective
  have eqStart (x : range start) : start (ex.symm x) = x.val :=
    congrArg Subtype.val (ex.apply_symm_apply x)
  let base : SourceLinkage (drawingGraph H) (range start) (range finish) := {
    finish := fun x => finish (ex.symm x)
    finish_mem := fun x => mem_range_self (ex.symm x)
    walk := fun x => (p (ex.symm x)).copy (eqStart x) rfl
    isPath := fun x => ((p (ex.symm x)).isPath_copy (eqStart x) rfl).2 (hp (ex.symm x))
    disjoint := fun u v h => Set.disjoint_left.2 fun z hu hv => by
      change z ∈ ((p (ex.symm u)).copy (eqStart u) rfl).support at hu
      change z ∈ ((p (ex.symm v)).copy (eqStart v) rfl).support at hv
      have hu' : z ∈ (p (ex.symm u)).support := Walk.support_copy _ _ _ ▸ hu
      have hv' : z ∈ (p (ex.symm v)).support := Walk.support_copy _ _ _ ▸ hv
      have hu'' : z.val ∈ Subtype.val '' walkVertices (p (ex.symm u)) := ⟨z, hu', rfl⟩
      have hv'' : z.val ∈ Subtype.val '' walkVertices (p (ex.symm v)) := ⟨z, hv', rfl⟩
      rw [← hsupport] at hu'' hv''
      exact Set.disjoint_left.1 (hPdis (ex.symm.injective.ne h)) hu'' hv'' }
  obtain ⟨C, P, Y', hC, hCdis, hCnest, hY', hP', hP'dis, hi⟩ := nested_annulus_rerouting
    dkw hS hΔ hH ht R hRN hRbd hRcard start finish
    (fun i => interior_mono hInner (hX i)) hY base (ey.bijective.comp ex.symm.bijective)
  refine ⟨C, P, Y', fun j => ⟨(hC j).1, (hC j).2.1, (hC j).2.2.1, ?_⟩,
    hCdis, hCnest, hY', hP', hP'dis, hi⟩
  have hΔC := (GM14.discIns_spec hΔ (hC j).2.1 ((hC j).2.2.1.trans sdiff_subset)).1.2
  have hcl : IsClosed (GM14.discIns Δ (C j)) := hΔC.1.isCompact.isClosed
  have hf := (GM14.IsClosedDisc.frontier_eq_discBd hS hΔC.1).trans hΔC.2
  have he : interior (GM14.discIns Δ (C j)) = GM14.discIns Δ (C j) \ (C j).U := by
    rw [← hf, frontier, hcl.closure_eq]
    exact (sdiff_sdiff_eq_self interior_subset).symm
  exact (hInner.trans (hC j).2.2.2).trans he.symm.subset


omit [T2Space S] in
private theorem connected_set_avoiding_disc_frontier {D A : Set S} (hD : IsClosed D)
    (hA : IsPreconnected A) (hDis : Disjoint A (frontier D)) :
    A ⊆ interior D ∨ A ⊆ Dᶜ := by
  apply IsPreconnected.subset_or_subset isOpen_interior hD.isOpen_compl
    (Set.disjoint_left.2 fun _ hx hy => hy (interior_subset hx)) _ hA
  intro x hx
  by_cases hi : x ∈ D
  · left
    by_contra hn
    apply Set.disjoint_left.1 hDis hx
    rw [frontier, hD.closure_eq]
    exact ⟨hi, hn⟩
  · exact Or.inr hi

private theorem proper_drawn_rung {H C D P : Drawing S}
    (hC : C.IsSubdrawing H) (hD : D.IsSubdrawing H) (hP : P.IsSubdrawing H)
    {A B : Set S} (hA : IsClosed A) (hB : IsClosed B)
    (haC : frontier A = C.U) (hbD : frontier B = D.U) (hAB : A ⊆ interior B)
    {a b : S} (hp : P.IsPathBetween a b) (ha : a ∈ interior A) (hb : b ∉ B) :
    ∃ v ∈ C.V, ∃ w ∈ D.V, ∃ Q : Drawing S,
      Q.IsSubdrawing P ∧ Q.IsPathBetween v w ∧ v ≠ w ∧
      Q.U ∩ C.U = {v} ∧ Q.U ∩ D.U = {w} ∧ Q.U \ {v, w} ⊆ interior B \ A := by
  obtain ⟨W, hW, hWV, _⟩ := id hp
  obtain ⟨z, hzD, hzP⟩ := disc_separator_of_drawing hD hP hB hbD
    (IsDrawingPath.isPreconnected_U ⟨a, b, hp⟩)
    ⟨a, P.V_subset_U (path_start_mem hp), hAB (interior_subset ha)⟩
    ⟨b, P.V_subset_U (path_start_mem (Drawing.IsPathBetween.symm hp)), hb⟩
  obtain ⟨w, hw, L, M, hSplit, hFirst⟩ :=
    exists_first_hit_split W ⟨z, (show z ∈ {x | x ∈ W.support} from hWV ▸ hzP), hzD⟩
  have hL := (isSimple_of_append (hSplit ▸ hW)).1
  have hLpath : (walkDrawing P L).IsPathBetween a w := walkDrawing_isPathBetween P hL
  have hwB : w ∈ frontier B := hbD.symm ▸ D.V_subset_U hw
  have hwA : w ∉ A := fun h => hwB.2 (hAB h)
  obtain ⟨z', hzC, hzL⟩ := disc_separator_of_drawing hC ((walkDrawing_isSubdrawing P L).trans hP)
    hA haC (IsDrawingPath.isPreconnected_U ⟨a, w, hLpath⟩)
    ⟨a, (walkDrawing P L).V_subset_U (path_start_mem hLpath), ha⟩
    ⟨w, (walkDrawing P L).V_subset_U (path_start_mem (Drawing.IsPathBetween.symm hLpath)), hwA⟩
  have hzRev : z' ∈ L.reverse.support := by
    rw [GraphWalk.support_reverse, List.mem_reverse]
    exact (show z' ∈ {x | x ∈ L.support} from walkDrawing_V P L ▸ hzL)
  have hLRev : L.reverse.IsSimple := hL.reverse
  obtain ⟨v, hv, N, O, hSplit', hLast⟩ := exists_first_hit_split L.reverse ⟨z', hzRev, hzC⟩
  have hN := (isSimple_of_append (hSplit' ▸ hLRev)).1
  let Q := walkDrawing P N
  have hQP : Q.IsSubdrawing P := walkDrawing_isSubdrawing P N
  have hQH := hQP.trans hP
  have hQrev : Q.IsPathBetween w v := walkDrawing_isPathBetween P hN
  have hQ := Drawing.IsPathBetween.symm hQrev
  have hVC : Q.V ∩ C.V = {v} := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx, hxC⟩
      exact hLast x (show x ∈ {x | x ∈ N.support} from walkDrawing_V P N ▸ hx) hxC
    · rintro x (rfl : x = v)
      exact ⟨path_start_mem hQ, hv⟩
  have hVD : Q.V ∩ D.V = {w} := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx, hxD⟩
      have hx' : x ∈ {x | x ∈ N.support} := walkDrawing_V P N ▸ hx
      have hxr : x ∈ L.reverse.support := hSplit'.symm ▸ (GraphWalk.mem_support_append N O).2 (Or.inl hx')
      rw [GraphWalk.support_reverse, List.mem_reverse] at hxr
      exact hFirst x hxr hxD
    · rintro x (rfl : x = w)
      exact ⟨path_start_mem hQrev, hw⟩
  have hvA : v ∈ frontier A := haC.symm ▸ C.V_subset_U hv
  have hvA' : v ∈ A := hA.frontier_subset hvA
  have hvw : v ≠ w := fun he => hwA (he ▸ hvA')
  have hc := path_meets_at_start hQH hC hQ hVC
  have hd := path_meets_at_start hQH hD hQrev hVD
  have hClosed_side₁ : Q.U \ {w} ⊆ interior B := by
    have hLine : IsLineWithEnds Q.U w v := GM14.isLine_of_isPathBetween hQrev hvw.symm
    have hDis : Disjoint (Q.U \ {w}) (frontier B) := by
      refine Set.disjoint_left.2 ?_
      intro x hx hxb
      exact hx.2 (hd.subset ⟨hx.1, hbD ▸ hxb⟩)
    have hSide := GraphMinor.GM09.PlanarNests.IsLineWithEnds.isPreconnected_diff_left hLine hvw.symm
    rcases connected_set_avoiding_disc_frontier hB hSide.1 hDis with hi | ho
    · exact hi
    · exact (ho hSide.2 (interior_subset (hAB hvA'))).elim
  have hClosed_side₂ : Q.U \ {v} ⊆ Aᶜ := by
    have hLine : IsLineWithEnds Q.U v w := GM14.isLine_of_isPathBetween hQ hvw
    have hDis : Disjoint (Q.U \ {v}) (frontier A) := by
      refine Set.disjoint_left.2 ?_
      intro x hx hxa
      exact hx.2 (hc.subset ⟨hx.1, haC ▸ hxa⟩)
    have hSide := GraphMinor.GM09.PlanarNests.IsLineWithEnds.isPreconnected_diff_left hLine hvw
    rcases connected_set_avoiding_disc_frontier hA hSide.1 hDis with hi | ho
    · exact (hwA (interior_subset (hi hSide.2))).elim
    · exact ho
  exact ⟨v, hv, w, hw, Q, hQP, hQ, hvw, hc, hd, fun _ hx =>
    ⟨hClosed_side₁ ⟨hx.1, fun h => hx.2 (Or.inr h)⟩,
      hClosed_side₂ ⟨hx.1, fun h => hx.2 (Or.inl h)⟩⟩⟩

/-- Extract disjoint rungs for Lemma 4.8 from a family of paths crossing
two nested rims. Each rung stays in its original path and its interior
lies strictly between the rims. -/
theorem extract_annular_rungs {H C D : Drawing S}
    (hC : C.IsSubdrawing H) (hD : D.IsSubdrawing H)
    {A B : Set S} (hA : IsClosed A) (hB : IsClosed B)
    (haC : frontier A = C.U) (hbD : frontier B = D.U) (hAB : A ⊆ interior B)
    {ι : Type} (P : ι → Drawing S) (a b : ι → S)
    (hP : ∀ i, (P i).IsSubdrawing H ∧ (P i).IsPathBetween (a i) (b i))
    (hDis : Pairwise fun i j => Disjoint (P i).V (P j).V)
    (ha : ∀ i, a i ∈ interior A) (hb : ∀ i, b i ∉ B) :
    ∃ (Q : ι → Drawing S) (v w : ι ↪ S),
      (∀ i, (Q i).IsSubdrawing (P i) ∧ (Q i).IsPathBetween (v i) (w i) ∧
        v i ∈ C.V ∧ w i ∈ D.V ∧ (Q i).U ∩ C.U = {v i} ∧ (Q i).U ∩ D.U = {w i} ∧
        (Q i).U \ {v i, w i} ⊆ interior B \ A) ∧
      Pairwise fun i j => Disjoint (Q i).V (Q j).V := by
  choose v hv w hw Q hQP hQ _ hc hd hab using fun i =>
    proper_drawn_rung hC hD (hP i).1 hA hB haC hbD hAB (hP i).2 (ha i) (hb i)
  have hQdis : Pairwise fun i j => Disjoint (Q i).V (Q j).V :=
    fun i j hne => (hDis hne).mono (hQP i).1 (hQP j).1
  have inj (f : ι → S) (hf : ∀ i, f i ∈ (Q i).V) : Function.Injective f := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.1 (hQdis hn) (hf i) (he.symm ▸ hf j)
  exact ⟨Q, ⟨v, inj v (fun i => path_start_mem (hQ i))⟩,
    ⟨w, inj w (fun i => path_start_mem (Drawing.IsPathBetween.symm (hQ i)))⟩,
    fun i => ⟨hQP i, hQ i, hv i, hw i, hc i, hd i, hab i⟩, hQdis⟩

end Paper2.HighTangle
