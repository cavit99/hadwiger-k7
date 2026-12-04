module

public import Paper2.HighTangle.TorsoFan
public import Paper2.HighTangle.PlaneShortStar
import Paper2.HighTangle.FaceCounts
import GraphMinor.Crossing.PlanarEulerFaces

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem unbounded_faces_eq (d : PlaneEmbedding G univ) {p q : Set ℂ}
    (hp : p ∈ d.faces) (hq : q ∈ d.faces)
    (hpB : ¬ Bornology.IsBounded p) (hqB : ¬ Bornology.IsBounded q) : p = q := by
  obtain ⟨M, hM0, hM⟩ := d.isCompact_U.isBounded.subset_closedBall_lt 0 0
  let X := Metric.closedBall (0 : ℂ) M
  have hX : Xᶜ ⊆ d.Uᶜ := compl_subset_compl.mpr hM
  have hp' : ¬ p ⊆ X := fun h => hpB (Metric.isBounded_closedBall.subset h)
  have hq' : ¬ q ⊆ X := fun h => hqB (Metric.isBounded_closedBall.subset h)
  obtain ⟨z, hz, hzX⟩ := not_subset.1 hp'
  obtain ⟨w, hw, hwX⟩ := not_subset.1 hq'
  have hside : Xᶜ ⊆ q :=
    d.subset_face hq (isPreconnected_compl_closedBall M hM0.le) hX hwX hw
  exact d.eq_of_mem_faces hp hq hz (hside hzX)

private theorem walk_support_eq_dropLast_toFinset [DecidableEq V] {a : V} (C : G.Walk a a)
    (hC : C.IsCycle) : C.support.toFinset = C.support.dropLast.toFinset := by
  ext v
  simp only [List.mem_toFinset]
  refine ⟨fun h => ?_, List.mem_of_mem_dropLast⟩
  rw [← C.dropLast_support_concat, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · exact h
  · rw [← C.support_dropLast hC.not_nil]
    exact C.dropLast.start_mem_support

private theorem cycle_vertices_card [DecidableEq V] {a : V} (C : G.Walk a a)
    (hC : C.IsCycle) : C.support.toFinset.card = C.length := by
  rw [walk_support_eq_dropLast_toFinset C hC,
    List.toFinset_card_of_nodup hC.nodup_dropLast_support, List.length_dropLast, Walk.length_support]
  omega

private theorem three_vertices_charged [Finite V] [DecidableEq V] {a : V} (C : G.Walk a a)
    (hC : C.IsCycle) (E : Finset V) (hne : (C.support.toFinset ∩ E).Nonempty) :
    3 ≤ (C.support.toFinset ∩ (E ∪ E.biUnion
      (fun v => (Set.toFinite (G.neighborSet v)).toFinset))).card := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨huC, huE⟩ := Finset.mem_inter.1 hu
  have huS := List.mem_toFinset.1 huC
  let D := C.rotate u huS
  have hD := hC.rotate huS
  have hm : ∀ v, v ∈ D.support → v ∈ C.support.toFinset :=
    fun v hv => List.mem_toFinset.2 ((Walk.mem_support_rotate_iff C u huS).1 hv)
  let x := D.snd
  let y := D.penultimate
  have ex : G.Adj u x := D.adj_snd hD.not_nil
  have ey : G.Adj y u := D.adj_penultimate hD.not_nil
  have hxy : x ≠ y := hD.snd_ne_penultimate
  have hxC : x ∈ C.support.toFinset := hm x (D.getVert_mem_support 1)
  have hyC : y ∈ C.support.toFinset := hm y (D.getVert_mem_support (D.length - 1))
  have hsubset : ({u, x, y} : Finset V) ⊆ C.support.toFinset ∩ (E ∪ E.biUnion
      (fun v => (Set.toFinite (G.neighborSet v)).toFinset)) := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Finset.mem_inter.2 ⟨huC, Finset.mem_union_left _ huE⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact Finset.mem_inter.2 ⟨hxC, Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨u, huE, (Set.toFinite _).mem_toFinset.2 ex⟩)⟩
      · obtain rfl := Finset.mem_singleton.1 hv
        exact Finset.mem_inter.2 ⟨hyC, Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨u, huE, (Set.toFinite _).mem_toFinset.2 ey.symm⟩)⟩
  have hcard : ({u, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ex.ne, ey.ne.symm]), Finset.card_pair_eq_two_iff.2 hxy]
  exact hcard.symm.le.trans (Finset.card_le_card hsubset)

/-- The curvature and fan argument in the actual plane torso. The unique
unbounded face is charged along with the given exceptional faces. -/
theorem AnchoredTorso.exists_short_star_and_two_labelled_fan {marks : Set V} {L : Type}
    (T : AnchoredTorso G marks) (d : PlaneEmbedding T.graph univ) [DecidableEq T.Vertex]
    (E K : Finset T.Vertex) (P : Finset (Set ℂ)) (hP : (P : Set (Set ℂ)) ⊆ d.faces)
    (labels : T.Vertex → Set L)
    (hbound : ∀ v ∉ E, 7 ≤ degree T.graph v + (labels v).ncard ∧ (labels v).ncard ≤ 3)
    (hcover : ∀ v ∉ E, (∀ q ∈ P, d.pt v ∉ frontier q) → degree T.graph v < 6 → (labels v).ncard ≤ 2)
    (hnbr : ∀ v ∉ E, G.neighborSet (T.anchor v) ⊆ range T.anchor)
    (hgrid : ∀ v ∈ K \ E, labels v = ∅)
    (hlarge : 9 * E.card + 6 * (P.card + 1) < K.card - E.card) (hK : 5 ≤ K.card) :
    ∃ v ∉ E, (∀ q ∈ P, d.pt v ∉ frontier q) ∧ (labels v).ncard = 2 ∧
      ∃ S : ShortClosedStar d v, (∀ i w, w ∈ (S.cycle i).support → w ∉ E) ∧
      inner (d.cycleImage S.rim) ∈ (induced_plane_drawing d ({v}ᶜ : Set T.Vertex)).faces ∧
      d.pt v ∈ inner (d.cycleImage S.rim) ∧
      Nonempty (Fan G (T.anchor v) (T.anchor '' (K : Set T.Vertex)) 4) := by
  classical
  let _ : Finite T.Vertex := T.finite
  let _ : Fintype T.Vertex := Fintype.ofFinite T.Vertex
  obtain ⟨F, hF, hFC⟩ := plane_face_cycles_of_three_connected d T.threeConnected
  obtain ⟨outer, hOuter, hu⟩ := d.exists_unbounded_face
  let I := {q : Set ℂ // q ∈ F}
  have pick (q : I) := hFC q.val q.2
  choose a C hC hfC using pick
  let face (q : I) := (C q).support.toFinset
  let P' : Finset I := Finset.univ.filter (fun q => q.val ∈ insert outer P)
  have hP' : P'.card ≤ P.card + 1 := by
    let f : I ↪ Set ℂ := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : P'.map f ⊆ insert outer P := by
      intro q hq
      obtain ⟨r, hr, he⟩ := Finset.mem_map.1 hq
      exact (show r.val = q from he) ▸ (Finset.mem_filter.1 hr).2
    rw [← Finset.card_map f]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le outer P)
  have hFmem (q : I) : q.val ∈ d.faces := hF ▸ q.2
  have hface (q : I) : 3 ≤ (face q).card := by
    rw [show (face q).card = (C q).length from cycle_vertices_card (C q) (hC q)]
    exact (hC q).three_le_length
  have incident (q : I) (v : T.Vertex) : d.pt v ∈ frontier q.val ↔ v ∈ face q := by
    rw [hfC q]
    change d.pt v ∈ d.cycleImage (C q).support.dropLast ↔ v ∈ (C q).support.toFinset
    rw [walk_support_eq_dropLast_toFinset (C q) (hC q), List.mem_toFinset]
    exact pt_mem_cycleImage_iff d (C q) (hC q) v
  have avoidP {v : T.Vertex} (hv : ∀ q ∈ P', v ∉ face q) :
      ∀ q ∈ P, d.pt v ∉ frontier q := by
    intro q hq hi
    have hqF : q ∈ (F : Set (Set ℂ)) := hF.symm ▸ hP hq
    exact hv ⟨q, hqF⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hq⟩)
      ((incident ⟨q, hqF⟩ v).1 hi)
  have heuler : edgeCount T.graph + 2 ≤ Nat.card T.Vertex + Fintype.card I := by
    have hV : 0 < Nat.card T.Vertex := (show 0 < 3 by decide).trans T.threeConnected.1
    let _ : Nonempty T.Vertex := (Nat.card_pos_iff.1 hV).1
    have hEdges : GraphMinor.Crossing.edgesOn T.graph univ = T.graph.edgeSet := by
      ext e
      simp [GraphMinor.Crossing.edgesOn]
    have hEuler := d.euler_ineq _ (Set.univ_nonempty : (univ : Set T.Vertex).Nonempty) rfl
    rw [hEdges, ncard_univ, ← hF, ncard_coe_finset] at hEuler
    simpa [edgeCount, I] using hEuler
  let edgeKeys (q : I) := (C q).edges.toFinset
  let edgeEmbedding (q : I) : ↑(edgeKeys q) ↪ T.graph.edgeSet :=
    ⟨fun e => ⟨e.val, (C q).edges_subset_edgeSet (List.mem_toFinset.1 e.2)⟩,
      fun _ _ h => Subtype.ext (congrArg (fun e : T.graph.edgeSet => e.val) h)⟩
  let edges (q : I) := (edgeKeys q).attach.map (edgeEmbedding q)
  have hlen (q : I) : (edges q).card = (face q).card := by
    change ((edgeKeys q).attach.map _).card = _
    rw [Finset.card_map, Finset.card_attach, show (face q).card = (C q).length from cycle_vertices_card _ (hC q)]
    exact (List.toFinset_card_of_nodup (hC q).isTrail.edges_nodup).trans (C q).length_edges
  have hcount : ∑ q, (face q).card ≤ 2 * edgeCount T.graph := by
    simp only [← hlen]
    apply face_edge_incidence_upper d ⟨Subtype.val, Subtype.val_injective⟩ hFmem edges
    intro q x y e he
    obtain ⟨k, _, hk⟩ := Finset.mem_map.1 he
    change d.line x y ⊆ frontier q.val
    rw [hfC q]
    apply (line_subset_cycleImage_iff_edge_mem_walk d (C q) (hC q) e).2
    have hke : k.val = s(x, y) := congrArg (fun e : T.graph.edgeSet => e.val) hk
    exact hke ▸ List.mem_toFinset.1 k.2
  have hlarge' : 9 * E.card + 6 * P'.card < K.card - E.card := by omega
  obtain ⟨v, hv, hp, hd, hl, hshort, hfan⟩ := T.exists_two_labelled_fan face E K P' labels hface hbound
    (fun v hv hp hd => hcover v hv (avoidP hp) hd) hnbr hgrid
    (fun q hq => three_vertices_charged (C q) (hC q) E hq) heuler hcount hlarge' hK
  have bounded (q : Set ℂ) (hq : q ∈ d.faces) (hi : d.pt v ∈ frontier q) : Bornology.IsBounded q := by
    by_contra hqB
    have heq := unbounded_faces_eq d hq hOuter hqB hu
    subst q
    let q : I := ⟨outer, show outer ∈ (F : Set (Set ℂ)) from hF.symm ▸ hOuter⟩
    exact hp q (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self ..⟩) ((incident q v).1 hi)
  obtain ⟨S, hCavity, hCenter⟩ := short_closed_star_with_cavity_of_three_connected d v T.threeConnected hd bounded (by
    intro q hq Q hQ hQf
    let q' : I := ⟨q, show q ∈ (F : Set (Set ℂ)) from hF.symm ▸ hq⟩
    have hi : v ∈ face q' := (incident q' v).1
      (hQf.symm ▸ (pt_mem_cycleImage_iff d Q hQ v).2 (by
        rw [← Q.support_dropLast hQ.not_nil]
        exact Q.dropLast.start_mem_support))
    have heq : Q.support.toFinset = face q' := by
      ext x
      rw [← incident q' x, hQf, pt_mem_cycleImage_iff d Q hQ,
        walk_support_eq_dropLast_toFinset Q hQ, List.mem_toFinset]
    rw [← cycle_vertices_card Q hQ, heq]
    exact (hshort q' hi).1)
  refine ⟨v, hv, avoidP hp, hl, S, ?_, hCavity, hCenter, hfan⟩
  intro i w hw hwE
  let q : I := ⟨(S.face i).val,
    show (S.face i).val ∈ (F : Set (Set ℂ)) from hF.symm ▸ (S.face i).2.1⟩
  have hwv : d.pt w ∈ frontier q.val := by
    change d.pt w ∈ frontier (S.face i).val
    rw [S.boundary i, pt_mem_cycleImage_iff d (S.cycle i) (S.simpleCycle i)]
    have ht : w ∈ (S.cycle i).support.toFinset := List.mem_toFinset.2 hw
    rw [walk_support_eq_dropLast_toFinset (S.cycle i) (S.simpleCycle i), List.mem_toFinset] at ht
    exact ht
  exact Finset.disjoint_left.1 ((hshort q ((incident q v).1 (S.face i).2.2)).2)
    ((incident q w).1 hwv) hwE

end Paper2.HighTangle
