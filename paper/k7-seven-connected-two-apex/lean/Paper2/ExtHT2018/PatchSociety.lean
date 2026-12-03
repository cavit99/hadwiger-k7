module

public import Paper2.ExtHT2018.FaceDrawing
public import Paper2.Surfaces.KleinBridgeRealisation
public import GraphMinor.GM09.Results
public import GraphMinor.Wagner.SocietyBridge
import GraphMinor.HP25.Gap43
import GraphMinor.HP25.Society

/-! Go from a 4-connected host to the cross-or-disc alternative for an assigned face patch. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set GraphMinor GM09

variable {V : Type} [Finite V] {G : SimpleGraph V}

private theorem patch_society_isKConnected_four {C K : G.Subgraph}
    (hG : IsKConnected 4 G)
    (hown : ∀ x ∈ K.verts \ C.verts, ∀ y, G.Adj x y → K.Adj x y)
    (hout : K.vertsᶜ.Nonempty) {T : List V}
    (hT : {x | x ∈ T} = C.verts) (hnd : T.Nodup) (hne : T ≠ [])
    (hTV : ∀ x ∈ T, x ∈ K.verts) :
    (Wagner.society K.spanningCoe K.verts T hnd hne hTV).IsKConnected 4 := by
  intro k hk G₁ G₂ hsep
  obtain ⟨⟨⟨hG₁, hG₂, hV, hE, _⟩, hbar⟩, hcard, hne₂⟩ := hsep
  have hV₁ : G₁.vertexSet ⊆ K.verts := hG₁.vertexSet_mono
  have hV₂ : G₂.vertexSet ⊆ K.verts := hG₂.vertexSet_mono
  have hVK : G₁.vertexSet ∪ G₂.vertexSet = K.verts := hV
  have hCb : C.verts ⊆ G₂.vertexSet := hT ▸ hbar
  let A := K.verts \ G₂.vertexSet
  let B := G₁.vertexSetᶜ
  have hA : A.Nonempty := by
    by_contra h
    exact hne₂ (Subset.antisymm hV₂ (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp h)))
  have hB : B.Nonempty := hout.mono (compl_subset_compl.mpr hV₁)
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr fun x hx hy => hy ?_
    have h : x ∈ G₁.vertexSet ∪ G₂.vertexSet := hVK.symm ▸ hx.1
    exact h.resolve_right hx.2
  have hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have h := hown x ⟨hx.1, fun h => hx.2 (hCb h)⟩ y hxy
    have he := Wagner.sGraph_isLink_of_adj (show K.spanningCoe.Adj x y from h) h.fst_mem h.snd_mem
    have hE' : s(x, y) ∈ G₁.edgeSet ∪ G₂.edgeSet := hE.symm ▸ he.edge_mem
    rcases hE' with he₁ | he₂
    · exact hy ((hG₁.isLink_iff he₁).mpr he).right_mem
    · exact hx.2 ((hG₂.isLink_iff he₂).mpr he).left_mem
  have he : (A ∪ B)ᶜ = G₁.vertexSet ∩ G₂.vertexSet := by
    ext x
    simp only [A, B, mem_compl_iff, mem_union, mem_sdiff, mem_inter_iff]
    rw [← hVK]
    simp only [mem_union]
    tauto
  have h := hG.2 A B hA hB hAB hno
  rw [he] at h
  omega

omit [Finite V] in
/-- The cyclic order of a list agrees with the oriented edges obtained
by pairing every entry with its successor. -/
private theorem consec_of_mem_zip_rotate {T : List V} (hnd : T.Nodup) (hne : T ≠ [])
    (hsize : 2 ≤ T.length) {e : V × V} (he : e ∈ T.zip (T.rotate 1)) :
    HP25.IsConsec (CyclicPerm.ofNodupList T hnd hne) e.1 e.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hi' : i < T.length := List.lt_length_left_of_zip hi
  rw [List.getElem_zip, List.getElem_rotate]
  by_cases hs : i + 1 < T.length
  · simpa only [Nat.mod_eq_of_lt hs] using HP25.isConsec_succ hnd hne hs
  · have hiLast : i = T.length - 1 := by omega
    have hwrap : (i + 1) % T.length = 0 := by
      rw [show i + 1 = T.length by omega, Nat.mod_self]
    simp only [hwrap]
    simpa only [hiLast] using HP25.isConsec_last hnd hne hsize

/-- If every edge incident with the interior of a patch stays in the
patch, and the host is 4-connected with a vertex outside the patch, the
patch either has a society cross or has its given cycle as outer face. -/
theorem boundsUnboundedFace_or_cross {C K : G.Subgraph} (hCK : C ≤ K)
    (hG : IsKConnected 4 G)
    (hown : ∀ x ∈ K.verts \ C.verts, ∀ y, G.Adj x y → K.Adj x y)
    (hout : K.vertsᶜ.Nonempty) {T : List V}
    (hT : HP25.IsCycleList K.spanningCoe T) (hTV : ∀ x ∈ T, x ∈ K.verts)
    (hTC : {x | x ∈ T} = C.verts)
    (hTE : ∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v)) :
    BoundsUnboundedFace C K ∨ HP25.IsCrossed K.spanningCoe T := by
  classical
  have hne : T ≠ [] := List.ne_nil_of_length_pos (by have := hT.1; omega)
  let S := Wagner.society K.spanningCoe K.verts T hT.2.1 hne hTV
  by_cases hc : ∃ Q₁ Q₂, S.IsCross Q₁ Q₂
  · apply Or.inr (HP25.isCrossed_of_hasCross hT.2.1 hne ?_)
    obtain ⟨P, Q, hd, a, b, c, d, ⟨hp, hp'⟩, ⟨hq, hq'⟩, hcross⟩ := hc
    have hle : S.G ≤ Graph.ofSimpleGraph K.spanningCoe :=
      (Graph.ofSimpleGraph K.spanningCoe).induce_le (subset_univ _)
    exact ⟨P, Q, hd, a, b, c, d, ⟨hp.mono hle, hp'⟩, ⟨hq.mono hle, hq'⟩, hcross⟩
  · have hconn : S.IsKConnected 4 := patch_society_isKConnected_four hG hown hout hTC hT.2.1 hne hTV
    have hn : ¬ ∃ P₁ P₂ P₃, S.IsTripod P₁ P₂ P₃ := by
      rintro ⟨P₁, P₂, P₃, hp⟩
      rcases theorem_2_3 S hp with h | ⟨G₁, G₂, hsep, _⟩
      · exact hc h
      · exact hconn 3 (by decide) G₁ G₂ hsep.1
    have hr := theorem_2_4 S (fun k hk => hconn k (by omega)) hc hn
    have hsize : 3 ≤ S.Ω.bar.ncard := by
      change 3 ≤ ({x | x ∈ T} : Set V).ncard
      have he : ({x | x ∈ T} : Set V) = (T.toFinset : Set V) := by ext; simp
      rw [he, ncard_coe_finset, List.toFinset_card_of_nodup hT.2.1]
      exact hT.1
    exact Or.inl (boundsUnboundedFace_of_ruralSociety hCK S hr
      (Wagner.sGraph_isSimpleGraph _ _) rfl
      (fun _ _ h => ⟨_, Wagner.sGraph_isLink_of_adj
        (show K.spanningCoe.Adj _ _ from h) h.fst_mem h.snd_mem⟩)
      hsize hT hTV hTE (fun _ he => consec_of_mem_zip_rotate hT.2.1 hne
        (by have := hT.1; omega) he))

omit [Finite V] in
/-- The interior vertices of a patch have all of their host edges in
that patch, because each lies in a unique bridge. -/
theorem bridgePatch_owns_interior {S C : G.Subgraph}
    (assign : {B : G.Subgraph // IsBridge S B} → G.Subgraph)
    (hAttach : ∀ B, B.val.verts ∩ S.verts ⊆ (assign B).verts)
    {x : V} (hx : x ∈ (bridgePatch assign C).verts \ C.verts)
    {y : V} (hxy : G.Adj x y) : (bridgePatch assign C).Adj x y := by
  have hx' := hx.1
  simp only [bridgePatch, Subgraph.verts_sup, Subgraph.verts_iSup, mem_union,
    mem_iUnion, exists_prop] at hx'
  obtain ⟨B, he, hxB⟩ := hx'.resolve_left hx.2
  have hOff : x ∉ S.verts := fun h => hx.2 (he ▸ hAttach B ⟨hxB, h⟩)
  obtain ⟨B', hB'⟩ := exists_bridge_of_edge S hxy (fun h => hOff h.fst_mem)
  obtain ⟨B₀, _, hu⟩ := existsUnique_bridge_of_off_vertex S hOff
  have he' : B' = B := (hu B' hB'.fst_mem).trans (hu B hxB).symm
  subst B'
  simp only [bridgePatch, Subgraph.sup_adj, Subgraph.iSup_adj, exists_prop]
  exact Or.inr ⟨B, he, hB'⟩

omit [Finite V] in
private theorem circuit_cycleList {C K : G.Subgraph} (hCK : C ≤ K) (hC : IsCircuit C) :
    ∃ T : List V, HP25.IsCycleList K.spanningCoe T ∧ {x | x ∈ T} = C.verts ∧
      ∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v) := by
  obtain ⟨a, p, hp, rfl⟩ := hC
  let T := p.support.dropLast
  have hlen : T.length = p.length := by simp [T, Walk.length_support]
  have hTlen : 3 ≤ T.length := hlen.symm ▸ hp.three_le_length
  have hTs : T ++ [a] = p.support := p.dropLast_support_concat
  have hrot : T.rotate 1 = p.support.tail := by
    cases he : T with
    | nil => simp [he] at hTlen
    | cons b L =>
      have hpair : a :: p.support.tail = b :: (L ++ [a]) := by
        rw [← p.support_tail_of_not_nil hp.not_nil, p.cons_support_tail hp.not_nil, ← hTs, he]
        rfl
      obtain ⟨h₁, h₂⟩ := List.cons.inj hpair
      simp [h₁, h₂]
  have hzip : p.darts.map (fun d => (d.fst, d.snd)) = T.zip (T.rotate 1) := by
    apply List.zip_of_prod
    · simpa only [List.map_map, Function.comp_def] using p.map_fst_darts
    · rw [hrot]
      simpa only [List.map_map, Function.comp_def] using p.map_snd_darts
  have hverts : {x | x ∈ T} = p.toSubgraph.verts := by
    have ha : a ∈ T := by
      change a ∈ p.support.dropLast
      rw [← p.support_dropLast hp.not_nil]
      exact p.dropLast.start_mem_support
    ext x
    rw [Walk.mem_verts_toSubgraph, ← hTs]
    simp only [mem_ofPred_eq, List.mem_append, List.mem_singleton]
    exact ⟨Or.inl, fun h => h.elim id (fun he => he.symm ▸ ha)⟩
  have hedges (u v : V) : p.toSubgraph.Adj u v ↔
      ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v) := by
    change s(u, v) ∈ p.toSubgraph.edgeSet ↔ _
    rw [p.mem_edges_toSubgraph, p.edges_eq_map_darts, ← hzip]
    constructor
    · intro h
      obtain ⟨d, hd, he⟩ := List.mem_map.mp h
      exact ⟨(d.fst, d.snd), List.mem_map.mpr ⟨d, hd, rfl⟩, he⟩
    · rintro ⟨e, he, hed⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      exact List.mem_map.mpr ⟨d, hd, hed⟩
  refine ⟨T, ⟨hTlen, hp.nodup_dropLast_support, ?_⟩, hverts, hedges⟩
  exact fun e he => hCK.2 ((hedges _ _).mpr ⟨e, he, rfl⟩)

/-- Once bridges are assigned to circuit disks, failure of local planarity
in a 4-connected host yields a cross on the boundary of some patch. -/
theorem locallyPlanar_or_assigned_cross {S : G.Subgraph} {D : Disks G}
    (hG : IsKConnected 4 G) (assign : {B : G.Subgraph // IsBridge S B} → G.Subgraph)
    (hAssign : ∀ B, assign B ∈ D ∧ B.val.verts ∩ S.verts ⊆ (assign B).verts)
    (hC : ∀ C ∈ D, C ≤ S ∧ IsCircuit C ∧ (S.verts \ C.verts).Nonempty) :
    LocallyPlanar S D ∨ ∃ C ∈ D, ∃ T : List V,
      {x | x ∈ T} = C.verts ∧
      HP25.IsCycleList (bridgePatch assign C).spanningCoe T ∧
      HP25.IsCrossed (bridgePatch assign C).spanningCoe T := by
  classical
  by_cases hLP : LocallyPlanar S D
  · exact Or.inl hLP
  · apply Or.inr
    by_contra hc
    apply hLP
    refine ⟨assign, hAssign, fun C hCD => ?_⟩
    let K := bridgePatch assign C
    have hCK : C ≤ K := le_sup_left
    obtain ⟨_, hCircuit, x, hx, hxC⟩ := hC C hCD
    have hx' : x ∉ K.verts := by
      intro hxK
      have hh := hxK
      simp only [K, bridgePatch, Subgraph.verts_sup, Subgraph.verts_iSup,
        mem_union, mem_iUnion, exists_prop] at hh
      obtain ⟨B, he, hxB⟩ := hh.resolve_left hxC
      exact hxC (he ▸ (hAssign B).2 ⟨hxB, hx⟩)
    obtain ⟨T, hT, hTV, hTE⟩ := circuit_cycleList hCK hCircuit
    have hmem : ∀ y ∈ T, y ∈ K.verts := fun y hy => hCK.1 (hTV ▸ hy)
    exact (boundsUnboundedFace_or_cross hCK hG
      (fun _ hz _ h => bridgePatch_owns_interior assign (fun B => (hAssign B).2) hz h)
      ⟨x, hx'⟩ hT hmem hTV hTE).resolve_right (fun h => hc ⟨C, hCD, T, hTV, hT, h⟩)

end Paper2.Surfaces.HegdeThomas
