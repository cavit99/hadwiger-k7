module

public import Paper2.ExtHT2018.FaceDrawing
public import Paper2.ExtHT2018.Connectivity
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

private theorem patch_society_lift_separation {C K : G.Subgraph}
    (hown : ∀ x ∈ K.verts \ C.verts, ∀ y, G.Adj x y → K.Adj x y)
    {T : List V}
    (hT : {x | x ∈ T} = C.verts) (hnd : T.Nodup) (hne : T ≠ [])
    (hTV : ∀ x ∈ T, x ∈ K.verts) {k : ℕ} {G₁ G₂ : Graph V (Sym2 V)}
    (hsep : (Wagner.society K.spanningCoe K.verts T hnd hne hTV).IsKSeparation k G₁ G₂) :
    let A := K.verts \ G₂.vertexSet
    let B := G₁.vertexSetᶜ
    A.Nonempty ∧ K.vertsᶜ ⊆ B ∧ Disjoint A B ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∧ (A ∪ B)ᶜ.ncard ≤ k := by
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
  exact ⟨hA, compl_subset_compl.mpr hV₁, hAB, hno, he.symm ▸ hcard⟩

private theorem no_internal_sep_of_weaklyFourConnected (hG : WeaklyFourConnected G)
    {A B : Set V} (hd : Disjoint A B) (hA : 1 < A.ncard) (hB : 1 < B.ncard)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hcut : (A ∪ B)ᶜ.ncard ≤ 3) : False := by
  have h₁ : Aᶜ ∪ Bᶜ = univ := by
    rw [← compl_inter, Set.disjoint_iff_inter_eq_empty.mp hd, compl_empty]
  have h₂ : (Aᶜ ∩ Bᶜ).ncard ≤ 3 := by rwa [← compl_union]
  have hleft : Aᶜ \ Bᶜ = B := by
    ext x
    simp only [mem_sdiff, mem_compl_iff, not_not]
    exact ⟨And.right, fun hx => ⟨fun hy => Set.disjoint_left.mp hd hy hx, hx⟩⟩
  have hright : Bᶜ \ Aᶜ = A := by
    ext x
    simp only [mem_sdiff, mem_compl_iff, not_not]
    exact ⟨And.right, fun hx => ⟨fun hy => Set.disjoint_left.mp hd hx hy, hx⟩⟩
  have h := hG.small_strict_shore Aᶜ Bᶜ h₁ h₂ (by
    rw [hleft, hright]
    exact fun b hb a ha hab => hno a ha b hb hab.symm)
  rw [hleft, hright] at h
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

private theorem boundsUnboundedFace_or_cross_of_cuts {C K : G.Subgraph} (hCK : C ≤ K)
    (hG : IsKConnected 3 G)
    (hcut : ∀ A B : Set V, 1 < A.ncard → K.vertsᶜ ⊆ B → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) → (A ∪ B)ᶜ.ncard ≤ 3 → False)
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
  · have hconn : S.IsKConnected 3 := by
      intro k hk G₁ G₂ hsep
      obtain ⟨ha, hb, hd, hn, hs⟩ := patch_society_lift_separation hown hTC hT.2.1 hne hTV hsep
      have h := hG.2 _ _ ha (hout.mono hb) hd hn
      omega
    have hn : ¬ ∃ P₁ P₂ P₃, S.IsTripod P₁ P₂ P₃ := by
      rintro ⟨P₁, P₂, P₃, hp⟩
      rcases theorem_2_3 S hp with h | ⟨G₁, G₂, hsep, _⟩
      · exact hc h
      · obtain ⟨_, hb, hd, hn, hs⟩ :=
          patch_society_lift_separation hown hTC hT.2.1 hne hTV hsep.1
        have hsub : G₂.vertexSet ⊆ K.verts := hsep.1.1.1.2.1.vertexSet_mono
        have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub
        have hsize : G₂.vertexSet.ncard + 2 ≤ K.verts.ncard := hsep.2
        exact hcut _ _ (by omega) hb hd hn hs
    have hr := theorem_2_4 S hconn hc hn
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

/-- In a four-connected host, an owned patch with a vertex outside it
either has a cross or has its boundary cycle as the outer face. -/
theorem boundsUnboundedFace_or_cross {C K : G.Subgraph} (hCK : C ≤ K)
    (hG : IsKConnected 4 G)
    (hown : ∀ x ∈ K.verts \ C.verts, ∀ y, G.Adj x y → K.Adj x y)
    (hout : K.vertsᶜ.Nonempty) {T : List V}
    (hT : HP25.IsCycleList K.spanningCoe T) (hTV : ∀ x ∈ T, x ∈ K.verts)
    (hTC : {x | x ∈ T} = C.verts)
    (hTE : ∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v)) :
    BoundsUnboundedFace C K ∨ HP25.IsCrossed K.spanningCoe T := by
  refine boundsUnboundedFace_or_cross_of_cuts hCK
    ⟨by have := hG.1; omega, fun _ _ ha hb hd hn => (by decide : 3 ≤ 4).trans
      (hG.2 _ _ ha hb hd hn)⟩ (fun A B ha hb hd hn hs => ?_) hown hout hT hTV hTC hTE
  have h := hG.2 A B (by rw [← Set.ncard_pos]; omega) (hout.mono hb) hd hn
  omega

/-- Two vertices outside an owned patch suffice for the same alternative
in a weakly four-connected host. -/
theorem boundsUnboundedFace_or_cross_of_weaklyFourConnected {C K : G.Subgraph} (hCK : C ≤ K)
    (hG : WeaklyFourConnected G)
    (hown : ∀ x ∈ K.verts \ C.verts, ∀ y, G.Adj x y → K.Adj x y)
    (hout : 1 < K.vertsᶜ.ncard) {T : List V}
    (hT : HP25.IsCycleList K.spanningCoe T) (hTV : ∀ x ∈ T, x ∈ K.verts)
    (hTC : {x | x ∈ T} = C.verts)
    (hTE : ∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v)) :
    BoundsUnboundedFace C K ∨ HP25.IsCrossed K.spanningCoe T :=
  boundsUnboundedFace_or_cross_of_cuts hCK hG.1
    (fun _ _ ha hb hd hn hs => no_internal_sep_of_weaklyFourConnected hG hd ha
      (hout.trans_le (Set.ncard_le_ncard hb)) hn hs) hown (by rw [← Set.ncard_pos]; omega)
    hT hTV hTC hTE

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
/-- A patch meets the subdivision only at vertices on its boundary. -/
theorem outside_bridgePatch {S C : G.Subgraph}
    (assign : {B : G.Subgraph // IsBridge S B} → G.Subgraph)
    (hAttach : ∀ B, B.val.verts ∩ S.verts ⊆ (assign B).verts) :
    S.verts \ C.verts ⊆ (bridgePatch assign C).vertsᶜ := by
  intro x ⟨hx, hxC⟩ hxK
  simp only [bridgePatch, Subgraph.verts_sup, Subgraph.verts_iSup,
    mem_union, mem_iUnion, exists_prop] at hxK
  obtain ⟨B, he, hxB⟩ := hxK.resolve_left hxC
  exact hxC (he ▸ hAttach B ⟨hxB, hx⟩)

omit [Finite V] in
/-- Read the cyclic vertex order and edges from a closed simple walk. -/
theorem cycleList_of_cycle_walk {K : G.Subgraph} {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) (hCK : p.toSubgraph ≤ K) :
    HP25.IsCycleList K.spanningCoe p.support.dropLast ∧
      {x | x ∈ p.support.dropLast} = p.toSubgraph.verts ∧
      ∀ u v, p.toSubgraph.Adj u v ↔
        ∃ e ∈ p.support.dropLast.zip (p.support.dropLast.rotate 1), s(e.1,e.2) = s(u,v) := by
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
  refine ⟨⟨hTlen, hp.nodup_dropLast_support, ?_⟩, hverts, hedges⟩
  exact fun e he => hCK.2 ((hedges _ _).mpr ⟨e, he, rfl⟩)

omit [Finite V] in
private theorem circuit_cycleList {C K : G.Subgraph} (hCK : C ≤ K) (hC : IsCircuit C) :
    ∃ T : List V, HP25.IsCycleList K.spanningCoe T ∧ {x | x ∈ T} = C.verts ∧
      ∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v) := by
  obtain ⟨_, p, hp, rfl⟩ := hC
  exact ⟨p.support.dropLast, cycleList_of_cycle_walk p hp hCK⟩

omit [Finite V] in
private theorem locallyPlanar_or_assigned_cross_of_patches {S : G.Subgraph} {D : Disks G}
    (assign : {B : G.Subgraph // IsBridge S B} → G.Subgraph)
    (hAssign : ∀ B, assign B ∈ D ∧ B.val.verts ∩ S.verts ⊆ (assign B).verts)
    (hC : ∀ C ∈ D, IsCircuit C)
    (hpatch : ∀ C ∈ D, let K := bridgePatch assign C
      ∀ T, HP25.IsCycleList K.spanningCoe T → (∀ x ∈ T, x ∈ K.verts) →
        {x | x ∈ T} = C.verts →
        (∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v)) →
        BoundsUnboundedFace C K ∨ HP25.IsCrossed K.spanningCoe T) :
    LocallyPlanar S D ∨ ∃ C ∈ D, ∃ T : List V,
      {x | x ∈ T} = C.verts ∧
      (∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v)) ∧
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
    obtain ⟨T, hT, hTV, hTE⟩ := circuit_cycleList hCK (hC C hCD)
    have hmem : ∀ y ∈ T, y ∈ K.verts := fun y hy => hCK.1 (hTV ▸ hy)
    exact (hpatch C hCD T hT hmem hTV hTE).resolve_right
      (fun h => hc ⟨C, hCD, T, hTV, hTE, hT, h⟩)

/-- Once bridges are assigned to circuit disks, failure of local planarity
in a four-connected host yields a cross on the boundary of some patch. -/
theorem locallyPlanar_or_assigned_cross {S : G.Subgraph} {D : Disks G}
    (hG : IsKConnected 4 G) (assign : {B : G.Subgraph // IsBridge S B} → G.Subgraph)
    (hAssign : ∀ B, assign B ∈ D ∧ B.val.verts ∩ S.verts ⊆ (assign B).verts)
    (hC : ∀ C ∈ D, C ≤ S ∧ IsCircuit C ∧ (S.verts \ C.verts).Nonempty) :
    LocallyPlanar S D ∨ ∃ C ∈ D, ∃ T : List V,
      {x | x ∈ T} = C.verts ∧
      (∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v)) ∧
      HP25.IsCycleList (bridgePatch assign C).spanningCoe T ∧
      HP25.IsCrossed (bridgePatch assign C).spanningCoe T :=
  locallyPlanar_or_assigned_cross_of_patches assign hAssign (fun C h => (hC C h).2.1)
    (fun C hC' _ => boundsUnboundedFace_or_cross le_sup_left hG
      (fun _ hz _ h => bridgePatch_owns_interior assign (fun B => (hAssign B).2) hz h)
      ((hC C hC').2.2.mono (outside_bridgePatch assign (fun B => (hAssign B).2))))

/-- The same patch alternative in a weakly four-connected host, when each
disk omits at least two vertices of the subdivision. -/
theorem locallyPlanar_or_assigned_cross_of_weaklyFourConnected {S : G.Subgraph} {D : Disks G}
    (hG : WeaklyFourConnected G) (assign : {B : G.Subgraph // IsBridge S B} → G.Subgraph)
    (hAssign : ∀ B, assign B ∈ D ∧ B.val.verts ∩ S.verts ⊆ (assign B).verts)
    (hC : ∀ C ∈ D, IsCircuit C ∧ 1 < (S.verts \ C.verts).ncard) :
    LocallyPlanar S D ∨ ∃ C ∈ D, ∃ T : List V,
      {x | x ∈ T} = C.verts ∧
      (∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v)) ∧
      HP25.IsCycleList (bridgePatch assign C).spanningCoe T ∧
      HP25.IsCrossed (bridgePatch assign C).spanningCoe T :=
  locallyPlanar_or_assigned_cross_of_patches assign hAssign (fun C h => (hC C h).1)
    (fun C hC' _ => boundsUnboundedFace_or_cross_of_weaklyFourConnected le_sup_left hG
      (fun _ hz _ h => bridgePatch_owns_interior assign (fun B => (hAssign B).2) hz h)
      ((hC C hC').2.trans_le (Set.ncard_le_ncard
        (outside_bridgePatch assign (fun B => (hAssign B).2)))))

end Paper2.Surfaces.HegdeThomas
