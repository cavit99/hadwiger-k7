module

public import Paper2.ExtHT2018.KleinJump
public import Paper2.ExtHT2018.PatchSociety
import GraphMinor.HP25.Completion

/-! The cross-or-local-planarity alternative for a subdivision of the fixed mesh. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private theorem path_intersection (M : Subdivision F G) {a b c : U}
    (hab : F.Adj a b) (hbc : F.Adj b c) (hac : a ≠ c)
    {z : V} (hz : z ∈ (M.path hab).support) (hz' : z ∈ (M.path hbc).support) :
    z = M.branch b := by
  have he : s(a, b) ≠ s(b, c) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hab.ne h
    · exact hac h
  obtain ⟨x, rfl, h₁, h₂⟩ := M.disjoint_paths hab hbc he z hz hz'
  exact congrArg M.branch (h₁.resolve_left (fun h =>
    h₂.elim (fun h' => hab.ne (h.symm.trans h')) (fun h' => hac (h.symm.trans h'))))

private theorem start_not_mem_tail {x y : V} {w : G.Walk x y} (hw : w.IsPath) :
    x ∉ w.support.tail := by
  have h := hw.support_nodup
  rw [← w.cons_map_snd_darts, List.nodup_cons] at h
  rw [← w.map_snd_darts]
  exact h.1

/-- Concatenating the three segment paths gives the facial circuit. -/
theorem triangle_walk [Finite U] (M : Subdivision F G) {a b c : U}
    (hab : F.Adj a b) (hbc : F.Adj b c) (hca : F.Adj c a) :
    let w := ((M.path hab).append (M.path hbc)).append (M.path hca)
    w.IsCycle ∧ w.toSubgraph = M.image (inducedSubgraph F {a, b, c}) := by
  let p := M.path hab
  let q := M.path hbc
  let r := M.path hca
  have pq : (p.append q).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨(M.isPath hab).support_nodup, (M.isPath hbc).support_nodup.tail, ?_⟩
    intro z hz hz'
    have he := M.path_intersection hab hbc hca.ne.symm hz (List.mem_of_mem_tail hz')
    exact start_not_mem_tail (M.isPath hbc) (he ▸ hz')
  have dr : (p.append q).support.tail.Disjoint r.support.tail := by
    intro z hz hz'
    have hzr := List.mem_of_mem_tail hz'
    have h := List.mem_of_mem_tail hz
    rw [Walk.support_append, List.mem_append] at h
    rcases h with h | h
    · have he := M.path_intersection hca hab hbc.ne.symm hzr h
      exact start_not_mem_tail pq (he ▸ hz)
    · have he := M.path_intersection hbc hca hab.ne.symm (List.mem_of_mem_tail h) hzr
      exact start_not_mem_tail (M.isPath hca) (he ▸ hz')
  have hp : 0 < p.length := Walk.not_nil_iff_lt_length.mp
    (fun h => hab.ne (M.branch.injective h.eq))
  have hq : 0 < q.length := Walk.not_nil_iff_lt_length.mp
    (fun h => hbc.ne (M.branch.injective h.eq))
  refine ⟨pq.isCycle_append (M.isPath hca) dr (Or.inl (by rw [Walk.length_append]; omega)), ?_⟩
  rw [Walk.toSubgraph_append, Walk.toSubgraph_append]
  let C := inducedSubgraph F {a, b, c}
  change p.toSubgraph ⊔ q.toSubgraph ⊔ r.toSubgraph = M.image C
  have habC : C.Adj a b := ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩
  have hbcC : C.Adj b c := ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc⟩
  have hcaC : C.Adj c a := ⟨Or.inr (Or.inr rfl), Or.inl rfl, hca⟩
  have edge_path {u v : U} (h : C.Adj u v) :
      (M.path (C.adj_sub h)).toSubgraph ≤ M.image C :=
    ⟨fun _ hz => Or.inr ⟨u, v, h, (Walk.mem_verts_toSubgraph _).mp hz⟩,
      fun _ _ hz => ⟨u, v, h, hz⟩⟩
  apply le_antisymm (sup_le (sup_le (edge_path habC) (edge_path hbcC)) (edge_path hcaC))
  have path_le {u v : U} (h : C.Adj u v) :
      (M.path (C.adj_sub h)).toSubgraph ≤ p.toSubgraph ⊔ q.toSubgraph ⊔ r.toSubgraph := by
    have he : s(u, v) ∈ C.edgeSet := h
    rw [induced_triangle_edgeSet hab hbc hca] at he
    rcases he with he | he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_sup_left.trans le_sup_left
      · rw [M.reverse hab, Walk.toSubgraph_reverse]
        exact le_sup_left.trans le_sup_left
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_sup_right.trans le_sup_left
      · rw [M.reverse hbc, Walk.toSubgraph_reverse]
        exact le_sup_right.trans le_sup_left
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [M.reverse hca, Walk.toSubgraph_reverse]
        exact le_sup_right
      · exact le_sup_right
  refine ⟨?_, fun _ _ ⟨u, v, h, hxy⟩ => (path_le h).2 hxy⟩
  rintro x (⟨u, hu, rfl⟩ | ⟨u, v, h, hx⟩)
  · change u ∈ ({a, b, c} : Set U) at hu
    rcases hu with rfl | rfl | rfl
    · exact Or.inl (Or.inl ((Walk.mem_verts_toSubgraph p).mpr p.start_mem_support))
    · exact Or.inl (Or.inr ((Walk.mem_verts_toSubgraph q).mpr q.start_mem_support))
    · exact Or.inr ((Walk.mem_verts_toSubgraph r).mpr r.start_mem_support)
  · exact (path_le h).1 ((Walk.mem_verts_toSubgraph _).mpr hx)

/-- The three segments of a subdivided triangle form a circuit. -/
theorem image_triangle_isCircuit [Finite U] (M : Subdivision F G) {a b c : U}
    (hab : F.Adj a b) (hbc : F.Adj b c) (hca : F.Adj c a) :
    IsCircuit (M.image (inducedSubgraph F {a, b, c})) :=
  ⟨M.branch a, ((M.path hab).append (M.path hbc)).append (M.path hca),
    (M.triangle_walk hab hbc hca).1, (M.triangle_walk hab hbc hca).2⟩

end Paper2.Surfaces.HegdeThomas.Subdivision

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas GraphMinor

/-- The subdivision has at least two vertices off each facial triangle. -/
theorem fixed_mesh_face_outside {V : Type} [Finite V] {G : SimpleGraph V}
    (M : Subdivision (kleinMesh 4) G) {C : (kleinMesh 4).Subgraph}
    (hC : C ∈ TriangularDisks (kleinMesh 4)) :
    1 < ((M.image ⊤).verts \ (M.image C).verts).ncard := by
  have hsub : M.branch '' C.vertsᶜ ⊆ (M.image ⊤).verts \ (M.image C).verts := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Or.inl ⟨x, trivial, rfl⟩, ?_⟩
    rintro (⟨y, hy, he⟩ | ⟨a, b, h, ha⟩)
    · exact hx (M.branch.injective he ▸ hy)
    · rcases M.no_inner_branch (C.adj_sub h) x ha with rfl | rfl
      · exact hx h.fst_mem
      · exact hx h.snd_mem
  apply Nat.lt_of_lt_of_le ?_ (Set.ncard_le_ncard hsub)
  rw [Set.ncard_image_of_injective _ M.branch.injective, ncard_compl, hC.2.1]
  change 1 < Nat.card (Fin 4 × Fin 8) - 3
  simp

/-- A weakly four-connected, seven-clique-minor-free host with a subdivision of
the fixed Klein mesh and no locally planar extension contains a cross in
the patch assigned to some facial triangle of that subdivision. -/
theorem fixed_mesh_face_cross {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : WeaklyFourConnected G) (M : Subdivision (kleinMesh 4) G) (hfree : ¬ HasK7Minor G)
    (hnot : ¬ HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G) :
    ∃ assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph,
      (∀ B, assign B ∈ M.image '' TriangularDisks (kleinMesh 4) ∧
        B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts) ∧
      ∃ C ∈ M.image '' TriangularDisks (kleinMesh 4), ∃ T : List V,
        {x | x ∈ T} = C.verts ∧
        (∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v)) ∧
        HP25.IsCycleList (bridgePatch assign C).spanningCoe T ∧
        HP25.IsCrossed (bridgePatch assign C).spanningCoe T := by
  obtain ⟨assign, hAssign⟩ := fixed_mesh_bridge_assignment M hfree
  refine ⟨assign, hAssign, ?_⟩
  have hBoundary : ∀ C' ∈ M.image '' TriangularDisks (kleinMesh 4),
      IsCircuit C' ∧ 1 < ((M.image ⊤).verts \ C'.verts).ncard := by
    rintro _ ⟨C, hC, rfl⟩
    constructor
    · obtain ⟨a, b, c, hab, hac, hbc, he⟩ := ncard_eq_three.mp hC.2.1
      have hv : C = inducedSubgraph (kleinMesh 4) {a, b, c} :=
        hC.1.trans (congrArg (inducedSubgraph (kleinMesh 4)) he)
      have hclique := hC.2.2
      rw [he] at hclique
      rw [hv]
      exact M.image_triangle_isCircuit
        (hclique (Or.inl rfl) (Or.inr (Or.inl rfl)) hab)
        (hclique (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc)
        (hclique (Or.inr (Or.inr rfl)) (Or.inl rfl) hac.symm)
    · exact fixed_mesh_face_outside M hC
  apply (locallyPlanar_or_assigned_cross_of_weaklyFourConnected hG assign hAssign hBoundary).resolve_left
  intro hp
  exact hnot ⟨⟨_, _, _⟩, Relation.ReflTransGen.refl, M, hp⟩

/-- A weakly four-connected, seven-clique-minor-free graph containing the fixed
Klein mesh as a subgraph has a locally planar extension. -/
theorem fixed_mesh_locallyPlanar_of_subgraph {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : WeaklyFourConnected G) (hfree : ¬ HasK7Minor G)
    (f : kleinMesh 4 →g G) (hf : Function.Injective f) :
    HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G := by
  classical
  by_contra hn
  obtain ⟨_, _, _, ⟨C, hC, rfl⟩, T, hT, _, hcyc, hcross⟩ :=
    fixed_mesh_face_cross hG (Subdivision.ofHom f hf) hfree hn
  have hc : ({x | x ∈ T} : Set V).ncard = 3 := by
    rw [hT, Subdivision.image_ofHom_verts, Set.ncard_image_of_injective _ hf, hC.2.1]
  have he : ({x | x ∈ T} : Set V) = (T.toFinset : Set V) := by ext; simp
  rw [he, ncard_coe_finset, List.toFinset_card_of_nodup hcyc.2.1] at hc
  exact HP25.not_isCrossed_of_length_le_three hc.le hcross

end Paper2.Surfaces.KleinSquareMesh
