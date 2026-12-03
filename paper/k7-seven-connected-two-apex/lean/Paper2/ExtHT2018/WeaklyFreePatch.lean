module

public import Paper2.ExtHT2018.IncidentCross
public import Paper2.ExtHT2018.KleinCrossPromotion
public import Paper2.ExtHT2018.NoExpansionJumps
public import Paper2.ExtHT2018.CycleOrientation
public import Paper2.ExtHT2018.SmallCircuits
public import Paper2.ExtHT2018.TriangleAttachment
public import Paper2.ExtHT2018.NormaliseSameSegment
public import Paper2.ExtHT2018.SharedSegment

/-! A weakly free cross in a split-saturated patch of a conforming Klein expansion. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas GraphMinor

/-- A weakly free cross in a patch of a split-saturated conforming
subdivision forces a complete minor of order seven. -/
theorem fixed_mesh_K7_of_weakly_free_patch_cross {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : WeaklyFourConnected G) {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (hmax : ∀ (v : A.Vertex) (S : Split A.graph v), ¬ IsMinor S.graph G)
    (M : Subdivision A.graph G) {C : A.graph.Subgraph} (hCD : C ∈ A.disks)
    {K : G.Subgraph} (hCK : M.image C ≤ K)
    (hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image C).verts)
    (hown : ∀ x ∈ K.verts \ (M.image C).verts, ∀ y, G.Adj x y → K.Adj x y)
    {x y z w : V} (hcyc : CyclicFour (M.image C) x y z w)
    (p : K.spanningCoe.Walk x z) (q : K.spanningCoe.Walk y w) (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support)
    (hF1 : ∀ ⦃a b⦄ (e : C.Adj a b),
      ¬ (x ∈ (M.path (C.adj_sub e)).support ∧ z ∈ (M.path (C.adj_sub e)).support) ∧
      ¬ (y ∈ (M.path (C.adj_sub e)).support ∧ w ∈ (M.path (C.adj_sub e)).support))
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = z)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = y ∨ t = w) : HasK7Minor G := by
  classical
  by_contra hfree
  have hmin : MinDegree (kleinMesh 4) 3 :=
    fun a => Nat.le_trans (by decide) (minDegree_of_connected (kleinMesh_fourConnected le_rfl) a)
  obtain ⟨hfinite,hdegree⟩ := finite_minDegree_of_expansion hexp hmin
  let _ : Finite A.Vertex := hfinite
  have hC := (circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1).2 C hCD
  let k : K.spanningCoe ≤ G := fun _ _ h => K.adj_sub h
  let P := p.mapLe k
  let Q := q.mapLe k
  have hP : P.IsPath := hp.mapLe k
  have hQ : Q.IsPath := hq.mapLe k
  have hDisj : P.support.Disjoint Q.support := by
    simpa only [P,Q,Walk.support_mapLe_eq_support] using hd
  have hPS : ∀ t ∈ P.support, t ∈ (M.image ⊤).verts → t = x ∨ t = z := by
    simpa only [P,Walk.support_mapLe_eq_support] using hpS
  have hQS : ∀ t ∈ Q.support, t ∈ (M.image ⊤).verts → t = y ∨ t = w := by
    simpa only [Q,Walk.support_mapLe_eq_support] using hqS
  have hF2 {a b c : A.Vertex} (e : C.Adj a b) (e' : C.Adj a c) (hne : b ≠ c) :
      ∃ t ∈ ({x,y,z,w} : Set V),
        t ∉ (M.path (C.adj_sub e)).support ∧ t ∉ (M.path (C.adj_sub e')).support := by
    by_contra hn
    have hCover (t : V) (ht : t ∈ ({x,y,z,w} : Set V)) :
        t ∈ (M.path (C.adj_sub e)).support ∨ t ∈ (M.path (C.adj_sub e')).support := by
      by_contra! hOut
      exact hn ⟨t,ht,hOut⟩
    rcases M.weakly_free_cross_on_incident_segments hC e e' hne (hdegree a)
      hcyc hCover hF1 P Q hP hQ hDisj hPS hQS with
      ⟨S,hS⟩ | ⟨hv,hM⟩
    · exact hmax a S hS
    · obtain ⟨B,hB,_,hBranch⟩ := fixed_mesh_branch_cross_of_twin hexp hG hfree hv hM
      exact hfree (fixed_mesh_K7_of_branch_cross hB hG hBranch)
  by_cases hLarge : 4 ≤ C.verts.ncard
  · obtain ⟨hFace,hxy,hxz,hxw,hyz,hyw,hzw⟩ := hcyc.corner_facts
    let marks : Fin 4 → V := ![x,y,z,w]
    have hInj : Function.Injective marks := by
      intro i j he
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact (hxy he).elim | exact (hxy he.symm).elim
        | exact (hxz he).elim | exact (hxz he.symm).elim
        | exact (hxw he).elim | exact (hxw he.symm).elim
        | exact (hyz he).elim | exact (hyz he.symm).elim
        | exact (hyw he).elim | exact (hyw he.symm).elim
        | exact (hzw he).elim | exact (hzw he.symm).elim
    let f : Fin 4 ↪ V := ⟨marks,hInj⟩
    have hfFace (i : Fin 4) : f i ∈ (M.image C).verts := by
      fin_cases i
      · exact hFace (Or.inl rfl)
      · exact hFace (Or.inr (Or.inl rfl))
      · exact hFace (Or.inr (Or.inr (Or.inl rfl)))
      · exact hFace (Or.inr (Or.inr (Or.inr rfl)))
    have hfF2 {a b c : A.Vertex} (e : C.Adj a b) (e' : C.Adj a c) (hne : b ≠ c) :
        ∃ i, f i ∉ (M.path (C.adj_sub e)).support ∧ f i ∉ (M.path (C.adj_sub e')).support := by
      obtain ⟨t,ht,h⟩ := hF2 e e' hne
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
    exact hfree (fixed_mesh_K7_of_free_expansion_cross hexp hG M hCD hLarge f hfFace
      hcyc hF1 (fun _ _ _ e e' hne => hfF2 e e' hne) P Q hP hQ hPS hQS hDisj)
  obtain ⟨a,b,c,hab,hbc,hca,hCeq⟩ := hC.exists_triangle_of_ncard_lt_four (Nat.lt_of_not_ge hLarge)
  subst C
  let e₀ := (inducedSubgraph A.graph {a,b,c}).adj_sub hab
  let e₁ := (inducedSubgraph A.graph {a,b,c}).adj_sub hbc
  let e₂ := (inducedSubgraph A.graph {a,b,c}).adj_sub hca
  have reverse_mem {u v : A.Vertex} (e : A.graph.Adj u v) (t : V) :
      t ∈ (M.path e.symm).support ↔ t ∈ (M.path e).support := by
    rw [M.reverse e,Walk.support_reverse,List.mem_reverse]
  have reorder {t : V} (ht : t ∈ ({x,y,z,w} : Set V)) : t ∈ ({x,z,y,w} : Set V) := by
    rcases ht with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have hfeet : FreeCrossFeet (triangularSegments M e₀ e₁ e₂) x z y w := by
    refine ⟨?_,?_⟩
    · intro i
      fin_cases i
      · exact hF1 hab
      · exact hF1 hbc
      · exact hF1 hca
    · intro i
      fin_cases i
      · obtain ⟨t,ht,ht₁,ht₂⟩ := hF2 hbc.symm hca hab.ne.symm
        refine ⟨t,reorder ht,?_⟩
        intro j hj
        fin_cases j
        · exact (hj rfl).elim
        · exact fun h => ht₁ ((reverse_mem e₁ t).mpr h)
        · exact ht₂
      · obtain ⟨t,ht,ht₀,ht₂⟩ := hF2 hab hca.symm hbc.ne
        refine ⟨t,reorder ht,?_⟩
        intro j hj
        fin_cases j
        · exact ht₀
        · exact (hj rfl).elim
        · exact fun h => ht₂ ((reverse_mem e₂ t).mpr h)
      · obtain ⟨t,ht,ht₀,ht₁⟩ := hF2 hab.symm hbc hca.ne.symm
        refine ⟨t,reorder ht,?_⟩
        intro j hj
        fin_cases j
        · exact fun h => ht₀ ((reverse_mem e₀ t).mpr h)
        · exact ht₁
        · exact (hj rfl).elim
  have hImage : M.image (inducedSubgraph A.graph {a,b,c}) ≤ M.image ⊤ :=
    M.image_le_top _
  have hFree := hcyc.isFreeCrossed_on_cycle (((M.path e₀).append (M.path e₁)).append (M.path e₂))
    (M.triangle_walk e₀ e₁ e₂).1 (M.triangle_walk e₀ e₁ e₂).2 p q
    hp hq
    (fun t ht hs => hpS t ht (hImage.1 hs)) (fun t ht hs => hqS t ht (hImage.1 hs)) hd hfeet
  obtain ⟨u,v,t,huv,htu,htv,hn,hm⟩ := fixed_mesh_tEdge_of_free_expansion_triangle hG hexp M
    e₀ e₁ e₂ hCD hCK hkiss hown hFree
  exact hfree (fixed_mesh_K7_of_weak_tEdge hG hexp huv htu htv hn hm)

/-- A clean weakly free cross has both legs assigned to its own patch.
The same conclusion applies after rerouting the subdivision. -/
theorem fixed_mesh_K7_of_clean_weakly_free_cross {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : WeaklyFourConnected G) {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (hmax : ∀ (v : A.Vertex) (S : Split A.graph v), ¬ IsMinor S.graph G)
    (M : Subdivision A.graph G) {C : A.graph.Subgraph} (hCD : C ∈ A.disks)
    (hcross : M.HasCleanWeaklyFreeCross C) : HasK7Minor G := by
  classical
  by_contra hfree
  obtain ⟨x,y,z,w,p,q,hcyc,hp,hq,hd,hpS,hqS,hF1⟩ := hcross
  obtain ⟨assign,hAssign⟩ := fixed_mesh_expansion_bridge_assignment hG hfree hexp M
  have hAttach (B : {B : G.Subgraph // IsBridge (M.image ⊤) B}) := (hAssign B).2
  have hD := diskIntersections_of_expansion hexp triangular_diskIntersections
  have hInd := expansion_disks_induced rfl hexp C hCD
  obtain ⟨hFace,_,hxz,_,_,hyw,_⟩ := hcyc.corner_facts
  have hx : x ∈ (M.image C).verts := hFace (Or.inl rfl)
  have hy : y ∈ (M.image C).verts := hFace (Or.inr (Or.inl rfl))
  have hz : z ∈ (M.image C).verts := hFace (Or.inr (Or.inr (Or.inl rfl)))
  have hw : w ∈ (M.image C).verts := hFace (Or.inr (Or.inr (Or.inr rfl)))
  have hpOff : ¬ (M.image ⊤).Adj x z :=
    fun h => hcyc.diagonal_not_adj (M.image_adj_of_induced hInd hx hz h)
  have hqOff : ¬ (M.image ⊤).Adj y w :=
    fun h => hcyc.rotate_one.diagonal_not_adj (M.image_adj_of_induced hInd hy hw h)
  obtain ⟨B,hB,hpB⟩ := M.clean_path_in_assigned_bridge hD hCD assign hAssign hx hz hxz
    (fun _ _ e => (hF1 e).1) hp hpS hpOff
  obtain ⟨D,hD',hqD⟩ := M.clean_path_in_assigned_bridge hD hCD assign hAssign hy hw hyw
    (fun _ _ e => (hF1 e).2) hq hqS hqOff
  let K := bridgePatch assign (M.image C)
  have bridge_le {B : {B : G.Subgraph // IsBridge (M.image ⊤) B}} (hB : assign B = M.image C) :
      B.val ≤ K := by
    change B.val ≤ M.image C ⊔ ⨆ D, ⨆ (_ : assign D = M.image C), D.val
    refine le_sup_of_le_right ?_
    exact le_iSup_of_le B (le_iSup_of_le hB le_rfl)
  have transfer {s t : V} (p : G.Walk s t) (hpK : p.toSubgraph ≤ K) :
      ∀ e ∈ p.edges, e ∈ K.spanningCoe.edgeSet := by
    intro e he
    rw [Subgraph.edgeSet_spanningCoe]
    exact Subgraph.edgeSet_mono hpK (by rwa [Walk.edgeSet_toSubgraph])
  have hpE := transfer p (hpB.trans (bridge_le hB))
  have hqE := transfer q (hqD.trans (bridge_le hD'))
  let P := p.transfer K.spanningCoe hpE
  let Q := q.transfer K.spanningCoe hqE
  have hP : P.support = p.support := Walk.support_transfer p hpE
  have hQ : Q.support = q.support := Walk.support_transfer q hqE
  have hCK : M.image C ≤ K := le_sup_left
  have hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image C).verts := by
    intro t ht
    by_contra hn
    exact outside_bridgePatch assign hAttach ⟨ht.1,hn⟩ ht.2
  exact hfree (fixed_mesh_K7_of_weakly_free_patch_cross hG hexp hmax M hCD hCK hkiss
    (fun _ hx _ hxy => bridgePatch_owns_interior assign hAttach hx hxy) hcyc
    P Q (hp.transfer hpE) (hq.transfer hqE) (by rwa [hP,hQ]) hF1
    (by rwa [hP]) (by rwa [hQ]))

end Paper2.Surfaces.KleinSquareMesh
