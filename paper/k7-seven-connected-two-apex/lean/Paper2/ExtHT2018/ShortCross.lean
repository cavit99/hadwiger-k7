module

public import Paper2.ExtHT2018.CrossEscape
public import Paper2.ExtHT2018.Reroute

/-! A four-vertex facial rim yields a jump after replacing one segment. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas GraphMinor

variable {V : Type} {G : SimpleGraph V}
variable (M : Subdivision (kleinMesh 4) G)

private theorem triangle_is_maximal_clique {C : (kleinMesh 4).Subgraph}
    (hC : C ∈ TriangularDisks (kleinMesh 4)) {x : Vertex 4} (h : x ∉ C.verts) :
    ¬ (kleinMesh 4).IsClique (insert x C.verts) := by
  intro hc
  obtain ⟨D, hD, hsub, _⟩ := clique_in_triangular_disk le_rfl _ hc
  have hs := Set.ncard_le_ncard hsub
  rw [Set.ncard_insert_of_notMem h, hC.2.1, hD.2.1] at hs
  omega

/-- A cross with one interior point on its four-vertex facial rim,
together with an escape from that point, gives a complete minor of order seven. -/
theorem fixed_mesh_K7_of_four_rim_paths
    {a b c : Vertex 4} {d y : V}
    (hab : (kleinMesh 4).Adj a b) (hbc : (kleinMesh 4).Adj b c)
    (hca : (kleinMesh 4).Adj c a)
    (hd : d ∈ (M.path hab).support) (had : G.Adj (M.branch a) d)
    (hbd : G.Adj (M.branch b) d)
    (hy : y ∈ (M.image ⊤).verts \ (M.image (inducedSubgraph (kleinMesh 4) {a, b, c})).verts)
    (p : G.Walk (M.branch a) (M.branch b)) (hp : p.IsPath)
    (hpmeet : ∀ x ∈ p.support, x ∈ (M.image ⊤).verts → x = M.branch a ∨ x = M.branch b)
    (q : G.Walk (M.branch c) d)
    (hqmeet : ∀ x ∈ q.support, x ∈ (M.image ⊤).verts → x = M.branch c ∨ x = d)
    (s : G.Walk d y)
    (hsmeet : ∀ x ∈ s.support, x ∈ (M.image ⊤).verts → x = d ∨ x = y)
    (hpq : p.support.Disjoint q.support) (hps : p.support.Disjoint s.support) :
    HasK7Minor G := by
  classical
  let C := inducedSubgraph (kleinMesh 4) {a, b, c}
  have hC : C ∈ TriangularDisks (kleinMesh 4) := triangle_on hab hbc hca
  have hdOld : d ∈ (M.image ⊤).verts := Or.inr ⟨a, b, hab, hd⟩
  have hCmono : (M.image C).verts ⊆ (M.image ⊤).verts := by
    rintro x (⟨v, _, rfl⟩ | ⟨u, v, h, hx⟩)
    · exact Or.inl ⟨v, trivial, rfl⟩
    · exact Or.inr ⟨u, v, C.adj_sub h, hx⟩
  have habC : C.Adj a b := ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩
  have hdC : d ∈ (M.image C).verts := Or.inr ⟨a, b, habC, hd⟩
  have hyab : y ≠ M.branch a ∧ y ≠ M.branch b :=
    ⟨fun he => hy.2 (he ▸ Or.inl ⟨a, habC.fst_mem, rfl⟩),
      fun he => hy.2 (he ▸ Or.inl ⟨b, habC.snd_mem, rfl⟩)⟩
  obtain ⟨N, hbranch, hroute⟩ := M.exists_replaceSegment p hab hp hpmeet
  have hOldOrP {x : V} (hx : x ∈ (N.image ⊤).verts) :
      x ∈ (M.image ⊤).verts ∨ x ∈ p.support := by
    rcases hx with ⟨u, _, rfl⟩ | ⟨u, v, h, hx⟩
    · exact Or.inl (Or.inl ⟨u, trivial, congrArg (fun b : Vertex 4 ↪ V => b u) hbranch.symm⟩)
    · rcases (hroute ((⊤ : (kleinMesh 4).Subgraph).adj_sub h) x).mp hx with ⟨_, h⟩ | ⟨_, hx⟩
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨u, v, h, hx⟩)
  have hyPath : y ∉ (M.path hab).support := fun h => hy.2 (Or.inr ⟨a, b, habC, h⟩)
  have hyN : y ∈ (N.image ⊤).verts := by
    rcases hy.1 with ⟨u, _, rfl⟩ | ⟨u, v, h, hz⟩
    · exact Or.inl ⟨u, trivial, congrArg (fun b : Vertex 4 ↪ V => b u) hbranch⟩
    · refine Or.inr ⟨u, v, h, (hroute _ _).mpr (Or.inr ⟨?_, hz⟩)⟩
      intro he
      apply hyPath
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz
      · simpa only [M.reverse hab, Walk.support_reverse, List.mem_reverse] using hz
  have hyOff : y ∉ (N.image C).verts := by
    rintro (⟨u, hu, he⟩ | ⟨u, v, h, hx⟩)
    · exact hy.2 (Or.inl ⟨u, hu, (congrArg (fun b : Vertex 4 ↪ V => b u) hbranch).symm.trans he⟩)
    · rcases (hroute (C.adj_sub h) y).mp hx with ⟨_, h⟩ | ⟨_, hx⟩
      · exact (hpmeet y h hy.1).elim hyab.1 hyab.2
      · exact hy.2 (Or.inr ⟨u, v, h, hx⟩)
  have hdN : d ∉ (N.image ⊤).verts := by
    rintro (⟨u, _, he⟩ | ⟨u, v, h, hx⟩)
    · have he' : M.branch u = d :=
        (congrArg (fun b : Vertex 4 ↪ V => b u) hbranch).symm.trans he
      rcases M.no_inner_branch hab u (he'.symm ▸ hd) with rfl | rfl
      · exact had.ne he'
      · exact hbd.ne he'
    · rcases (hroute ((⊤ : (kleinMesh 4).Subgraph).adj_sub h) d).mp hx with ⟨_, h⟩ | ⟨hne, hx⟩
      · exact (hpmeet d h hdOld).elim had.ne.symm hbd.ne.symm
      · obtain ⟨z, he, hz, _⟩ := M.disjoint_paths hab h (fun h => hne h.symm) d hd hx
        rcases hz with rfl | rfl
        · exact had.ne he.symm
        · exact hbd.ne he.symm
  obtain ⟨u, hu, hnc⟩ := N.exists_nonconfluent_branch_of_outside hC (fun _ hx _ hy h => ⟨hx, hy, h⟩)
    (fun _ h _ hx _ hy hne => h.2.2 hx hy hne) (fun _ hx => triangle_is_maximal_clique hC hx) hyN hyOff
  have hr u : M.branch u ∈ (N.image ⊤).verts :=
    Or.inl ⟨u, trivial, congrArg (fun b : Vertex 4 ↪ V => b u) hbranch⟩
  have hsy x (hx : x ∈ s.support) (hN : x ∈ (N.image ⊤).verts) : x = y := by
    rcases hOldOrP hN with h | h
    · exact (hsmeet x hx h).resolve_left (fun he => hdN (he ▸ hN))
    · exact (hps h hx).elim
  have hqC x (hx : x ∈ q.support) (hN : x ∈ (N.image ⊤).verts) : x = M.branch c := by
    rcases hOldOrP hN with h | h
    · exact (hqmeet x hx h).resolve_right (fun he => hdN (he ▸ hN))
    · exact (hpq h hx).elim
  have huOld : M.branch u ∈ (M.image C).verts := Or.inl ⟨u, hu, rfl⟩
  have hne : M.branch u ≠ y := fun h => hy.2 (h ▸ huOld)
  have hroute' : ∃ r : G.Walk (M.branch u) y,
      ∀ x ∈ r.support, x ∈ (N.image ⊤).verts → x = M.branch u ∨ x = y := by
    have hu' : u = a ∨ u = b ∨ u = c := hu
    rcases hu' with rfl | rfl | rfl
    · refine ⟨.cons had s, ?_⟩
      intro x hx hxN
      rcases List.mem_cons.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (hsy x h hxN)
    · refine ⟨.cons hbd s, ?_⟩
      intro x hx hxN
      rcases List.mem_cons.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (hsy x h hxN)
    · refine ⟨q.append s, ?_⟩
      intro x hx hxN
      rw [Walk.support_append, List.mem_append] at hx
      exact hx.imp (fun h => hqC x h hxN) (fun h => hsy x (List.mem_of_mem_tail h) hxN)
  obtain ⟨r, hrmeet⟩ := hroute'
  let R := r.bypass
  have hR : ¬ R.Nil := Walk.not_nil_of_ne hne
  have hconcat := R.support_dropLast_concat hR
  have hnd := r.bypass_isPath.support_nodup
  change R.support.Nodup at hnd
  rw [← hconcat, List.nodup_append'] at hnd
  have hprefix x (hx : x ∈ R.dropLast.support) (hxN : x ∈ (N.image ⊤).verts) :
      x = M.branch u := by
    have hx' : x ∈ R.support := by rw [← hconcat]; exact List.mem_append_left _ hx
    exact (hrmeet x (r.support_bypass_subset_support hx') hxN).resolve_right
      (fun he => hnd.2.2 hx (he.symm ▸ List.mem_singleton_self y))
  obtain ⟨_, _, hE, ⟨L⟩⟩ := enlargement_of_jump le_rfl N (hr u) hyN hne R hprefix
    (by simpa only [hbranch] using hnc)
  obtain ⟨K⟩ := fixed_mesh_enlargement_hasK7Minor hE
  exact ⟨K.comp L⟩

/-- A crossed patch with a four-vertex rim cannot occur in a
weakly four-connected host without a complete minor of order seven. -/
theorem fixed_mesh_K7_of_four_vertex_cross [Finite V] (hG : WeaklyFourConnected G)
    {C : (kleinMesh 4).Subgraph} (hC : C ∈ TriangularDisks (kleinMesh 4))
    {K : G.Subgraph} (hCK : M.image C ≤ K)
    (hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image C).verts)
    (hown : ∀ x ∈ K.verts \ (M.image C).verts, ∀ y, G.Adj x y → K.Adj x y)
    {T : List V} (hlen : T.length = 4)
    (hT : {x | x ∈ T} = (M.image C).verts)
    (hTE : ∀ u v, (M.image C).Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v))
    (hcyc : HP25.IsCycleList K.spanningCoe T) (hcross : HP25.IsCrossed K.spanningCoe T) :
    HasK7Minor G := by
  classical
  let X := M.branch '' C.verts
  let B := (M.image ⊤).verts \ (M.image C).verts
  have hX : X ⊆ (M.image C).verts := Set.subset_union_left
  have hX3 : X.ncard = 3 := by
    rw [Set.ncard_image_of_injective _ M.branch.injective, hC.2.1]
  have hB : Disjoint K.verts B :=
    Set.disjoint_left.mpr (fun _ hk hb => hb.2 (hkiss ⟨hb.1, hk⟩))
  have hv x (hx : x ∈ T) : x ∈ K.verts := hCK.1 (hT ▸ hx)
  obtain ⟨d, y, hd, hy, s, _, _, hsK, hsB⟩ := exists_escape_from_crossed_patch hG hCK hown
    hcyc hv hcross hX hB hX3.le (fixed_mesh_face_outside M hC)
  have hsMeet x (hx : x ∈ s.support) (hxs : x ∈ (M.image ⊤).verts) : x = d ∨ x = y := by
    by_cases hxC : x ∈ (M.image C).verts
    · exact Or.inl (hsK x hx (hCK.1 hxC))
    · exact Or.inr (hsB x hx ⟨hxs, hxC⟩)
  have hC4 : (M.image C).verts.ncard = 4 := by
    have htSet : ({x | x ∈ T} : Set V) = (T.toFinset : Set V) := by ext; simp
    rw [← hT, htSet, ncard_coe_finset, List.toFinset_card_of_nodup hcyc.2.1, hlen]
  have hRim : insert d X = (M.image C).verts :=
    Set.eq_of_subset_of_ncard_le (insert_subset hd.1 hX)
      (by rw [Set.ncard_insert_of_notMem hd.2, hX3, hC4])
  have root {x : V} (hx : x ∈ (M.image C).verts) (hxd : x ≠ d) : x ∈ M.branch '' C.verts := by
    rw [← hRim] at hx
    exact hx.resolve_left hxd
  have hle : K.spanningCoe ≤ G := fun _ _ h => K.adj_sub h
  have belongs {u v : V} (p : K.spanningCoe.Walk u v) (hu : u ∈ K.verts)
      {x : V} (hx : x ∈ p.support) : x ∈ K.verts := by
    induction p with
    | @nil u =>
      have he : x = u := List.mem_singleton.mp hx
      exact he.symm ▸ hu
    | cons h p ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hu
      · exact ih (show _ from (Subgraph.Adj.snd_mem h)) hx
  have conclude {e g z : V} (he : (M.image C).Adj e d) (hg : (M.image C).Adj g d)
      (hnd : ([e, g, z, d] : List V).Nodup)
      (p : K.spanningCoe.Walk e g) (q : K.spanningCoe.Walk z d)
      (hp : HP25.IsTPath K.spanningCoe T p) (hq : HP25.IsTPath K.spanningCoe T q)
      (hpq : p.support.Disjoint q.support) : HasK7Minor G := by
    have hez := (List.pairwise_cons.mp hnd).1 z (by simp)
    have heg := (List.pairwise_cons.mp hnd).1 g (by simp)
    have hgz := (List.pairwise_cons.mp hnd.tail).1 z (by simp)
    have hzd := (List.pairwise_cons.mp hnd.tail.tail).1 d (by simp)
    obtain ⟨a, ha, rfl⟩ := root he.fst_mem (he.adj_sub.ne)
    obtain ⟨b, hb, rfl⟩ := root hg.fst_mem (hg.adj_sub.ne)
    obtain ⟨c, hc, rfl⟩ := root (hT ▸ hq.2.1) hzd
    have hab := hC.2.2 ha hb (fun he => heg (congrArg M.branch he))
    have hbc := hC.2.2 hb hc (fun he => hgz (congrArg M.branch he))
    have hca := hC.2.2 hc ha (fun he => hez (congrArg M.branch he.symm))
    have hCv : C.verts = {a, b, c} := by
      apply (Set.eq_of_subset_of_ncard_le (show ({a, b, c} : Set _) ⊆ C.verts from
        insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) ?_).symm
      have ha' : a ∉ ({b, c} : Set _) := by
        rintro (h | h)
        · exact hab.ne h
        · exact hca.ne h.symm
      have hb' : b ∉ ({c} : Set _) := hbc.ne
      rw [hC.2.1, Set.ncard_insert_of_notMem ha', Set.ncard_insert_of_notMem hb', Set.ncard_singleton]
    have hEq : C = inducedSubgraph (kleinMesh 4) {a, b, c} :=
      hC.1.trans (congrArg (inducedSubgraph (kleinMesh 4)) hCv)
    have hdNB : d ∉ Set.range M.branch := by
      rintro ⟨x, rfl⟩
      apply hd.2
      refine ⟨x, ?_, rfl⟩
      rcases hd.1 with ⟨v, hv, he⟩ | ⟨v, w, h, hx⟩
      · exact M.branch.injective he ▸ hv
      · rcases M.no_inner_branch (C.adj_sub h) x hx with rfl | rfl
        · exact h.fst_mem
        · exact h.snd_mem
    obtain ⟨u, v, h, he'⟩ := he
    have hdu := (Walk.mem_verts_toSubgraph _).mp he'.snd_mem
    obtain ⟨u', v', h', hg'⟩ := hg
    have hdv := (Walk.mem_verts_toSubgraph _).mp hg'.snd_mem
    have huv : s(u, v) = s(u', v') := by
      by_contra hne
      obtain ⟨u₀, he, _, _⟩ := M.disjoint_paths (C.adj_sub h) (C.adj_sub h') hne d hdu hdv
      exact hdNB ⟨u₀, he.symm⟩
    have hau := M.no_inner_branch (C.adj_sub h) a
      ((Walk.mem_verts_toSubgraph _).mp he'.fst_mem)
    have hbu : b = u ∨ b = v := by
      have h := M.no_inner_branch (C.adj_sub h') b
        ((Walk.mem_verts_toSubgraph _).mp hg'.fst_mem)
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    have hdPath : d ∈ (M.path hab).support := by
      rcases hau with rfl | rfl <;> rcases hbu with rfl | rfl
      · exact (hab.ne rfl).elim
      · exact hdu
      · simpa only [M.reverse hab, Walk.support_reverse, List.mem_reverse] using hdu
      · exact (hab.ne rfl).elim
    have hpmeet {u v : V} {w : K.spanningCoe.Walk u v} (hw : HP25.IsTPath K.spanningCoe T w) :
        ∀ x ∈ (w.mapLe hle).support, x ∈ (M.image ⊤).verts → x = u ∨ x = v := by
      intro x hx hxs
      have hs : (w.mapLe hle).support = w.support := Walk.support_mapLe_eq_support _ _
      rw [hs] at hx
      by_contra! hn
      exact (hw.2.2.2 x hx hn.1 hn.2).1
        (hT.symm ▸ hkiss ⟨hxs, belongs w (hv u hw.2.1) hx⟩)
    have hpS : (p.mapLe hle).support = p.support := Walk.support_mapLe_eq_support _ _
    have hqS : (q.mapLe hle).support = q.support := Walk.support_mapLe_eq_support _ _
    have hps : (p.mapLe hle).support.Disjoint s.support := by
      rw [hpS]
      intro x hx hxs
      have he := hsK x hxs (belongs p (hv _ hp.2.1) hx)
      exact hpq hx (he.symm ▸ q.end_mem_support)
    exact fixed_mesh_K7_of_four_rim_paths M hab hbc hca hdPath
      (he'.adj_sub) (hg'.adj_sub) (by simpa only [← hEq] using hy)
      (p.mapLe hle) (hp.1.mapLe hle) (hpmeet hp)
      (q.mapLe hle) (hpmeet hq) s hsMeet (by simpa only [hpS, hqS]) hps
  obtain ⟨a, b, c, e, p, q, horder, hp, hq, hpq⟩ := hcross
  have hTe := crossing_order_of_length_four hlen horder
  subst T
  have haC : (M.image C).Adj a c := (hTE a c).mpr ⟨(a, c), by simp [List.rotate], rfl⟩
  have hcC : (M.image C).Adj c b := (hTE c b).mpr ⟨(c, b), by simp [List.rotate], rfl⟩
  have hbC : (M.image C).Adj b e := (hTE b e).mpr ⟨(b, e), by simp [List.rotate], rfl⟩
  have heC : (M.image C).Adj e a := (hTE e a).mpr ⟨(e, a), by simp [List.rotate], rfl⟩
  have hpRev : HP25.IsTPath K.spanningCoe [a, c, b, e] p.reverse := by
    refine ⟨hp.1.reverse, hp.2.2.1, hp.2.1, ?_⟩
    intro x hx hxb hxa
    exact hp.2.2.2 x (by simpa using hx) hxa hxb
  have hqRev : HP25.IsTPath K.spanningCoe [a, c, b, e] q.reverse := by
    refine ⟨hq.1.reverse, hq.2.2.1, hq.2.1, ?_⟩
    intro x hx hxe hxc
    exact hq.2.2.2 x (by simpa using hx) hxc hxe
  have hdT : d ∈ [a, c, b, e] := by
    change d ∈ {x | x ∈ [a, c, b, e]}
    rw [hT]
    exact hd.1
  have hdpos : d = a ∨ d = c ∨ d = b ∨ d = e := by simpa using hdT
  have hnd := hcyc.2.1
  rcases hdpos with rfl | rfl | rfl | rfl
  · exact conclude haC.symm heC (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, eq_comm] at hnd ⊢
      tauto)
      q p.reverse hq hpRev (fun x hx hy => hpq (by simpa using hy) hx)
  · exact conclude haC hcC.symm (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, eq_comm] at hnd ⊢
      tauto)
      p q.reverse hp hqRev (fun x hx hy => hpq hx (by simpa using hy))
  · exact conclude hcC hbC.symm (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, eq_comm] at hnd ⊢
      tauto)
      q p hq hp hpq.symm
  · exact conclude heC.symm hbC (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, eq_comm] at hnd ⊢
      tauto)
      p q hp hq hpq

/-- The locally planar extension alternative holds when the fixed mesh
has a subdivision with at most four vertices on every facial rim. -/
theorem fixed_mesh_locallyPlanar_or_K7_of_short_rims [Finite V]
    (hG : WeaklyFourConnected G)
    (hshort : ∀ C ∈ TriangularDisks (kleinMesh 4), (M.image C).verts.ncard ≤ 4) :
    HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G ∨ HasK7Minor G := by
  classical
  by_contra! hn
  obtain ⟨assign, hAssign, _, ⟨C, hC, rfl⟩, T, hT, hTE, hcyc, hcross⟩ :=
    fixed_mesh_face_cross hG M hn.2 hn.1
  let K := bridgePatch assign (M.image C)
  have hout := outside_bridgePatch (C := M.image C) assign (fun B => (hAssign B).2)
  have hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image C).verts := by
    intro x hx
    by_contra h
    exact hout ⟨hx.1, h⟩ hx.2
  have hlen : T.length = 4 := by
    have huv := hshort C hC
    have htSet : ({x | x ∈ T} : Set V) = (T.toFinset : Set V) := by ext; simp
    rw [← hT, htSet, ncard_coe_finset, List.toFinset_card_of_nodup hcyc.2.1] at huv
    have hge := crossing_length_ge_four hcross
    omega
  exact hn.2 (fixed_mesh_K7_of_four_vertex_cross M hG hC le_sup_left hkiss
    (fun _ hx _ h => bridgePatch_owns_interior assign (fun B => (hAssign B).2) hx h)
    hlen hT hTE hcyc hcross)

end Paper2.Surfaces.KleinSquareMesh
