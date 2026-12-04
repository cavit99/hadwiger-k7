module

public import Paper2.ExtLinkages.TargetReturns
import Paper2.ExtLinkages.TemplatePaths
import Paper2.ExtLinkages.CapDecomposition
import Paper2.ExtLinkages.SpecialPockets
import GraphMinor.GM09.Basic
import GraphMinor.GM22.Section3
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A trivalent target outside the inner cuff has a special return
when paths on the target cannot join distinct outer leaves there. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09 GraphMinor.GM22 GraphMinor.Surface

private theorem two_exits_of_at_most_one_blocked {blocked : Fin 3 → Prop}
    (h : ∀ i j, blocked i → blocked j → i = j) :
    ∃ i j : Fin 3, i ≠ j ∧ ¬ blocked i ∧ ¬ blocked j := by
  classical
  by_cases h₀ : blocked 0
  · exact ⟨1, 2, by decide, fun h₁ => (by decide : (0 : Fin 3) ≠ 1) (h 0 1 h₀ h₁),
      fun h₂ => (by decide : (0 : Fin 3) ≠ 2) (h 0 2 h₀ h₂)⟩
  · by_cases h₁ : blocked 1
    · exact ⟨0, 2, by decide, h₀, fun h₂ => (by decide : (1 : Fin 3) ≠ 2) (h 1 2 h₁ h₂)⟩
    · exact ⟨0, 1, by decide, h₀, h₁⟩

/-- An exterior component of the target sees at most one of its fixed
leaves. If it contains a junction, one of its junctions has at least
two arms reaching the inner cuff before meeting another centre. -/
theorem target_special_return_of_no_exterior_leaf_path {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {n r : ℕ} {J : TargetTemplate n r} {fixed c : Fin n → V} (hc : J.Placement fixed c)
    (hleaves : ∀ i ∈ J.leaves, fixed i ∈ N.Ω.bar)
    (P : SubdivisionPaths S.G c J.a J.b)
    (hno : ∀ {A : Graph V E} {x y : V}, A ≤ P.supportGraph →
      IsGraphPathWithEnds N.G A x y → x ∈ N.Ω.bar → y ∈ N.Ω.bar → x = y)
    (hout : ∃ i ∉ J.leaves, c i ∈ V(N.G) \ N.Ω₀.bar) :
    ∃ (R : InnerReturn D) (i : Fin n), i ∉ J.leaves ∧ R.graph ≤ P.supportGraph ∧
      (V(R.graph) \ N.Ω₀.bar) ∩ range c = {c i} := by
  classical
  obtain ⟨v, hv, hvout⟩ := hout
  let blocked (e : Fin r) := P.path e ≤ N.G ∧ Disjoint V(P.path e) N.Ω₀.bar
  let H := SimpleGraph.fromEdgeSet {x | ∃ e, blocked e ∧ s(J.a e, J.b e) = x}
  have edge {x y : Fin n} (h : H.Adj x y) : ∃ e, J.Joins e x y ∧ blocked e := by
    obtain ⟨⟨e, he, hxy⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp h
    exact ⟨e, Sym2.eq_iff.mp hxy, he⟩
  have adj {x y : Fin n} {e : Fin r} (h : J.Joins e x y) (he : blocked e) : H.Adj x y := by
    apply (SimpleGraph.fromEdgeSet_adj _).mpr
    refine ⟨⟨e, he, h.label J⟩, ?_⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact fun hxy => J.noLoop e (ha.trans (hxy.trans hb.symm))
    · exact fun hxy => J.noLoop e (ha.trans (hxy.symm.trans hb.symm))
  have hHle : H ≤ SimpleGraph.fromEdgeSet (range fun e => s(J.a e, J.b e)) := by
    intro x y h
    obtain ⟨e, he, _⟩ := edge h
    exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨e, he.label J⟩, h.ne⟩
  have hH := SimpleGraph.IsAcyclic.anti hHle J.forest
  have path {e : Fin r} {x y : Fin n} (he : J.Joins e x y) :
      IsGraphPathWithEnds S.G (P.path e) (c x) (c y) := by
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simpa only [ha, hb] using P.ends e
    · simpa only [ha, hb] using (P.ends e).symm
  let X := subgraphInter S.G P.supportGraph N.G
  have hXN : X ≤ N.G := subgraphInter_le_right P.supportGraph_le hcomp.1.1.2.1
  have hXP : X ≤ P.supportGraph := subgraphInter_le_left P.supportGraph_le hcomp.1.1.2.1
  have transport {x y : Fin n} (W : H.Walk x y) (hx : c x ∈ V(X)) :
      Nonempty (GraphWalk X (c x) (c y)) := by
    induction W with
    | nil => exact ⟨.nil hx⟩
    | cons h _ ih =>
      obtain ⟨e, he, hblock⟩ := edge h
      have hP := path he
      have hpe : P.path e ≤ X := le_subgraphInter P.supportGraph_le hcomp.1.1.2.1
        (P.path_le_supportGraph e) hblock.1
      have hnext := hpe.vertexSet_mono hP.right_mem
      obtain ⟨_, W, _⟩ := hP
      obtain ⟨W', _, _⟩ := exists_walk_up_of_le hpe W
      obtain ⟨Q⟩ := ih hnext
      exact ⟨W'.append Q⟩
  have centre_support (i : Fin n) : c i ∈ V(P.supportGraph) := by
    obtain ⟨e, he⟩ := J.exists_incident_edge i
    apply (P.path_le_supportGraph e).vertexSet_mono
    rcases he with h | h
    · exact h ▸ (P.ends e).left_mem
    · exact h ▸ (P.ends e).right_mem
  let C := H.connectedComponentMk v
  have hvC : v ∈ C.supp := rfl
  have carry {x y : Fin n} (W : H.Walk x y) (hx : c x ∈ V(N.G) \ N.Ω₀.bar) :
      c y ∈ V(N.G) \ N.Ω₀.bar := by
    induction W with
    | nil => exact hx
    | cons h _ ih =>
      obtain ⟨e, he, hblock⟩ := edge h
      exact ih ⟨hblock.1.vertexSet_mono (path he).right_mem,
        fun hs => Set.disjoint_left.mp hblock.2 (path he).right_mem hs⟩
  have component_out (i : C) : c i.val ∈ V(N.G) \ N.Ω₀.bar := by
    obtain ⟨W⟩ := C.reachable_of_mem_supp hvC i.property
    exact carry W hvout
  have leaf_set_subsingleton : {i : C | i.val ∈ J.leaves}.Subsingleton := by
    intro x hx y hy
    obtain ⟨W⟩ := C.reachable_of_mem_supp x.property y.property
    obtain ⟨U⟩ := transport W ⟨centre_support x.val, (component_out x).1⟩
    obtain ⟨U', hU', _, _⟩ := exists_isSimple_subwalk U
    have hP' := isGraphPathWithEnds_walkSubgraph hU'
    have hxbar : c x.val ∈ N.Ω.bar := (hc.1 _ hx).symm ▸ hleaves _ hx
    have hybar : c y.val ∈ N.Ω.bar := (hc.1 _ hy).symm ▸ hleaves _ hy
    have heq := hno (hP'.le.trans hXP) (hP'.mono hXN) hxbar hybar
    apply Subtype.ext
    by_contra hn
    rcases (hc.2 _ _ hn heq).1 with h | h
    · exact h.2 hy
    · exact h.2 hx
  have exists_junction : ∃ i : C, i.val ∉ J.leaves ∧ ∀ x y, H.Adj i.val x → H.Adj i.val y → x = y := by
    rcases subsingleton_or_nontrivial C with hs | hn
    · exact ⟨⟨v, hvC⟩, hv, fun x y hx hy => congrArg Subtype.val
        (hs.elim (⟨x, C.mem_supp_of_adj_mem_supp hvC hx⟩ : C) ⟨y, C.mem_supp_of_adj_mem_supp hvC hy⟩)⟩
    · let _ : Nontrivial C := hn
      let _ := Fintype.ofFinite C
      obtain ⟨x, y, hxy, hx, hy⟩ := (hH.isTree_connectedComponent C).exists_ne_and_degree_eq_one
      have one_neighbor (i : C) (hi : C.toSimpleGraph.degree i = 1) :
          ∀ x y, H.Adj i.val x → H.Adj i.val y → x = y := by
        obtain ⟨_, _, hu⟩ := (degree_eq_one_iff_existsUnique_adj.mp hi)
        intro x y hx hy
        exact congrArg Subtype.val ((hu ⟨x, C.mem_supp_of_adj_mem_supp i.property hx⟩ hx).trans
          (hu ⟨y, C.mem_supp_of_adj_mem_supp i.property hy⟩ hy).symm)
      by_cases hx' : x.val ∈ J.leaves
      · exact ⟨y, fun hy' => hxy (leaf_set_subsingleton hx' hy'), one_neighbor y hy⟩
      · exact ⟨x, hx', one_neighbor x hx⟩
  obtain ⟨i, hi, hleaf⟩ := exists_junction
  let w := i.val
  have hw := component_out i
  obtain ⟨e, he⟩ := J.star w hi
  let t (j : Fin 3) := if J.a (e j) = w then J.b (e j) else J.a (e j)
  have hejoin (j : Fin 3) : J.Joins (e j) w (t j) := by
    have hj : e j ∈ {k | J.a k = w ∨ J.b k = w} := he ▸ mem_range_self j
    by_cases ha : J.a (e j) = w
    · exact Or.inl ⟨ha, (ite_eq_left ha).symm⟩
    · exact Or.inr ⟨(ite_eq_right ha).symm, hj.resolve_left ha⟩
  obtain ⟨j, k, hjk, hj, hk⟩ := two_exits_of_at_most_one_blocked (blocked := blocked ∘ e) (by
    intro j k hj hk
    have ht := hleaf (t j) (t k) (adj (hejoin j) hj) (adj (hejoin k) hk)
    apply e.injective
    apply J.edgesInjective
    exact ((hejoin j).label J).trans (ht.symm ▸ ((hejoin k).label J).symm))
  obtain hwhole | ⟨x, A, hx, hAP, hA, hAi, hAt⟩ :=
    path_first_inner_or_le hcomp (path (hejoin j)) hw
  · exact (hj hwhole).elim
  obtain hwhole | ⟨y, B, hy, hBP, hB, hBi, hBt⟩ :=
    path_first_inner_or_le hcomp (path (hejoin k)) hw
  · exact (hk hwhole).elim
  have inter_arms : V(A) ∩ V(B) = {c w} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hA.left_mem, hB.left_mem⟩)
    rintro z ⟨hzA, hzB⟩
    have hcre := P.meet (e.injective.ne hjk) ⟨hAP.vertexSet_mono hzA, hBP.vertexSet_mono hzB⟩
    have at_end (u : Fin 3) (hz : z ∈ V(P.path (e u))) : z ∈ ({c w, c (t u)} : Set V) := by
      have h := (P.centres (e u)).subset ⟨hz, hcre⟩
      rcases hejoin u with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rwa [ha, hb] at h
      · rwa [ha, hb, pair_comm] at h
    rcases at_end j (hAP.vertexSet_mono hzA) with h | h
    · exact h
    rcases at_end k (hBP.vertexSet_mono hzB) with h' | h'
    · exact h'
    by_contra hn
    have live (u : Fin 3) (h : z = c (t u)) : c (J.a (e u)) ≠ c (J.b (e u)) := by
      rcases hejoin u with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, ← h]
        exact Ne.symm hn
      · rw [ha, hb, ← h]
        exact hn
    have heq := J.live_endpoints_distinct_indices hc (live j h) (live k h')
      ((hejoin j).incident_right J) ((hejoin k).incident_right J) (h.symm.trans h')
    exact e.injective.ne hjk (J.edgesInjective (((hejoin j).label J).trans
      (heq.symm ▸ ((hejoin k).label J).symm)))
  obtain ⟨hxy, hR, hwR, hRi⟩ := inner_return_of_two_arms hA hB inter_arms hw.2 hx hy hAi hBi
  obtain ⟨R, hRA, _, _⟩ := inner_return_of_return_path hclean hR hxy hx hy hRi
  have hRS := hR.le.trans hcomp.1.1.2.1
  refine ⟨R, w, hi, ?_, ?_⟩
  · rw [hRA]
    have hAS := hAP.trans (P.path_le_supportGraph _)
    have hBS := hBP.trans (P.path_le_supportGraph _)
    rw [(Compatible.of_le_le hRS P.supportGraph_le).le_iff, vertexSet_subgraphUnion,
      edgeSet_subgraphUnion hA.le hB.le]
    exact ⟨union_subset hAS.vertexSet_mono hBS.vertexSet_mono, union_subset hAS.edgeSet_mono hBS.edgeSet_mono⟩
  · rw [hRA]
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨⟨hwR.1, hw.2⟩, mem_range_self _⟩)
    rintro z ⟨⟨hz, hz₀⟩, hzc⟩
    have centre (u : Fin 3) : V(P.path (e u)) ∩ range c ⊆ {c w, c (t u)} := by
      rw [P.centres]
      rcases hejoin u with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
      · rw [ha, hb, pair_comm]
    rcases hz with hz | hz
    · rcases centre j ⟨hAP.vertexSet_mono hz, hzc⟩ with he | he
      · exact he
      · exact (hAt ⟨he ▸ hz, fun h => hz₀ ((he.trans h).symm ▸ hx)⟩).elim
    · rcases centre k ⟨hBP.vertexSet_mono hz, hzc⟩ with he | he
      · exact he
      · exact (hBt ⟨he ▸ hz, fun h => hz₀ ((he.trans h).symm ▸ hy)⟩).elim


/-- A vertex common to two pieces occurs at a common formal endpoint.
The leaf-incidence condition identifies the shared junction even when
a pendant piece is a singleton. -/
theorem TargetTemplate.common_endpoint_of_piece_contact {V E : Type} {G : Graph V E} {n r : ℕ}
    (J : TargetTemplate n r) {fixed c : Fin n → V} (hc : J.Placement fixed c)
    (P : SubdivisionPaths G c J.a J.b) {i j : Fin r} (hij : i ≠ j) {x : V}
    (hx : x ∈ V(P.path i) ∩ V(P.path j)) :
    ∃ v, (J.a i = v ∨ J.b i = v) ∧ (J.a j = v ∨ J.b j = v) ∧ c v = x := by
  have hr := P.meet hij hx
  have endpoint {k : Fin r} (hk : x ∈ V(P.path k)) :
      ∃ v, (J.a k = v ∨ J.b k = v) ∧ c v = x := by
    rcases (P.centres k).subset ⟨hk, hr⟩ with he | he
    · exact ⟨J.a k, Or.inl rfl, he.symm⟩
    · exact ⟨J.b k, Or.inr rfl, he.symm⟩
  obtain ⟨u, hu, hux⟩ := endpoint hx.1
  obtain ⟨v, hv, hvx⟩ := endpoint hx.2
  by_cases h : u = v
  · exact ⟨v, h ▸ hu, hv, hvx⟩
  obtain ⟨hsite, k, hk⟩ := hc.2 u v h (hux.trans hvx.symm)
  rcases hsite with ⟨hu', _⟩ | ⟨hv', _⟩
  · obtain ⟨_, _, he⟩ := J.leafEdge u hu'
    have heq := (he k (hk.incident_left J)).trans (he i hu).symm
    exact ⟨v, heq ▸ hk.incident_right J, hv, hvx⟩
  · obtain ⟨_, _, he⟩ := J.leafEdge v hv'
    have heq := (he k (hk.incident_right J)).trans (he j hv).symm
    exact ⟨u, hu, heq ▸ hk.incident_left J, hux⟩

/-- If two pieces share one formal endpoint, their intersection is
exactly its placed vertex. -/
theorem TargetTemplate.piece_contact_eq {V E : Type} {G : Graph V E} {n r : ℕ}
    (J : TargetTemplate n r) {fixed c : Fin n → V} (hc : J.Placement fixed c)
    (P : SubdivisionPaths G c J.a J.b) {i j : Fin r} (hij : i ≠ j) {v : Fin n}
    (hi : J.a i = v ∨ J.b i = v) (hj : J.a j = v ∨ J.b j = v)
    (hcommon : ∀ z, (J.a i = z ∨ J.b i = z) → (J.a j = z ∨ J.b j = z) → z = v) :
    V(P.path i) ∩ V(P.path j) = {c v} := by
  refine subset_antisymm ?_ (singleton_subset_iff.mpr ?_)
  · intro x hx
    obtain ⟨z, hzi, hzj, rfl⟩ := J.common_endpoint_of_piece_contact hc P hij hx
    exact mem_singleton_iff.mpr (congrArg c (hcommon z hzi hzj))
  · constructor
    · exact hi.elim (fun h => h ▸ (P.ends i).left_mem) (fun h => h ▸ (P.ends i).right_mem)
    · exact hj.elim (fun h => h ▸ (P.ends j).left_mem) (fun h => h ▸ (P.ends j).right_mem)


/-- The union of the pieces whose initial endpoint has the given tag. -/
def SubdivisionPaths.taggedPart {V E I : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b)
    (tag : Fin n → I) (i : I) : Graph V E :=
  subgraphUnionFamily G ⊥ fun e : {e : Fin r | tag (a e) = i} => P.path e.val

theorem SubdivisionPaths.taggedPart_le {V E I : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) (tag : Fin n → I) (i : I) :
    P.taggedPart tag i ≤ G :=
  subgraphUnionFamily_le bot_le (fun e => (P.ends e.val).le)

theorem SubdivisionPaths.path_le_taggedPart {V E I : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) (tag : Fin n → I)
    (e : Fin r) : P.path e ≤ P.taggedPart tag (tag (a e)) :=
  le_subgraphUnionFamily_right (C := fun k : {f : Fin r | tag (a f) = tag (a e)} => P.path k.val)
    bot_le (fun k => (P.ends k.val).le) ⟨e, rfl⟩

theorem SubdivisionPaths.vertexSet_taggedPart {V E I : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) (tag : Fin n → I) (i : I) :
    V(P.taggedPart tag i) = ⋃ e : {e : Fin r | tag (a e) = i}, V(P.path e.val) := by
  rw [taggedPart, vertexSet_subgraphUnionFamily]
  simp

theorem TargetTemplate.equal_centre_tag {V I : Type} {n r : ℕ} (J : TargetTemplate n r)
    {fixed c : Fin n → V} (hc : J.Placement fixed c)
    {tag : Fin n → I} (htag : ∀ e, tag (J.a e) = tag (J.b e))
    {u v : Fin n} (h : c u = c v) : tag u = tag v := by
  by_cases hs : u = v
  · exact congrArg tag hs
  obtain ⟨_, e, hJ⟩ := hc.2 u v hs h
  rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simpa only [ha, hb] using htag e
  · simpa only [ha, hb] using (htag e).symm

theorem TargetTemplate.tag_of_centre_in_part {V E I : Type} {G : Graph V E} {n r : ℕ}
    (J : TargetTemplate n r) {fixed c : Fin n → V} (hc : J.Placement fixed c)
    (P : SubdivisionPaths G c J.a J.b) {tag : Fin n → I} (htag : ∀ e, tag (J.a e) = tag (J.b e))
    {v : Fin n} {i : I} (h : c v ∈ V(P.taggedPart tag i)) : tag v = i := by
  rw [P.vertexSet_taggedPart] at h
  obtain ⟨e, he⟩ := mem_iUnion.mp h
  rcases (P.centres e.val).subset ⟨he, mem_range_self v⟩ with hx | hx
  · exact (J.equal_centre_tag hc htag hx).trans e.property
  · exact (J.equal_centre_tag hc htag hx).trans ((htag e.val).symm.trans e.property)

theorem TargetTemplate.taggedParts_disjoint {V E I : Type} {G : Graph V E} {n r : ℕ}
    (J : TargetTemplate n r) {fixed c : Fin n → V} (hc : J.Placement fixed c)
    (P : SubdivisionPaths G c J.a J.b) {tag : Fin n → I} (htag : ∀ e, tag (J.a e) = tag (J.b e)) :
    Pairwise fun i j => Disjoint V(P.taggedPart tag i) V(P.taggedPart tag j) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  obtain ⟨e, he⟩ := mem_iUnion.mp (P.vertexSet_taggedPart tag i ▸ hxi)
  obtain ⟨f, hf⟩ := mem_iUnion.mp (P.vertexSet_taggedPart tag j ▸ hxj)
  have hne : e.val ≠ f.val := fun h => hij (e.property.symm.trans (h ▸ f.property))
  obtain ⟨v, rfl⟩ := P.meet hne ⟨he, hf⟩
  exact hij ((J.tag_of_centre_in_part hc P htag hxi).symm.trans (J.tag_of_centre_in_part hc P htag hxj))

/-- A path with distinct ends in a template stays in one part whenever
the tags are constant on edges, even when pendant pieces collapse. -/
theorem TargetTemplate.path_le_one_taggedPart {V E I : Type} {G : Graph V E} {n r : ℕ}
    (J : TargetTemplate n r) {fixed c : Fin n → V} (hc : J.Placement fixed c)
    (P : SubdivisionPaths G c J.a J.b) {tag : Fin n → I} (htag : ∀ e, tag (J.a e) = tag (J.b e))
    {A : Graph V E} {x y : V} (hA : IsGraphPathWithEnds G A x y) (hxy : x ≠ y)
    (hAP : A ≤ P.supportGraph) : ∃ i, A ≤ P.taggedPart tag i := by
  apply path_le_member_of_edges_covered (X := ∅) (P.taggedPart_le tag) ?_ hA hxy ?_ (disjoint_empty _)
  · intro i j hij _ hz
    exact (Set.disjoint_left.mp (J.taggedParts_disjoint hc P htag hij) hz.1 hz.2).elim
  · intro e he
    have he' : e ∈ ⋃ k, E(P.path k) := P.edgeSet_supportGraph ▸ hAP.edgeSet_mono he
    obtain ⟨k, hk⟩ := mem_iUnion.mp he'
    exact mem_iUnion.mpr ⟨tag (J.a k), (P.path_le_taggedPart tag k).edgeSet_mono hk⟩

end Paper2.ExtLinkages
