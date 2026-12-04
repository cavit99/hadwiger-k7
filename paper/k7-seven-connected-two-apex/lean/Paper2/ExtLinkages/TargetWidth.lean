module

public import Paper2.ExtLinkages.NestRestriction
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section10c
import GraphMinor.GM09.Section11a
import GraphMinor.HP25.Gap43

/-! Retain an indexed subdivision and all the rings of a nest in a
bounded-treewidth subgraph. Pin the centres and keep the first and last
edge of each subdivided edge while rerouting its interior. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.Surface

/-- Edge paths of a subdivision whose centres and incidences are specified.
The indices include boundary vertices of degree two when these must be retained. -/
structure SubdivisionPaths {V E : Type} (G : Graph V E) {n r : ℕ}
    (c : Fin n → V) (a b : Fin r → Fin n) where
  path : Fin r → Graph V E
  ends : ∀ i, IsGraphPathWithEnds G (path i) (c (a i)) (c (b i))
  centres : ∀ i, V(path i) ∩ range c = {c (a i), c (b i)}
  meet : Pairwise (fun i j => V(path i) ∩ V(path j) ⊆ range c)

private theorem path_drop_first_with_link {V E : Type} {G P : Graph V E} {a b : V}
    (hP : IsGraphPathWithEnds G P a b) (hne : a ≠ b) :
    ∃ R ≤ P, ∃ u e, P.IsLink e a u ∧ IsGraphPathWithEnds P R u b ∧ V(R) = V(P) \ {a} := by
  obtain ⟨_, W, hW, hVP, _⟩ := hP
  cases W with
  | nil _ => exact (hne rfl).elim
  | @cons _ u _ e hlink rest =>
    have h : a ∉ rest.support ∧ rest.support.Nodup := List.nodup_cons.mp hW
    refine ⟨walkSubgraph rest, walkSubgraph_le rest, u, e, hlink,
      isGraphPathWithEnds_walkSubgraph h.2, ?_⟩
    rw [vertexSet_walkSubgraph, hVP]
    ext v
    simp only [mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons, mem_sdiff, mem_singleton_iff]
    exact ⟨fun hv => ⟨Or.inr hv, fun he => h.1 (he ▸ hv)⟩, fun hv => hv.1.resolve_left hv.2⟩

private theorem path_middle_or_link {V E : Type} {G P : Graph V E} {a b : V}
    (hP : IsGraphPathWithEnds G P a b) (hne : a ≠ b) :
    (∃ e, P.IsLink e a b) ∨
    ∃ (R : Graph V E) (x y : V) (e f : E),
      R ≤ P ∧ IsGraphPathWithEnds P R x y ∧ V(R) = V(P) \ {a, b} ∧
      P.IsLink e a x ∧ P.IsLink f y b := by
  obtain ⟨T, hTP, x, e, he, hT, hV⟩ := path_drop_first_with_link hP hne
  by_cases hx : x = b
  · exact Or.inl ⟨e, hx ▸ he⟩
  obtain ⟨R, hRT, y, f, hf, hR, hVr⟩ := path_drop_first_with_link hT.symm (fun h => hx h.symm)
  refine Or.inr ⟨R, x, y, e, f, hRT.trans hTP, hR.symm.mono hTP, ?_, he, (hf.mono hTP).symm⟩
  rw [hVr, hV, Set.sdiff_sdiff, singleton_union]

private theorem path_of_simple_walk {V : Type} {G : SimpleGraph V} {H : Graph V (Sym2 V)}
    {a b : V} (W : G.Walk a b) (hW : W.IsPath)
    (ha : a ∈ V(H)) (he : ∀ ⦃x y⦄, G.Adj x y → H.IsLink s(x, y) x y) :
    ∃ P : Graph V (Sym2 V), IsGraphPathWithEnds H P a b ∧ V(P) = {z | z ∈ W.support} := by
  obtain ⟨P, hP, hV⟩ := HP25.exists_graphPath W hW
  have hlink : ∀ ⦃e x y⦄, P.IsLink e x y → H.IsLink e x y := by
    intro e x y hl
    have h := hl.mono hP.le
    rw [Graph.ofSimpleGraph_isLink] at h
    obtain ⟨rfl, hxy⟩ := h
    exact he hxy
  have hsub : P ≤ H := by
    refine ⟨?_, hlink⟩
    intro x hx
    by_cases hab : a = b
    · subst b
      have h := hP.eq_of_same_ends.1
      exact (mem_singleton_iff.mp (h ▸ hx)).symm ▸ ha
    · obtain ⟨_, _, _, hl⟩ := hP.exists_inc_of_mem_of_ne hab hx
      exact (hlink hl).left_mem
  exact ⟨P, hP.of_le hsub, hV⟩

private theorem labelled_link_of_shadow {V : Type} {G : SimpleGraph V} {H : Graph V (Sym2 V)}
    (hH : H ≤ Graph.ofSimpleGraph G) {x y : V} (hxy : (fromEdgeSet E(H)).Adj x y) :
    H.IsLink s(x, y) x y := by
  obtain ⟨u, v, hl⟩ := H.exists_isLink_of_mem_edgeSet hxy.1
  have he := hl.mono hH
  rw [Graph.ofSimpleGraph_isLink] at he
  rcases Sym2.eq_iff.mp he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hl
  · exact hl.symm

private theorem attach_edges {V : Type} {H : Graph V (Sym2 V)} {R : Graph V (Sym2 V)}
    {a x y b : V} (hR : IsGraphPathWithEnds H R x y)
    (ha : a ∉ V(R)) (hb : b ∉ V(R)) (hab : a ≠ b)
    (hl : H.IsLink s(a, x) a x) (hr : H.IsLink s(y, b) y b) :
    ∃ Q, IsGraphPathWithEnds H Q a b ∧ V(Q) = V(R) ∪ {a, b} := by
  let A := singleEdgeSubgraph H s(a, x)
  let B := singleEdgeSubgraph H s(y, b)
  have hA : IsGraphPathWithEnds H A a x :=
    (isGraphPathWithEnds_singleEdgeSubgraph (fun h : a = x => ha (h.symm ▸ hR.left_mem)) hl).mono
      (singleEdgeSubgraph_le H _)
  have hB : IsGraphPathWithEnds H B y b :=
    (isGraphPathWithEnds_singleEdgeSubgraph (fun h : y = b => hb (h ▸ hR.right_mem)) hr).mono
      (singleEdgeSubgraph_le H _)
  have hAV : V(A) = {a, x} := vertexSet_singleEdgeSubgraph_eq_pair hl
  have hBV : V(B) = {y, b} := vertexSet_singleEdgeSubgraph_eq_pair hr
  have hAR : V(A) ∩ V(R) = {x} := by
    rw [hAV]
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inr rfl, hR.left_mem⟩)
    rintro z ⟨rfl | rfl, hz⟩
    · exact (ha hz).elim
    · rfl
  let T := subgraphUnion H A R
  have hT : IsGraphPathWithEnds H T a y := hA.subgraphUnion hR hAR
  have hTB : V(T) ∩ V(B) = {y} := by
    rw [show V(T) = V(A) ∪ V(R) from vertexSet_subgraphUnion _ _ _, hAV, hBV]
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inr hR.right_mem, Or.inl rfl⟩)
    rintro z ⟨hz, rfl | rfl⟩
    · rfl
    · rcases hz with (he | he) | he
      · exact (hab he.symm).elim
      · exact (hb (he.symm ▸ hR.left_mem)).elim
      · exact (hb he).elim
  refine ⟨subgraphUnion H T B, hT.subgraphUnion hB hTB, ?_⟩
  rw [vertexSet_subgraphUnion, show V(T) = V(A) ∪ V(R) from vertexSet_subgraphUnion _ _ _, hAV, hBV]
  ext z
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  have hx : z = x → z ∈ V(R) := fun h => h.symm ▸ hR.left_mem
  have hy : z = y → z ∈ V(R) := fun h => h.symm ▸ hR.right_mem
  tauto

/-- A bounded number of prescribed centres and subdivided edges can be
retained together with every ring of the given nest at bounded treewidth. -/
theorem bounded_width_nested_subdivision (K : ℕ) :
    ∃ w : ℕ, ∀ {V : Type} [Finite V] {n r : ℕ} {c : Fin n ↪ V} {a b : Fin r → Fin n}
      {G : SimpleGraph V} {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
      {D : Presentation N} {s : ℕ} {C : Fin s → Graph V (Sym2 V)},
      S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.IsNest D C → n + r ≤ K →
      (∀ i, a i ≠ b i) → SubdivisionPaths S.G c a b →
      ∃ (J : (⊤ : SimpleGraph V).Subgraph) (N' : Neighborhood V (Sym2 V)) (D' : Presentation N'),
        (restrictSocietyEdges S J.edgeSet).IsComposition
          (restrictSocietyEdges S₀ J.edgeSet) N' ∧ N'.IsNest D' C ∧
        (restrictSocietyEdges S J.edgeSet).G ≤ Graph.ofSimpleGraph J.spanningCoe ∧
        J.spanningCoe ≤ G ∧ N'.G ≤ N.G ∧ N'.Ω = N.Ω ∧ N'.Ω₀ = N.Ω₀ ∧
        GM10.treeWidthPlusOne (asHypergraph J.spanningCoe) ≤ w ∧
        Nonempty (SubdivisionPaths (restrictSocietyEdges S J.edgeSet).G c a b) := by
  classical
  obtain ⟨w, hw⟩ := bounded_width_nested_linkage_reduction K
  refine ⟨w + 2 * K + 1, ?_⟩
  intro V _ n r c a b G S S₀ N D s C hSG hcomp hC hK hne P
  let I := {i : Fin r // ¬ (fromEdgeSet E(S.G)).Adj (c (a i)) (c (b i))}
  let k := Fintype.card I
  let ι : Fin k ≃ I := (Fintype.equivFin I).symm
  have hk : k ≤ r := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (Subtype.val_injective : Function.Injective (Subtype.val : I → Fin r))
  let i (j : Fin k) : Fin r := (ι j).val
  have hii : Function.Injective i := Subtype.val_injective.comp ι.injective
  have middle (j : Fin k) :
      ∃ (R : Graph V (Sym2 V)) (x y : V),
        R ≤ P.path (i j) ∧ IsGraphPathWithEnds S.G R x y ∧
        V(R) = V(P.path (i j)) \ {c (a (i j)), c (b (i j))} ∧
        S.G.IsLink s(c (a (i j)), x) (c (a (i j))) x ∧
        S.G.IsLink s(y, c (b (i j))) y (c (b (i j))) := by
    rcases path_middle_or_link (P.ends (i j)) (c.injective.ne (hne _)) with ⟨e, he⟩ |
      ⟨R, x, y, e, f, hRP, hR, hV, he, hf⟩
    · have hl := he.mono (P.ends (i j)).le
      have H := hl.mono hSG
      rw [Graph.ofSimpleGraph_isLink] at H
      obtain ⟨rfl, h'⟩ := H
      exact ((ι j).property ⟨hl.edge_mem, h'.ne⟩).elim
    · have hl := he.mono (P.ends (i j)).le
      have hr := hf.mono (P.ends (i j)).le
      have hl' := hl.mono hSG
      have hr' := hr.mono hSG
      rw [Graph.ofSimpleGraph_isLink] at hl' hr'
      obtain ⟨rfl, _⟩ := hl'
      obtain ⟨rfl, _⟩ := hr'
      exact ⟨R, x, y, hRP, hR.mono (P.ends (i j)).le, hV, hl, hr⟩
  choose R p q hRP hR hRV hl hr using middle
  have havoid (j : Fin k) : Disjoint V(R j) (range c) := by
    refine Set.disjoint_left.mpr (fun z hz hc => ?_)
    rw [hRV j] at hz
    exact hz.2 ((P.centres _).subset ⟨hz.1, hc⟩)
  have hd : Pairwise fun j l => Disjoint V(R j) V(R l) := by
    intro j l h
    refine Set.disjoint_left.mpr (fun z hz hw' => ?_)
    exact Set.disjoint_left.mp (havoid j) hz
      (P.meet (hii.ne h) ⟨(hRP j).vertexSet_mono hz, (hRP l).vertexSet_mono hw'⟩)
  obtain ⟨M, hMR⟩ := paired_linkage_of_graph_paths_support hSG hR hd
  have hMm : Disjoint M.support (range c) := by
    exact Set.disjoint_left.mpr
      (fun z ⟨j, hz⟩ hc => Set.disjoint_left.mp (havoid j) (hMR j ▸ hz) hc)
  let B : Set V := range c ∪ (range p ∪ range q)
  let F := (SimpleGraph.toSubgraph (fromEdgeSet E(S.G)) (le_top : _ ≤ (⊤ : SimpleGraph V))).induce B
  have hF : F.spanningCoe ≤ fromEdgeSet E(S.G) := fun _ _ h => h.2.2
  have hFB : F.verts.ncard ≤ n + (2 * k) := by
    change B.ncard ≤ _
    exact (ncard_union_le _ _).trans (Nat.add_le_add (by
      rw [ncard_range_of_injective c.injective, Nat.card_fin]) (PairedLinkage.terminals_ncard_le p q))
  obtain ⟨J, N', D', hc, hn, hsub, hJS, hJG, hNN, hΩ, hΩ₀, hFJ, hw', M', hm'⟩ :=
    hw hSG hcomp hC F c hF hFB (by omega) ⟨M, hMm⟩
  let S' := restrictSocietyEdges S J.edgeSet
  have put {x y : V} (h : J.spanningCoe.Adj x y) : S'.G.IsLink s(x, y) x y :=
    ⟨J.mem_edgeSet.mpr h, labelled_link_of_shadow hSG (hJS h)⟩
  have keep {x y : V} (hx : x ∈ B) (hy : y ∈ B) (ha : (fromEdgeSet E(S.G)).Adj x y) :
      S'.G.IsLink s(x, y) x y := put (hFJ.2 ⟨hx, hy, ha⟩)
  have linkAdj {x y : V} (h : S.G.IsLink s(x, y) x y) : (fromEdgeSet E(S.G)).Adj x y := by
    have hh := h.mono hSG
    rw [Graph.ofSimpleGraph_isLink] at hh
    exact ⟨h.edge_mem, hh.2.ne⟩
  have newPath (t : Fin r) : ∃ Q, IsGraphPathWithEnds S'.G Q (c (a t)) (c (b t)) ∧
      ∃ X : Set V, V(Q) = X ∪ {c (a t), c (b t)} ∧ Disjoint X (range c) ∧
        ((fromEdgeSet E(S.G)).Adj (c (a t)) (c (b t)) → X = ∅) ∧
        ∀ j : Fin k, i j = t → X = {z | z ∈ (M'.walk j).support} := by
    by_cases ht : (fromEdgeSet E(S.G)).Adj (c (a t)) (c (b t))
    · let Q := singleEdgeSubgraph S'.G s(c (a t), c (b t))
      have he := keep (Or.inl (mem_range_self _)) (Or.inl (mem_range_self _)) ht
      refine ⟨Q, (isGraphPathWithEnds_singleEdgeSubgraph (c.injective.ne (hne _)) he).mono
        (singleEdgeSubgraph_le _ _), ∅, by rw [empty_union, vertexSet_singleEdgeSubgraph_eq_pair he],
        empty_disjoint _, fun _ => rfl, ?_⟩
      intro j h
      have hn := (ι j).property
      change ¬ (fromEdgeSet E(S.G)).Adj (c (a (i j))) (c (b (i j))) at hn
      exact (hn (by rwa [h])).elim
    · let j := ι.symm ⟨t, ht⟩
      have hj : i j = t := congrArg Subtype.val (ι.apply_symm_apply ⟨t, ht⟩)
      have ha := keep (Or.inl (mem_range_self (a (i j)))) (Or.inr (Or.inl (mem_range_self j))) (linkAdj (hl j))
      have hb := keep (Or.inr (Or.inr (mem_range_self j))) (Or.inl (mem_range_self (b (i j)))) (linkAdj (hr j))
      obtain ⟨R', hR', hVR'⟩ :=
        path_of_simple_walk (M'.walk j) (M'.isPath j) ha.right_mem (fun {_ _} h => put h)
      have hds : Disjoint V(R') (range c) := by
        rw [hVR']
        exact hm'.mono_left (fun z hz => show z ∈ M'.support from ⟨j, hz⟩)
      obtain ⟨Q, hQ, hVQ⟩ := attach_edges hR'
        (fun h => Set.disjoint_left.mp hds h (mem_range_self (a (i j))))
        (fun h => Set.disjoint_left.mp hds h (mem_range_self (b (i j))))
        (c.injective.ne (hne (i j))) ha hb
      refine ⟨Q, hj ▸ hQ, V(R'), hj ▸ hVQ, hds, fun h => (ht h).elim, ?_⟩
      intro l hl'
      have hl'' := hii (hj.trans hl'.symm)
      subst l
      exact hVR'
  choose Q hQ X hVX hdX hzero hmiddle using newPath
  refine ⟨J, N', D', hc, hn, hsub, hJG, hNN, hΩ, hΩ₀, ?_, ⟨⟨Q, hQ, ?_, ?_⟩⟩⟩
  · have hh : n + 2 * k ≤ 2 * K := by omega
    omega
  · intro t
    rw [hVX t, union_inter_distrib_right, (hdX t).inter_eq,
      inter_eq_left.mpr (by
        rintro _ (rfl | rfl)
        · exact mem_range_self (a t)
        · exact mem_range_self (b t)), empty_union]
  · intro t u htu z hz
    have htu' : Disjoint (X t) (X u) := by
      by_cases ht : (fromEdgeSet E(S.G)).Adj (c (a t)) (c (b t))
      · rw [hzero _ ht]
        exact empty_disjoint _
      by_cases hu : (fromEdgeSet E(S.G)).Adj (c (a u)) (c (b u))
      · rw [hzero _ hu]
        exact disjoint_empty _
      let j := ι.symm ⟨t, ht⟩
      let l := ι.symm ⟨u, hu⟩
      have hj : i j = t := congrArg Subtype.val (ι.apply_symm_apply ⟨t, ht⟩)
      have hl' : i l = u := congrArg Subtype.val (ι.apply_symm_apply ⟨u, hu⟩)
      rw [hmiddle _ _ hj, hmiddle _ _ hl']
      exact M'.disjoint (fun h => htu (hj.symm.trans ((congrArg i h).trans hl')))
    have hpair (v : Fin r) : ({c (a v), c (b v)} : Set V) ⊆ range c := by
      rintro _ (rfl | rfl)
      · exact mem_range_self (a v)
      · exact mem_range_self (b v)
    rw [hVX, hVX] at hz
    rcases hz with ⟨hx | hx, hy | hy⟩
    · exact (Set.disjoint_left.mp htu' hx hy).elim
    · exact hpair _ hy
    · exact hpair _ hx
    · exact hpair _ hx

/-- The width reduction also permits a singleton edge path, as occurs
when a marked toe is itself the junction to which it is attached. -/
theorem bounded_width_nested_subdivision_allowing_singletons (K : ℕ) :
    ∃ w : ℕ, ∀ {V : Type} [Finite V] {n r : ℕ} {c : Fin n → V} {a b : Fin r → Fin n}
      {G : SimpleGraph V} {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
      {D : Presentation N} {s : ℕ} {C : Fin s → Graph V (Sym2 V)},
      S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.IsNest D C → n + r ≤ K →
      SubdivisionPaths S.G c a b →
      ∃ (J : (⊤ : SimpleGraph V).Subgraph) (N' : Neighborhood V (Sym2 V)) (D' : Presentation N'),
        (restrictSocietyEdges S J.edgeSet).IsComposition
          (restrictSocietyEdges S₀ J.edgeSet) N' ∧ N'.IsNest D' C ∧
        (restrictSocietyEdges S J.edgeSet).G ≤ Graph.ofSimpleGraph J.spanningCoe ∧
        J.spanningCoe ≤ G ∧ N'.G ≤ N.G ∧ N'.Ω = N.Ω ∧ N'.Ω₀ = N.Ω₀ ∧
        GM10.treeWidthPlusOne (asHypergraph J.spanningCoe) ≤ w ∧
        Nonempty (SubdivisionPaths (restrictSocietyEdges S J.edgeSet).G c a b) := by
  classical
  obtain ⟨w, hw⟩ := bounded_width_nested_subdivision K
  refine ⟨w, ?_⟩
  intro V _ n r c a b G S S₀ N D s C hSG hcomp hC hK P
  let X := range c
  let k := Fintype.card X
  let f : Fin k ≃ X := (Fintype.equivFin X).symm
  let c' : Fin k ↪ V := f.toEmbedding.trans (Function.Embedding.subtype _)
  let index (i : Fin n) : Fin k := f.symm ⟨c i, mem_range_self i⟩
  have hindex (i : Fin n) : c' (index i) = c i := congrArg Subtype.val (f.apply_symm_apply _)
  have hc' : range c' = range c := by
    refine subset_antisymm (fun z ⟨j, hj⟩ => hj ▸ (f j).property) ?_
    rintro z ⟨i, rfl⟩
    exact ⟨index i, hindex i⟩
  let I := {i : Fin r // c (a i) ≠ c (b i)}
  let l := Fintype.card I
  let g : Fin l ≃ I := (Fintype.equivFin I).symm
  let ei (i : Fin l) : Fin r := (g i).val
  have hei : Function.Injective ei := Subtype.val_injective.comp g.injective
  let a' := index ∘ a ∘ ei
  let b' := index ∘ b ∘ ei
  have ha' (i : Fin l) : c' (a' i) = c (a (ei i)) := hindex _
  have hb' (i : Fin l) : c' (b' i) = c (b (ei i)) := hindex _
  have hne (i : Fin l) : a' i ≠ b' i := fun h => (g i).property (by rw [← ha', ← hb', h])
  have hk : k ≤ n := by
    simpa [k, X] using Fintype.card_le_of_surjective
      (fun i : Fin n => (⟨c i, mem_range_self i⟩ : X)) (by rintro ⟨z, i, rfl⟩; exact ⟨i, rfl⟩)
  have hl : l ≤ r := by
    simpa only [l, Fintype.card_fin] using Fintype.card_le_of_injective _ (Subtype.val_injective : Function.Injective (Subtype.val : I → Fin r))
  let P' : SubdivisionPaths S.G c' a' b' := ⟨P.path ∘ ei,
    fun i => by rw [ha', hb']; exact P.ends (ei i),
    fun i => by rw [hc', ha', hb']; exact P.centres (ei i),
    fun _ _ hij => hc'.symm ▸ P.meet (hei.ne hij)⟩
  obtain ⟨J, N', D', hcomp', hC', hSG', hJ, hN', hΩ, hΩ₀, hwidth, ⟨Q⟩⟩ :=
    hw hSG hcomp hC ((Nat.add_le_add hk hl).trans hK) hne P'
  let S' := restrictSocietyEdges S J.edgeSet
  let atIndex (i : Fin r) (hi : c (a i) ≠ c (b i)) : Fin l := g.symm ⟨i, hi⟩
  have hei' (i : Fin r) (hi : c (a i) ≠ c (b i)) : ei (atIndex i hi) = i :=
    congrArg Subtype.val (g.apply_symm_apply ⟨i, hi⟩)
  let R (i : Fin r) := if hi : c (a i) ≠ c (b i) then Q.path (atIndex i hi) else P.path i
  have same (i : Fin r) (h : c (a i) = c (b i)) : V(P.path i) = {c (a i)} ∧ E(P.path i) = ∅ :=
    (show IsGraphPathWithEnds S.G (P.path i) (c (a i)) (c (a i)) from h.symm ▸ P.ends i).eq_of_same_ends
  refine ⟨J, N', D', hcomp', hC', hSG', hJ, hN', hΩ, hΩ₀, hwidth, ⟨⟨R, ?_, ?_, ?_⟩⟩⟩
  · intro i
    by_cases h : c (a i) ≠ c (b i)
    · simpa only [R, dite_eq_left h, ha', hb', hei'] using Q.ends (atIndex i h)
    · rw [show R i = P.path i from dite_eq_right h]
      refine (P.ends i).of_le ?_
      refine ⟨(P.ends i).le.vertexSet_mono, fun e x y he => ?_⟩
      exact (notMem_empty _ ((same i (not_ne_iff.mp h)).2 ▸ he.edge_mem)).elim
  · intro i
    by_cases h : c (a i) ≠ c (b i)
    · simpa only [R, dite_eq_left h, ha', hb', hc', hei'] using Q.centres (atIndex i h)
    · rw [show R i = P.path i from dite_eq_right h]
      exact P.centres i
  · intro i j hij z hz
    by_cases hi : c (a i) ≠ c (b i)
    · by_cases hj : c (a j) ≠ c (b j)
      · rw [show R i = Q.path (atIndex i hi) from dite_eq_left hi,
            show R j = Q.path (atIndex j hj) from dite_eq_left hj] at hz
        exact hc' ▸ Q.meet (fun he => hij ((hei' i hi).symm.trans ((congrArg ei he).trans (hei' j hj)))) hz
      · have hz' : z ∈ ({c (a j)} : Set V) :=
          (same j (not_ne_iff.mp hj)).1 ▸ ((show R j = P.path j from dite_eq_right hj) ▸ hz.2)
        exact ⟨a j, (mem_singleton_iff.mp hz').symm⟩
    · have hz' : z ∈ ({c (a i)} : Set V) :=
        (same i (not_ne_iff.mp hi)).1 ▸ ((show R i = P.path i from dite_eq_right hi) ▸ hz.1)
      exact ⟨a i, (mem_singleton_iff.mp hz').symm⟩

end Paper2.ExtLinkages
