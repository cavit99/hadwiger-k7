module

public import Paper2.ExtLinkages.TargetReturns
import Paper2.ExtLinkages.NestCut
import Paper2.ExtLinkages.ExcursionReturns

/-! Minimal special returns and successive changes of the inner cuff. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.GM22 GraphMinor.Surface

/-- A finite forest with a vertex other than `w` has a vertex other
than `w` with at most one neighbour. -/
theorem leaf_away_from {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {w v : V} (hv : v ≠ w) : ∃ u, u ≠ w ∧ ∀ x y, G.Adj u x → G.Adj u y → x = y := by
  classical
  let C := G.connectedComponentMk v
  have hvC : v ∈ C := rfl
  rcases subsingleton_or_nontrivial C with hs | hn
  · refine ⟨v, hv, fun x y hx hy => ?_⟩
    exact congrArg Subtype.val (hs.elim (⟨x, C.mem_supp_of_adj_mem_supp hvC hx⟩ : C)
      (⟨y, C.mem_supp_of_adj_mem_supp hvC hy⟩ : C))
  · let _ : Nontrivial C := hn
    let _ := Fintype.ofFinite C
    obtain ⟨a, b, hab, ha, hb⟩ := (hG.isTree_connectedComponent C).exists_ne_and_degree_eq_one
    have degree_one (a : C) (ha : C.toSimpleGraph.degree a = 1) :
        ∀ x y, G.Adj a.val x → G.Adj a.val y → x = y := by
      obtain ⟨u, _, hu⟩ := (degree_eq_one_iff_existsUnique_adj).mp ha
      intro x y hx hy
      let x' : C := ⟨x, C.mem_supp_of_adj_mem_supp a.property hx⟩
      let y' : C := ⟨y, C.mem_supp_of_adj_mem_supp a.property hy⟩
      exact congrArg Subtype.val ((hu x' hx).trans (hu y' hy).symm)
    by_cases haw : a.val = w
    · exact ⟨b.val, fun h => hab (Subtype.ext (haw.trans h.symm)), degree_one b hb⟩
    · exact ⟨a.val, haw, degree_one a ha⟩

private theorem outer_vertex_not_in_pocket_interior {V E : Type} {N : Neighborhood V E}
    {D : Presentation N} (R : InnerReturn D) {x : V} (hx : x ∈ N.Ω.bar) :
    vertexPt D.Γ x ∉ interior R.pocket := by
  intro hi
  have hv := N.bar_subset hx
  have hb := (D.mem_bd_Δ_iff x hv).mpr hx ((mem_vertexSet_iff D.Γ hv).mpr rfl)
  have hi' := interior_mono R.pocket_inside hi
  rw [interior_eq_discInt_plane D.isClosedDisc_Δ] at hi'
  exact hi'.2 ((subBd_eq_discBd_plane D.isClosedDisc_Δ) ▸ hb)

/-- A special return with an inclusion-minimal pocket contains no
target centre in its open pocket. In the induced template on the
centres in the pocket and the return junction, a leaf away from the
junction would have two arms that exit and give a smaller special return. -/
theorem minimal_special_return_clean_inside {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition T N) {D : Presentation N} (hclean : IsCleanPresentation D)
    {n r : ℕ} {J : TargetTemplate n r} {fixed c : Fin n → V} {P : SubdivisionPaths S.G c J.a J.b}
    (hc : J.Placement fixed c) (hleaves : ∀ u ∈ J.leaves, fixed u ∈ N.Ω.bar)
    {R : InnerReturn D} (hR : ReturnOnTarget P R) {w : Fin n} (hw : w ∉ J.leaves)
    (hcentre : (V(R.graph) \ N.Ω₀.bar) ∩ range c = {c w})
    (hmin : ∀ (Q : InnerReturn D) (v : Fin n), v ∉ J.leaves → Q.graph ≤ P.supportGraph →
      (V(Q.graph) \ N.Ω₀.bar) ∩ range c = {c v} → ¬ Q.pocket ⊂ R.pocket) :
    ∀ z ∈ range c, z ∈ V(N.G) → vertexPt D.Γ z ∉ interior R.pocket := by
  classical
  rintro z ⟨v, rfl⟩ hzN hzI
  have hwV : c w ∈ V(R.graph) :=
    (show c w ∈ (V(R.graph) \ N.Ω₀.bar) ∩ range c from hcentre.symm ▸ mem_singleton _).1.1
  have hwt : vertexPt D.Γ (c w) ∉ interior R.pocket := by
    rw [interior_eq_discInt_plane R.ear.disc]
    exact fun h => h.2 (R.ear.bdL ▸ Or.inr (vertexPt_mem_subgraphU D.Γ hwV R.path.le))
  let X : Set (Fin n) := {u | c u ∈ V(N.G) ∧ vertexPt D.Γ (c u) ∈ interior R.pocket} ∪ {w}
  let w' : X := ⟨w, Or.inr rfl⟩
  let v' : X := ⟨v, Or.inl ⟨hzN, hzI⟩⟩
  obtain ⟨u, huw, hleaf⟩ := leaf_away_from (J.forest.induce X) (w := w') (v := v') (by
    intro h
    have he : v = w := congrArg (fun i : X => i.val) h
    exact hwt (he ▸ hzI))
  have hun : u.val ≠ w := fun h => huw (Subtype.ext h)
  have hu : c u.val ∈ V(N.G) ∧ vertexPt D.Γ (c u.val) ∈ interior R.pocket :=
    u.property.resolve_right hun
  have huJ : u.val ∉ J.leaves := fun h =>
    outer_vertex_not_in_pocket_interior R (hc.1 _ h ▸ hleaves _ h) hu.2
  let blocked (e : Fin r) : Prop := ∃ v ∈ X, J.Joins e u.val v
  have hone (e f : Fin r) (_ : J.a e = u.val ∨ J.b e = u.val)
      (_ : J.a f = u.val ∨ J.b f = u.val) (he : blocked e) (hf : blocked f) : e = f := by
    obtain ⟨v, hv, hev⟩ := he
    obtain ⟨t, ht, hft⟩ := hf
    have h := hleaf ⟨v, hv⟩ ⟨t, ht⟩ (J.adj_iff.mpr ⟨e, hev⟩) (J.adj_iff.mpr ⟨f, hft⟩)
    have hvt : v = t := congrArg Subtype.val h
    exact J.edgesInjective ((hev.label J).trans (hvt.symm ▸ (hft.label J).symm))
  obtain ⟨i, j, a, b, hij, hi, hj, hni, hnj⟩ := J.two_arms_unblocked huJ blocked hone
  have ha : a ∉ X := fun h => hni ⟨a, h, hi⟩
  have hb : b ∉ X := fun h => hnj ⟨b, h, hj⟩
  have outside {k : Fin n} (hk : k ∉ X) :
      c k ∈ V(N.G) → vertexPt D.Γ (c k) ∉ interior R.pocket :=
    fun h h' => hk (Or.inl ⟨h, h'⟩)
  have avoid_return {k : Fin n} {i : Fin r} (hk : k ∉ X) (hi : J.Joins i u.val k)
      (h : c k ∈ V(R.graph) ∩ range c) : c k ∈ N.Ω₀.bar := by
    by_contra hn
    have hkw := mem_singleton_iff.mp (hcentre ▸ ⟨⟨h.1, hn⟩, h.2⟩ : c k ∈ ({c w} : Set V))
    have hwV : c w ∈ V(P.path i) := hkw ▸ (hi.path J P).right_mem
    have hwi := (J.junction_mem_path_iff hc P hw i).mp hwV
    have hne : k ≠ w := fun he => hk (Or.inr he)
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at hwi
      exact hwi.elim hun hne
    · rw [ha, hb] at hwi
      exact hwi.elim hne hun
  have pA := hi.path J P
  have pB := hj.path J P
  have hAB : V(P.path i) ∩ V(P.path j) = {c u.val} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨pA.left_mem, pB.left_mem⟩)
    rintro z ⟨hi', hj'⟩
    have hcrit := P.meet hij ⟨hi', hj'⟩
    have hRa : z ∈ ({c u.val, c a} : Set V) := by
      have h := (P.centres i).subset ⟨hi', hcrit⟩
      rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rwa [ha, hb] at h
      · rwa [ha, hb, pair_comm] at h
    have hRb : z ∈ ({c u.val, c b} : Set V) := by
      have h := (P.centres j).subset ⟨hj', hcrit⟩
      rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rwa [ha, hb] at h
      · rwa [ha, hb, pair_comm] at h
    rcases hRa with h | h
    · exact h
    rcases hRb with h' | h'
    · exact h'
    by_contra hne
    have hl (k : Fin r) (x : Fin n) (h : J.Joins k u.val x) (hx : z = c x) :
        c (J.a k) ≠ c (J.b k) := by
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, ← hx]
        exact Ne.symm hne
      · rw [ha, hb, ← hx]
        exact hne
    have hab := J.live_endpoints_distinct_indices hc (hl i a hi h) (hl j b hj h')
      (hi.incident_right J) (hj.incident_right J) (h.symm.trans h')
    exact hij (J.edgesInjective ((hi.label J).trans (hab.symm ▸ (hj.label J).symm)))
  have hcrit {e : Fin r} {k : Fin n} (hk : J.Joins e u.val k) :
      V(P.path e) ∩ range c ⊆ {c u.val, c k} := by
    rw [P.centres]
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, pair_comm]
  have hsat {e : E} {v u : V} (he : P.supportGraph.IsLink e v u) (hv : v ∈ V(R.graph))
      (hv₀ : v ∉ N.Ω₀.bar) (hvc : v ∉ range c) : e ∈ E(R.graph) := by
    have hmem := P.edgeSet_supportGraph ▸ he.edge_mem
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact hR.incident_saturation hcomp i (((P.ends i).le.isLink_iff hi).mpr
      (he.mono P.supportGraph_le)) hv hv₀ hvc
  obtain ⟨Q, hQ, hq, hlt⟩ := smaller_special_return_of_two_exiting_pieces hcomp hclean R
    P.supportGraph_le (P.path_le_supportGraph i) (P.path_le_supportGraph j)
    (mem_range_self _) hu.1 hu.2 pA pB hAB (outside ha) (outside hb)
    (avoid_return ha hi) (avoid_return hb hj) (hcrit hi) (hcrit hj) hsat
  exact hmin Q u.val huJ hQ hq hlt

/-- On an edge-minimal target in a bounded-width host, a minimal special
return misses the rings whose index is at least twice the width bound. -/
theorem bounded_width_minimal_special_return {V : Type} [Finite V] {G : SimpleGraph V}
    {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {s w n r : ℕ} {C : Fin s → Graph V (Sym2 V)} (hC : N.IsNest D C)
    (K : Fin s → Set EuclideanPlane) (hK : ∀ j, IsClosedDisc (K j))
    (hbd : ∀ j, discBd (K j) = graphDrawingSubgraphU D.Γ (C j))
    (hinner : ∀ j, D.Δ₀ ⊆ interior (K j)) (hnest : ∀ j k : Fin s, j < k → K j ⊆ interior (K k))
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w)
    {J : TargetTemplate n r} {fixed c : Fin n → V} {F : SubdivisionPaths S.G c J.a J.b}
    (hc : J.Placement fixed c) (hleaves : ∀ i ∈ J.leaves, fixed i ∈ N.Ω.bar)
    (hminOrd : ∀ P' : SubdivisionPaths S.G c J.a J.b,
      (F.offRingEdges (⋃ j, E(C j))).ncard ≤ (P'.offRingEdges (⋃ j, E(C j))).ncard)
    (hminSpec : ∀ i ∉ J.leaves, c i ∈ V(N.G) \ N.Ω₀.bar → ∀ z ∉ range c,
      ∀ P' : SubdivisionPaths S.G (Function.update c i z) J.a J.b,
        (F.offRingEdges (⋃ j, E(C j))).ncard ≤ (P'.offRingEdges (⋃ j, E(C j))).ncard)
    {R : InnerReturn D} {k : Fin n} (hk : k ∉ J.leaves)
    (hR : R.graph ≤ F.supportGraph) (hcritR : (V(R.graph) \ N.Ω₀.bar) ∩ range c = {c k})
    (hmin : ∀ (Q : InnerReturn D) (i : Fin n), i ∉ J.leaves → Q.graph ≤ F.supportGraph →
      (V(Q.graph) \ N.Ω₀.bar) ∩ range c = {c i} → ¬ Q.pocket ⊂ R.pocket) :
    ∀ j : Fin s, 2 * w ≤ j.val → Disjoint V(R.graph) V(C j) := by
  have hRt := ReturnOnTarget.of_single_junction hcomp hc hR hk hcritR
  have hcleanR := minimal_special_return_clean_inside hcomp hclean hc hleaves hRt hk hcritR hmin
  let valid (Q : InnerReturn D) := Q = R ∨ (∃ i, Q.graph ≤ F.path i) ∧
    Q.pocket \ D.Δ₀ ⊆ interior R.pocket
  have follows (Q : InnerReturn D) (hQ : valid Q) : ReturnOnTarget F Q := by
    rcases hQ with rfl | ⟨⟨i, hi⟩, _⟩
    · exact hRt
    · exact .ordinary i hi
  have none_inside (Q : InnerReturn D) (hQ : valid Q) :
      ∀ z ∈ range c, z ∈ V(N.G) → vertexPt D.Γ z ∉ interior Q.pocket := by
    rcases hQ with rfl | ⟨_, hnest⟩
    · exact hcleanR
    · intro z hz hzN hzQ
      exact hcleanR z hz hzN (hnest ⟨interior_subset hzQ, disjoint_left.mp Q.ear.disjoint_interior hzQ⟩)
  have child_no_centre (Q : InnerReturn D) (hQ : Q.pocket \ D.Δ₀ ⊆ interior R.pocket) :
      IsEmpty ((V(Q.graph) \ N.Ω₀.bar) ∩ range c : Set V) := by
    refine ⟨fun ⟨z, ⟨hz, hz₀⟩, hzC⟩ => ?_⟩
    have hzN := Q.path.le.vertexSet_mono hz
    exact hcleanR z hzC hzN (hQ ⟨Q.ear.c_subset_L (vertexPt_mem_subgraphU D.Γ hz Q.path.le),
      hclean.vertexPt_not_mem hzN hz₀⟩)
  have hCi (j : Fin s) : Disjoint V(C j) N.Ω₀.bar := by
    refine disjoint_left.mpr fun z hz hz₀ => ?_
    have h := hinner j (discBd_subset _ (hclean.vertexPt_mem_discBd hz₀))
    rw [interior_eq_discInt_plane (hK j)] at h
    exact h.2 (hbd j ▸ vertexPt_mem_subgraphU D.Γ hz (hC.1 j).1)
  refine bounded_width_clean_target_returns hSG hcomp hclean hC K hK hbd hinner hnest hwidth
    F.supportGraph_le F.path_le_supportGraph F.ends (fun i => mem_range_self _) (fun i => mem_range_self _)
    (fun i => (F.centres i).subset) valid (fun Q hQ => (follows Q hQ).le_supportGraph hcomp)
    ?_ ?_ none_inside (fun Q hQ => (follows Q hQ).incident_saturation hcomp) ?_ ?_ R (Or.inl rfl)
  · intro Q hQ
    rcases hQ with rfl | ⟨_, hQ⟩
    · rw [hcritR]
      exact subsingleton_singleton
    · exact fun _ hx _ _ => ((child_no_centre Q hQ).false ⟨_, hx⟩).elim
  · intro Q hQ v hv U hU hvU hlt
    rcases hQ with rfl | ⟨_, hQ⟩
    · have he : v = c k := mem_singleton_iff.mp (hcritR ▸ hv)
      exact hmin U k hk hU (he ▸ hvU) hlt
    · exact (child_no_centre Q hQ).false ⟨_, hv⟩
  · intro Q hQ j A B x y _ hAC hBQ hA hB _ hin hE
    have hAc : V(A) ∩ range c ⊆ {x, y} := by
      rintro z ⟨hz, hzC⟩
      by_contra h
      exact none_inside Q hQ z hzC (hA.le.vertexSet_mono hz) (hin z ⟨hz, h⟩)
    have hA₀ := (hCi j).mono_left hAC.vertexSet_mono
    have hAE : E(A) ⊆ ⋃ j, E(C j) := fun _ h => mem_iUnion.mpr ⟨j, hAC.edgeSet_mono h⟩
    obtain ⟨e, he, heC⟩ := hE
    have hn : (E(B) \ ⋃ j, E(C j)).Nonempty := by
      exact ⟨e, he, fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact heC j hj⟩
    obtain ⟨z, hz, hzP⟩ := (follows Q hQ).ring_shortcut_blocked hcomp hc _ hminOrd
      (fun {i} hi hm {z} hz P' => hminSpec i hi ⟨Q.path.le.vertexSet_mono hm.1, hm.2⟩ z hz P')
      hA hB hBQ hAE hA₀ hAc hn
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzP
    exact ⟨i, z, hz, hi⟩
  · intro Q U hQ i hi _ hUNest
    refine Or.inr ⟨⟨i, hi⟩, ?_⟩
    rcases hQ with rfl | ⟨_, hQ⟩
    · exact hUNest
    · exact hUNest.trans fun z hz => hQ ⟨interior_subset hz,
        disjoint_left.mp Q.ear.disjoint_interior hz⟩

/-- Re-minimise the target after each change of cuff, pinning the
junctions already in the strict core. An exterior junction gives a
minimal special return, which is enclosed by the next cut ring. -/
theorem sweep_target_junctions_into_core {V : Type} [Finite V] {G : SimpleGraph V}
    {S T₀ : Society V (Sym2 V)} {N₀ : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hcomp : S.IsComposition T₀ N₀)
    {n r : ℕ} (J : TargetTemplate n r) (fixed : Fin n → V)
    (hleaves : ∀ i ∈ J.leaves, fixed i ∈ N₀.Ω.bar)
    {m s w : ℕ} (hdepth : n * (2 * w + 4) + s ≤ m)
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w) (hnest : N₀.HasBreadthGe m)
    (proper : (Fin n → V) → Prop)
    (hproper : ∀ {c}, proper c → ∀ i ∉ J.leaves, ∀ z ∉ range c, proper (Function.update c i z))
    {c : Fin n → V} (hc : J.Placement fixed c) (hpc : proper c) (P : SubdivisionPaths S.G c J.a J.b)
    (hSpecial : ∀ {T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)},
      S.IsComposition T N → N.G ≤ N₀.G → N.Ω = N₀.Ω →
      ∀ {D : Presentation N}, IsCleanPresentation D →
      ∀ {c : Fin n → V}, J.Placement fixed c → proper c → ∀ F : SubdivisionPaths S.G c J.a J.b,
      (∃ i ∉ J.leaves, c i ∈ V(N.G) \ N.Ω₀.bar) →
      ∃ (R : InnerReturn D) (i : Fin n), i ∉ J.leaves ∧ R.graph ≤ F.supportGraph ∧
        (V(R.graph) \ N.Ω₀.bar) ∩ range c = {c i}) :
    ∃ (T : Society V (Sym2 V)) (N : Neighborhood V (Sym2 V)) (c' : Fin n → V),
      S.IsComposition T N ∧ N.G ≤ N₀.G ∧ N.Ω = N₀.Ω ∧ N.HasBreadthGe s ∧
      J.Placement fixed c' ∧ proper c' ∧ Nonempty (SubdivisionPaths S.G c' J.a J.b) ∧
      ∀ i ∉ J.leaves, c' i ∈ V(T.G) \ N.Ω₀.bar := by
  classical
  have simple_of_le {H : Graph V (Sym2 V)} (hH : H ≤ Graph.ofSimpleGraph G) : IsSimpleGraph H := by
    constructor
    · intro e _ v h
      have h' := h.mono hH
      rw [Graph.ofSimpleGraph_isLink] at h'
      obtain ⟨rfl, hAdj⟩ := h'
      change G.Adj v v at hAdj
      exact hAdj.ne rfl
    · intro e _ f _ a b he hf
      have he' := he.mono hH
      have hf' := hf.mono hH
      rw [Graph.ofSimpleGraph_isLink] at he' hf'
      exact he'.1.trans hf'.1.symm
  have retain {T T' : Society V (Sym2 V)} {N N' : Neighborhood V (Sym2 V)}
      (h : S.IsComposition T N) (hT : T.G ≤ T'.G) (hN : N'.G ≤ N.G) {v : V}
      (hv : v ∈ V(T.G) \ N.Ω₀.bar) : v ∈ V(T'.G) \ N'.Ω₀.bar := by
    refine ⟨hT.vertexSet_mono hv.1, fun h' => hv.2 ?_⟩
    have hint : V(T.G) ∩ V(N.G) = N.Ω₀.bar := h.2.2.1 ▸ h.2.2.2.symm
    exact hint ▸ ⟨hv.1, hN.vertexSet_mono (N'.bar₀_subset h')⟩
  have shorten {N : Neighborhood V (Sym2 V)} {a b : ℕ} (hab : a ≤ b)
      (h : N.HasBreadthGe b) : N.HasBreadthGe a := by
    obtain ⟨D, C, hc, hd, K, hK, hKD, hm⟩ := h
    let f : Fin a ↪ Fin b := Fin.castLEEmb hab
    exact ⟨D, C ∘ f, fun i => hc (f i), fun i j h => hd (f.injective.ne h), K ∘ f,
      fun i => hK (f i), fun i => hKD (f i), fun i j h => hm _ _ h⟩
  have run (k : ℕ) : ∀ {T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {m : ℕ},
      S.IsComposition T N → N.G ≤ N₀.G → N.Ω = N₀.Ω → N.HasBreadthGe m →
      k * (2 * w + 4) + s ≤ m →
      ∀ (frozen : Set (Fin n)) {c : Fin n → V}, J.Placement fixed c → proper c →
      SubdivisionPaths S.G c J.a J.b →
      (∀ i ∈ frozen, c i ∈ V(T.G) \ N.Ω₀.bar) → (J.leavesᶜ \ frozen).ncard ≤ k →
      ∃ (T' : Society V (Sym2 V)) (N' : Neighborhood V (Sym2 V)) (c' : Fin n → V),
        S.IsComposition T' N' ∧ N'.G ≤ N₀.G ∧ N'.Ω = N₀.Ω ∧ N'.HasBreadthGe s ∧
        J.Placement fixed c' ∧ proper c' ∧ Nonempty (SubdivisionPaths S.G c' J.a J.b) ∧
        ∀ i ∉ J.leaves, c' i ∈ V(T'.G) \ N'.Ω₀.bar := by
    induction k with
    | zero =>
      intro T N m hTN hNN hΩ hn hm fr c hc hpc P hfr hcard
      refine ⟨T, N, c, hTN, hNN, hΩ, shorten (by simpa using hm) hn, hc, hpc, ⟨P⟩, fun i hi => ?_⟩
      by_cases h : i ∈ fr
      · exact hfr i h
      · have hpos := (ncard_pos (s := J.leavesᶜ \ fr)).mpr ⟨i, hi, h⟩
        omega
    | succ k ih =>
      intro T N m hTN hNN hΩ hn hm fr c hc hpc P hfr hcard
      by_cases hex : (J.leavesᶜ \ fr).Nonempty
      · let d := 2 * w + 1 + (k * (2 * w + 4) + s)
        have hd : d + 3 ≤ m := by
          dsimp [d]
          rw [Nat.succ_mul] at hm
          omega
        obtain ⟨D, C, hC⟩ := hn
        obtain ⟨U, O, D', C', K, hUO, hON, hΩO, hclean, hC', hK, hbd, hinner, _, hnest, hTU⟩ :=
          exists_clean_strict_exterior_with_core hTN (simple_of_le (hTN.1.1.2.1.trans hSG)) D hC hd
        have hO₀ := hON.trans hNN
        have hΩ₀ := hΩO.trans hΩ
        let allowed (v : Fin n → V) := J.Placement fixed v ∧ proper v ∧ ∀ i ∈ fr, v i = c i
        obtain ⟨v, F, ⟨hv, hpv, hvc⟩, hmin⟩ := exists_minimal_subdivision_paths (G := S.G)
          (a := J.a) (b := J.b) (⋃ j, E(C' j)) allowed ⟨c, ⟨hc, hpc, fun _ _ => rfl⟩, ⟨P⟩⟩
        have hfixed (i : Fin n) (hi : i ∈ fr) : v i ∈ V(U.G) \ O.Ω₀.bar :=
          (hvc i hi).symm ▸ retain hTN hTU hON (hfr i hi)
        have hfrO (i : Fin n) (hi : i ∈ fr) : v i ∉ V(O.G) := fun hz =>
          (hfixed i hi).2 ((hUO.2.2.1 ▸ hUO.2.2.2) ▸ ⟨(hfixed i hi).1, hz⟩)
        let j : Fin d := ⟨2 * w, by dsimp [d]; omega⟩
        obtain ⟨cut⟩ := exists_cut_at_ring D' hC' j
        obtain ⟨U', hU'O', hU'U, _, _⟩ := cut.compose hUO
        have hdisc : cut.outerPresentation.Δ₀ = K j :=
          eq_of_discBd_eq cut.cut_disc.1 (hK j) (cut.cut_disc.2.trans (hbd j).symm)
        have absorb {z : V} (hzS : z ∈ V(S.G)) (ho : z ∈ V(O.G) →
            vertexPt D'.Γ z ∈ interior (K j)) : z ∈ V(U'.G) \ cut.outer.Ω₀.bar := by
          have hno : z ∉ V(cut.outer.G) := by
            intro hz
            have hzO := cut.separation.2.1.vertexSet_mono hz
            exact (cut.outer_vertex z hzO).mp hz (hdisc.symm ▸ ho hzO)
          have hz' : z ∈ V(U'.G) ∪ V(cut.outer.G) := hU'O'.1.1.2.2.1.symm ▸ hzS
          exact ⟨hz'.resolve_right hno, fun h => hno (cut.outer.bar₀_subset h)⟩
        have hgain : ∃ u ∈ J.leavesᶜ \ fr, v u ∈ V(U'.G) \ cut.outer.Ω₀.bar := by
          by_cases hout : ∃ u ∉ J.leaves, v u ∈ V(O.G) \ O.Ω₀.bar
          · let special (R : InnerReturn D') := R.graph ≤ F.supportGraph ∧ ∃ i ∉ J.leaves,
                (V(R.graph) \ O.Ω₀.bar) ∩ range v = {v i}
            have hexR : ∃ R, special R := by
              obtain ⟨R, i, hi, hR, hcrit⟩ := hSpecial hUO hO₀ hΩ₀ hclean hv hpv F hout
              exact ⟨R, hR, i, hi, hcrit⟩
            obtain ⟨R, ⟨hR, u, hu, hcrit⟩, hminR⟩ := exists_minimal_inner_return hclean special hexR
            have hsmall (Q : InnerReturn D') (i : Fin n) (hi : i ∉ J.leaves) (hQ : Q.graph ≤ F.supportGraph)
                (hcritQ : (V(Q.graph) \ O.Ω₀.bar) ∩ range v = {v i}) : ¬ Q.pocket ⊂ R.pocket :=
              fun h => (ssubset_iff_subset_ne.mp h).2 (subset_antisymm h.subset
                (hminR Q ⟨hQ, i, hi, hcritQ⟩ h.subset))
            have hmove (i : Fin n) (hi : i ∉ J.leaves) (hiO : v i ∈ V(O.G) \ O.Ω₀.bar)
                (z : V) (hz : z ∉ range v) : allowed (Function.update v i z) := by
              refine ⟨hv.update_at_junction J hi hz, hproper hpv i hi z hz, fun t ht => ?_⟩
              have hne : t ≠ i := fun h => hfrO t ht (h.symm ▸ hiO.1)
              rw [Function.update_of_ne hne]
              exact hvc t ht
            have hmiss := bounded_width_minimal_special_return hSG hUO hclean hC' K hK hbd hinner hnest
              hwidth hv (fun i hi => hΩ₀.symm ▸ hleaves i hi) (hmin v ⟨hv, hpv, hvc⟩)
              (fun i hi hO z hz => hmin _ (hmove i hi hO z hz)) hu hR hcrit hsmall j (by rfl)
            have hRu : v u ∈ V(R.graph) \ O.Ω₀.bar :=
              (show v u ∈ (V(R.graph) \ O.Ω₀.bar) ∩ range v from hcrit.symm ▸ mem_singleton _).1
            have huO := R.path.le.vertexSet_mono hRu.1
            refine ⟨u, ⟨hu, fun h => hfrO u h huO⟩,
              absorb ((hR.trans F.supportGraph_le).vertexSet_mono hRu.1) fun _ => ?_⟩
            rw [interior_eq_discInt_plane (hK j)]
            refine ⟨?_, fun h => disjoint_left.mp hmiss hRu.1 ?_⟩
            · by_contra hout
              obtain ⟨L, hLR, _, hL⟩ := R.path.exists_subpath R.path.left_mem hRu.1
              have hLinside : graphDrawingVertexSet D'.Γ R.a ⊆ K j := by
                rw [vertexSet_eq_vertexPt D'.Γ (O.bar₀_subset R.a_mem), singleton_subset_iff]
                exact interior_subset (hinner j (discBd_subset _ (hclean.vertexPt_mem_discBd R.a_mem)))
              have hLout : ¬ graphDrawingVertexSet D'.Γ (v u) ⊆ K j :=
                fun h => hout (h ((mem_vertexSet_iff D'.Γ huO).mpr rfl))
              obtain ⟨z, hzL, hzC⟩ := contact_between_inside_and_outside D'.Γ (hK j) (hC'.1 j).1
                (hbd j) hL hLinside hLout
              exact disjoint_left.mp hmiss (hLR.vertexSet_mono hzL) hzC
            · exact mem_vertexSet_of_vertexPt_mem D'.Γ (hC'.1 j).1 huO (hbd j ▸ h)
          · obtain ⟨u, hu, huf⟩ := hex
            obtain ⟨e, he⟩ := J.star u hu
            have hinc : e 0 ∈ {i | J.a i = u ∨ J.b i = u} := he ▸ mem_range_self 0
            have huS : v u ∈ V(S.G) := hinc.elim
              (fun h => h ▸ (F.ends (e 0)).le.vertexSet_mono (F.ends (e 0)).left_mem)
              (fun h => h ▸ (F.ends (e 0)).le.vertexSet_mono (F.ends (e 0)).right_mem)
            exact ⟨u, ⟨hu, huf⟩, absorb huS (fun h => hinner j (discBd_subset _
              (hclean.vertexPt_mem_discBd (by_contra fun h' => hout ⟨u, hu, h, h'⟩))))⟩
        obtain ⟨u, hu, hu'⟩ := hgain
        have hUf (i : Fin n) (hi : i ∈ insert u fr) : v i ∈ V(U'.G) \ cut.outer.Ω₀.bar := by
          rcases hi with rfl | hi
          · exact hu'
          · exact retain hUO hU'U.1.1.1 cut.separation.2.1 (hfixed i hi)
        have hss : J.leavesᶜ \ insert u fr ⊂ J.leavesᶜ \ fr := by
          refine ssubset_iff_subset_ne.mpr ⟨sdiff_subset_sdiff_right (subset_insert _ _), fun he => ?_⟩
          have hh := he.symm ▸ hu
          exact hh.2 (mem_insert _ _)
        have hcard' := ncard_lt_ncard hss
        apply ih hU'O' (cut.separation.2.1.trans hO₀) (cut.outer_order.trans hΩ₀)
          ⟨cut.outerPresentation, _, cut.outer_nest⟩ ?_ (insert u fr) hv hpv F hUf (by omega)
        dsimp [j, d]
        omega
      · refine ⟨T, N, c, hTN, hNN, hΩ, shorten (by omega) hn, hc, hpc, ⟨P⟩, fun i hi => ?_⟩
        exact hfr i (by_contra fun h => hex ⟨i, hi, h⟩)
  exact run n hcomp le_rfl rfl hnest hdepth ∅ hc hpc P (fun _ hi => (notMem_empty _ hi).elim)
    (by simpa using ncard_le_card (J.leavesᶜ \ (∅ : Set (Fin n))))

end Paper2.ExtLinkages
