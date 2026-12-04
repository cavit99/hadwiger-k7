module

public import Paper2.ExtLinkages.CapGluing
public import Paper2.ExtLinkages.MatchingPerpendicular
public import GraphMinor.GM03.Section4d
public import GraphMinor.GM09.Defs
import Paper2.ExtLinkages.SubdivisionMinor
import Paper2.ExtLinkages.ExcursionReturns
import GraphMinor.GM01.SubdivisionConnected
import GraphMinor.GM03.Section4b
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.RuralAdd
import GraphMinor.GM09.Section9
import GraphMinor.GM14.RigidMap
import GraphMinor.Surface.EdgeLens

/-! A rooted ring-grid model from ordered ring pieces and the intervening
radial walks. The construction retains the inner ends and records the
support needed to check disjointness from a cap. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM03 GraphMinor.GM09 GraphMinor.GM11
open GraphMinor.GM14.Whitney GraphMinor.Surface Topology

private theorem presented_nest_on_sphere {V E : Type} {N : Neighborhood V E}
    (D : Presentation N) {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest D C) :
    ∃ M : PlanarDrawing N.G, IsNestedCircuitSeq M s (fun j => C j.rev) := by
  classical
  let f : EuclideanPlane → OnePoint EuclideanPlane := OnePoint.some
  let g := Function.invFun f
  have hf : IsOpenEmbedding f := OnePoint.isOpenEmbedding_coe
  have hg : Function.LeftInverse g f := Function.leftInverse_invFun hf.injective
  have hPH : PH D.Δ (f '' D.Δ) f g := by
    refine ⟨fun _ hx => mem_image_of_mem f hx, ?_, fun x _ => hg x, ?_, hf.continuous.continuousOn, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [show g (f x) = x from hg x]
      exact hx
    · rintro _ ⟨x, _, rfl⟩
      exact congrArg f (hg x)
    · rw [hf.isEmbedding.isInducing.continuousOn_iff]
      refine continuousOn_id.congr ?_
      rintro _ ⟨x, _, rfl⟩
      exact congrArg f (hg x)
  let Γ := D.Γ.drawing
  have hU : Γ.U ⊆ D.Δ := D.U_subset.trans sdiff_subset
  let Γ' := mapD hPH D.isClosedDisc_Δ.isCompact Γ hU
  let φ := mapIso hPH D.isClosedDisc_Δ.isCompact Γ hU
  let Δ' : GraphDrawing N.G (OnePoint EuclideanPlane) := ⟨Γ', {
    vertexEquiv := D.Γ.iso.vertexEquiv.trans φ.vertexEquiv
    edgeEquiv := D.Γ.iso.edgeEquiv.trans φ.edgeEquiv
    isLink_iff := fun e u v => (D.Γ.iso.isLink_iff e u v).trans (φ.isLink_iff _ _ _) }⟩
  have hInf : OnePoint.infty ∉ Γ'.U := by
    rintro ⟨x, _, he⟩
    exact OnePoint.coe_ne_infty x he
  obtain ⟨R, hR, hInfR⟩ := exists_region_of_notMem hInf
  let M : PlanarDrawing N.G :=
    ⟨OnePoint EuclideanPlane, isClosedSurface_sphere, ⟨Homeomorph.refl _⟩, Δ', R, hR⟩
  have hdraw {X : Graph V E} (hX : X ≤ N.G) :
      graphDrawingSubgraphU Δ' X = f '' graphDrawingSubgraphU D.Γ X := by
    have hv (x : V) (hx : x ∈ V(N.G)) :
        graphDrawingVertexSet Δ' x = f '' graphDrawingVertexSet D.Γ x := by
      rw [graphDrawingVertexSet_eq_singleton Δ' hx, graphDrawingVertexSet_eq_singleton D.Γ hx,
        image_singleton]
      exact congrArg singleton (mapIso_vertex hPH D.isClosedDisc_Δ.isCompact Γ hU _)
    have he (e : E) (he : e ∈ E(N.G)) :
        graphDrawingEdgeSet Δ' e = f '' graphDrawingEdgeSet D.Γ e := by
      rw [graphDrawingEdgeSet_eq Δ' he, graphDrawingEdgeSet_eq D.Γ he]
      exact mapIso_edge hPH D.isClosedDisc_Δ.isCompact Γ hU _
    have hcl (e : E) (he' : e ∈ E(N.G)) :
        closure (graphDrawingEdgeSet Δ' e) = f '' closure (graphDrawingEdgeSet D.Γ e) := by
      rw [he e he']
      apply (hPH.image_closure D.isClosedDisc_Δ.isCompact ?_).symm
      rw [graphDrawingEdgeSet_eq D.Γ he']
      exact cap_image hPH Γ hU (D.Γ.iso.edgeEquiv ⟨e, he'⟩).property
    simp only [graphDrawingSubgraphU, image_union, image_iUnion]
    exact congrArg₂ (· ∪ ·)
      (iUnion_congr fun x => iUnion_congr fun hx => hv x (hX.vertexSet_mono hx))
      (iUnion_congr fun e => iUnion_congr fun he => hcl e (hX.edgeSet_mono he))
  obtain ⟨hc, hd, K, hK, _, hn⟩ := hC
  have hdisc (j) : IsInsideDisc M (C j) (f '' K j) := by
    obtain ⟨hKdisc, hbd⟩ := hK j
    obtain ⟨hD', hB'⟩ := hKdisc.image_injOn hf.continuous.continuousOn hf.injective.injOn
    have hboundary : discBd (f '' K j) = graphDrawingSubgraphU Δ' (C j) := by
      rw [hB', hdraw (hc j).1, ← hbd, subBd_eq_discBd_plane hKdisc]
    have hfr : frontier (f '' K j) = graphDrawingSubgraphU Δ' (C j) :=
      (GraphMinor.GM14.IsClosedDisc.frontier_eq_discBd isClosedSurface_sphere hD').trans hboundary
    have hsub : R ⊆ (f '' K j)ᶜ := by
      have hclosed := hD'.isCompact.isClosed
      have hcov : R ⊆ interior (f '' K j) ∪ (f '' K j)ᶜ := by
        intro x hx
        by_cases hxK : x ∈ f '' K j
        · refine Or.inl ?_
          by_contra hi
          have hxSub : x ∈ graphDrawingSubgraphU Δ' (C j) := by
            rw [← hfr]
            exact ⟨subset_closure hxK, hi⟩
          have hxU : x ∈ Δ'.drawing.U := graphDrawingSubgraphU_subset_U' Δ' (C j) hxSub
          exact region_subset hR hx hxU
        · exact Or.inr hxK
      rcases (region_isPreconnected hR).subset_or_subset isOpen_interior hclosed.isOpen_compl
        (Set.disjoint_left.mpr fun x hx h => h (interior_subset hx)) hcov with hin | hout
      · obtain ⟨x, _, he⟩ := interior_subset (hin hInfR)
        exact (OnePoint.coe_ne_infty x he).elim
      · exact hout
    exact ⟨hD', hboundary, Set.disjoint_left.mpr fun _ hx hr => hsub hr hx⟩
  refine ⟨M, fun j => hc j.rev, ?_⟩
  intro i j hij
  exact ⟨hd (Fin.rev_injective.ne hij.ne),
    f '' K j.rev, f '' K i.rev, hdisc j.rev, hdisc i.rev,
    image_mono (hn _ _ (Fin.rev_le_rev.mpr hij.le))⟩

private theorem adj_of_labelled_link {V : Type} {G : SimpleGraph V}
    {H : Graph V (Sym2 V)} (hH : H ≤ Graph.ofSimpleGraph G)
    {e : Sym2 V} {x y : V} (he : H.IsLink e x y) : G.Adj x y := by
  have hh := he.mono hH
  rw [Graph.ofSimpleGraph_isLink] at hh
  obtain ⟨rfl, h⟩ := hh
  exact h

/-- A combed nest with ordered ring pieces carries a ring-grid model whose
inner bags contain the corresponding rail ends. Every bag lies in the
original union of the rings and rails. -/
theorem rooted_ring_grid_of_ordered_nest
    {V : Type} {G : SimpleGraph V} {H : Graph V (Sym2 V)} (hH : H ≤ Graph.ofSimpleGraph G)
    {D : PlanarDrawing H} {r s : ℕ} {hs : 0 < s}
    {C : Fin s → Graph V (Sym2 V)} {P : Fin r → Graph V (Sym2 V)}
    (hC : IsNestedCircuitSeq D s C)
    (hP : Pairwise fun i j => Disjoint V(P i) V(P j))
    (A : OrderedNestedCylinderData D r s hs C P) :
    ∃ R : MinorModel (ringGrid s r) G,
      (∀ i : Fin r, A.b (A.σ i) ∈ R.bag (toLex (⟨0, hs⟩, i))) ∧
      ∀ k, R.bag k ⊆ (⋃ j, V(C j)) ∪ (⋃ i, V(P i)) := by
  classical
  obtain ⟨hK, hKconn, hKd, _, _, hCe⟩ :=
    A.circlePieces_of_emb hC id Function.injective_id (fun j => (hC.1 j).1)
  let C₀ := A.K_circ
  let left (m : Fin (s - 1)) : Fin s := ⟨m, by omega⟩
  let right (m : Fin (s - 1)) : Fin s := ⟨m.val + 1, by omega⟩
  let u (i : Fin r) (m : Fin (s - 1)) := A.y (A.σ i) (left m)
  let v (i : Fin r) (m : Fin (s - 1)) := A.x (A.σ i) (right m)
  let W (i : Fin r) (m : Fin (s - 1)) := A.R_adj (A.σ i) m
  have hu (i) (m) : u i m ∈ V(C₀ i (left m)) :=
    A.inter_sub_K_circ i (left m) (A.mem_mid_V_ends (A.σ i) (left m)).2
  have hv (i) (m) : v i m ∈ V(C₀ i (right m)) :=
    A.inter_sub_K_circ i (right m) (A.mem_mid_V_ends (A.σ i) (right m)).1
  have hx (i) (m) : u i m ≠ v i m := fun e =>
    Set.disjoint_left.mp (hKd (fun e' => by
      have h := congrArg (fun p => p.2.val) e'
      change m.val = m.val + 1 at h
      omega))
      (hu i m) (e ▸ hv i m)
  have hsplit (i : Fin r) (m : Fin (s - 1)) :
      ∃ (z : V) (e : Sym2 V) (h : H.IsLink e (u i m) z) (T : GraphWalk H z (v i m)),
      W i m = .cons h T := walk_cons_of_ne (W i m) (hx i m)
  choose z e he T hT using hsplit
  have hTW (i) (m) : (T i m).support ⊆ (W i m).support := by
    rw [hT i m]
    exact fun _ h => List.mem_cons_of_mem _ h
  have hnot (i) (m) : u i m ∉ (T i m).support := by
    have h := A.R_adj_simple (A.σ i) m
    change (W i m).support.Nodup at h
    rw [hT i m] at h
    exact (List.nodup_cons.mp h).1
  have hWP {i m q} (h : q ∈ (W i m).support) : q ∈ V(P (A.σ i)) := by
    rw [A.P_V, mem_ofPred_eq, A.W_split _ (left m), A.R_adj_spec _ m,
      GraphWalk.mem_support_append, GraphWalk.mem_support_append, GraphWalk.mem_support_append]
    exact Or.inr (Or.inr (Or.inl h))
  have hCK (i j) : V(C₀ i j) ⊆ V(C j) :=
    ((A.K_circ_le i j).trans deleteEdges_le).vertexSet_mono
  let B (i : Fin r) (j : Fin s) : Set V :=
    V(C₀ i j) ∪ {q | ∃ m, right m = j ∧ q ∈ (T i m).support}
  have hTbag (i m) : {q | q ∈ (T i m).support} ⊆ B i (right m) := fun _ h =>
    Or.inr ⟨m, rfl, h⟩
  have hRight : Function.Injective right := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change i.val + 1 = j.val + 1 at he
    omega
  have conn (i j) : (G.induce (B i j)).Connected := by
    have hk := connected_induced_of_graphConnected ((hK i j).trans hH) (hKconn i j)
    by_cases hj : j ∈ range right
    · obtain ⟨m, rfl⟩ := hj
      have hB : B i (right m) = V(C₀ i (right m)) ∪ V(walkSubgraph (T i m)) := by
        rw [vertexSet_walkSubgraph]
        apply congrArg (fun X : Set V => V(C₀ i (right m)) ∪ X)
        ext x
        exact ⟨fun ⟨n, hn, hx⟩ => hRight hn ▸ hx, fun hx => ⟨m, rfl, hx⟩⟩
      rw [hB]
      have ht := connected_induced_of_graphConnected ((walkSubgraph_le (T i m)).trans hH)
        (graphConnected_walkSubgraph (T i m))
      exact G.induce_union_connected hk.preconnected ht.preconnected
        ⟨v i m, hv i m, (vertexSet_walkSubgraph (T i m)).symm ▸ (T i m).end_mem_support⟩
    · have hB : B i j = V(C₀ i j) :=
        union_eq_left.mpr (fun _ ⟨m, hm, _⟩ => (hj ⟨m, hm⟩).elim)
      exact hB.symm ▸ hk
  have hmix {i k : Fin r} {m : Fin (s - 1)} {j : Fin s} {q : V}
      (hTq : q ∈ (T i m).support) (hKq : q ∈ V(C₀ k j)) : (i, right m) = (k, j) := by
    rcases A.R_adj_inter_C hC (A.σ i) m j (hTW i m hTq) (hCK k j hKq) with ⟨_, hqu⟩ | ⟨hj, hqv⟩
    · change q = u i m at hqu
      subst q
      exact (hnot i m hTq).elim
    · change j = right m at hj
      change q = v i m at hqv
      subst j
      subst q
      by_contra hn
      exact Set.disjoint_left.mp (hKd hn) (hv i m) hKq
  have dis {i k : Fin r} {j l : Fin s} (hne : (i, j) ≠ (k, l)) :
      Disjoint (B i j) (B k l) := by
    refine Set.disjoint_left.mpr ?_
    rintro q (hq | ⟨m, rfl, hq⟩) (hq' | ⟨n, rfl, hq'⟩)
    · exact Set.disjoint_left.mp (hKd hne) hq hq'
    · exact hne (hmix hq' hq).symm
    · exact hne (hmix hq hq')
    · by_cases hik : i = k
      · subst k
        have hmn : m ≠ n := fun e => hne (by subst n; rfl)
        rcases lt_or_gt_of_ne hmn with hlt | hlt
        · have hx := (A.R_adj_inter hC (A.σ i) hlt (hTW i m hq) (hTW i n hq')).2.2
          change q = u i n at hx
          exact hnot i n (hx ▸ hq')
        · have hx := (A.R_adj_inter hC (A.σ i) hlt (hTW i n hq') (hTW i m hq)).2.2
          change q = u i m at hx
          exact hnot i m (hx ▸ hq)
      · exact Set.disjoint_left.mp (hP (A.σ.injective.ne hik)) (hWP (hTW i m hq)) (hWP (hTW k n hq'))
  let R : MinorModel (ringGrid s r) G := {
    bag := fun k => B (ofLex k).2 (ofLex k).1.rev
    connected := fun k => conn (ofLex k).2 (ofLex k).1.rev
    disjoint := fun a b hab => dis (fun h => hab (ofLex.injective
      (Prod.ext (Fin.rev_injective (congrArg Prod.snd h)) (congrArg Prod.fst h))))
    contact := by
      intro a b h
      let meets (a b : CylinderCoordinate s r) :=
        ∃ x ∈ B (ofLex a).2 (ofLex a).1.rev, ∃ y ∈ B (ofLex b).2 (ofLex b).1.rev, G.Adj x y
      change meets a b
      have hsym {a b} : meets a b → meets b a := fun ⟨x, hx, y, hy, hxy⟩ =>
        ⟨y, hy, x, hx, hxy.symm⟩
      have hcirc {a b : CylinderCoordinate s r} (hring : (ofLex a).1 = (ofLex b).1)
          (hrail : SectionRailBoundary.railCyclicNext (ofLex a).2 (ofLex b).2) : meets a b := by
        have hh : nextSpoke (ofLex a).2 = (ofLex b).2 := by
          rcases hrail with hlt | ⟨hlast, hzero⟩
          · apply Fin.ext
            exact (Nat.mod_eq_of_lt (hlt ▸ (ofLex b).2.isLt)).trans hlt
          · apply Fin.ext
            change ((ofLex a).2.val + 1) % r = (ofLex b).2.val
            rw [hlast, Nat.mod_self, hzero]
        obtain ⟨x, hx, y, hy, hxy⟩ := hCe (ofLex a).2 (ofLex a).1.rev
        exact ⟨x, Or.inl hx, y, Or.inl (hh ▸ hring ▸ hy), adj_of_labelled_link hH hxy⟩
      have hrad {a b : CylinderCoordinate s r} (hrail : (ofLex a).2 = (ofLex b).2)
          (hring : (ofLex b).1.val + 1 = (ofLex a).1.val) : meets a b := by
        let m : Fin (s - 1) := ⟨(ofLex a).1.rev.val, by
          change s - ((ofLex a).1.val + 1) < s - 1
          omega⟩
        have hj : right m = (ofLex b).1.rev := by
          apply Fin.ext
          change s - ((ofLex a).1.val + 1) + 1 = s - ((ofLex b).1.val + 1)
          have := (ofLex a).1.isLt
          omega
        have hi : left m = (ofLex a).1.rev := Fin.ext rfl
        exact ⟨u (ofLex a).2 m, Or.inl (hi ▸ hu _ _), z (ofLex a).2 m,
          hj ▸ hrail ▸ hTbag _ _ (T _ _).start_mem_support, adj_of_labelled_link hH (he _ _)⟩
      rcases h with ⟨hring, _, hf | hb⟩ | ⟨hrail, hf | hb⟩
      · exact hcirc hring hf
      · exact hsym (hcirc hring.symm hb)
      · exact hsym (hrad hrail.symm hf)
      · exact hrad hrail hb }
  refine ⟨R, ?_, ?_⟩
  · intro i
    let j : Fin s := ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩
    change A.b (A.σ i) ∈ B i j
    apply Or.inl
    apply A.inter_sub_K_circ
    rw [← A.y_last]
    exact (A.mem_mid_V_ends _ j).2
  · intro k q hq
    rcases hq with h | ⟨m, _, h⟩
    · exact Or.inl (mem_iUnion.mpr ⟨_, hCK _ _ h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨_, hWP (hTW _ m h)⟩)

/-- For a presented annulus, the ordered ring-grid model has its fixed
feet on the innermost ring. The radial paths here run between the first
and last rings and meet each ring in a graph path. -/
theorem rooted_ring_grid_of_presented_nest
    {V : Type} {G : SimpleGraph V} {N : Neighborhood V (Sym2 V)} (hN : N.G ≤ Graph.ofSimpleGraph G)
    {D : Presentation N} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {C : Fin s → Graph V (Sym2 V)} {P : Fin r → Graph V (Sym2 V)} {a b : Fin r → V}
    (hC : N.IsNest D C) (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hs' : 2 ≤ s) (ha : ∀ i, a i ∈ V(C ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩))
    (hb : ∀ i, b i ∈ V(C ⟨0, hs⟩))
    (hP : ∀ i, IsGraphPathWithEnds N.G (P i) (a i) (b i))
    (hI : ∀ i j, IsGraphPath N.G (subgraphInter N.G (P i) (C j))) :
    ∃ (σ : Equiv.Perm (Fin r)) (R : MinorModel (ringGrid s r) G),
      (∀ i, b (σ i) ∈ R.bag (toLex (⟨0, hs⟩, i))) ∧
      ∀ k, R.bag k ⊆ (⋃ j, V(C j)) ∪ (⋃ i, V(P i)) := by
  obtain ⟨M, hM⟩ := presented_nest_on_sphere D hC
  let C' (j : Fin s) := C j.rev
  have h0 : C' ⟨0, hs⟩ = C ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ := rfl
  have hlast : C' ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = C ⟨0, hs⟩ := by
    change C ((⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ : Fin s).rev) = C ⟨0, hs⟩
    apply congrArg C
    apply Fin.ext
    change s - ((s - 1) + 1) = 0
    omega
  let A := buildOrderedNestedCylinderData M r s hr hs C' P hM hd
    (fun i => ⟨a i, h0.symm ▸ ha i, b i, hlast.symm ▸ hb i, hP i⟩) (fun i j => hI i j.rev)
  obtain ⟨R, hR, hS⟩ := rooted_ring_grid_of_ordered_nest hN hM hd A
  refine ⟨A.σ, R, ?_, ?_⟩
  · intro i
    have hends (j : Fin r) : IsGraphPathWithEnds N.G (P j) (A.a j) (A.b j) := by
      have hEq : P j = walkSubgraph (A.W j) := by
        apply (Compatible.of_le_le (hP j).le (walkSubgraph_le _)).ext
        · rw [A.P_V j, vertexSet_walkSubgraph]
        · rw [A.P_E j, edgeSet_walkSubgraph]
      exact hEq.symm ▸ isGraphPathWithEnds_walkSubgraph (A.W_simple j)
    have heq : A.b (A.σ i) = b (A.σ i) := by
      rcases (hends (A.σ i)).ends_eq (hP (A.σ i)) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h.symm
      · have hi : (⟨0, hs⟩ : Fin s) ≠ ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ := by
          intro e
          have h := congrArg Fin.val e
          change 0 = s - 1 at h
          omega
        have hm := hlast ▸ A.b_mem (A.σ i)
        exact (Set.disjoint_left.mp (hC.2.1 hi) hm (h ▸ ha (A.σ i))).elim
    exact heq ▸ hR i
  · intro k x hx
    rcases hS k hx with hx' | hx'
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
      exact Or.inl (mem_iUnion.mpr ⟨j.rev, hj⟩)
    · exact Or.inr hx'

/-- A trimmed rail still meets each retained ring in a path, provided
it meets the ring at all. A detour would give two subpaths of the
original rail with the same ends. -/
theorem trimmed_rail_inter_ring_is_path {V E : Type} {G L P C : Graph V E}
    {a b x y : V} (hL : IsGraphPathWithEnds G L a b)
    (hP : IsGraphPathWithEnds G P x y) (hPL : P ≤ L) (hC : C ≤ G)
    (hI : ∃ I, IsGraphPath G I ∧ I ≤ L ∧ I ≤ C ∧ V(I) = V(L) ∩ V(C))
    (hPC : (V(C) ∩ V(P)).Nonempty) : IsGraphPath G (subgraphInter G P C) := by
  obtain ⟨I, ⟨u, v, hI⟩, hIL, hIC, hV⟩ := hI
  rcases isGraphPath_inter_or_exists_detour hC hP hPC with h | h
  · exact (subgraphInter_comm hC hP.le) ▸ h
  · obtain ⟨z, hz, t, ht, _, A, hAP, hA, _, hd, e, he, _, _⟩ := h
    have hzI : z ∈ V(I) := hV.symm ▸ ⟨hPL.vertexSet_mono hz.2, hz.1⟩
    have htI : t ∈ V(I) := hV.symm ▸ ⟨hPL.vertexSet_mono ht.2, ht.1⟩
    obtain ⟨B, hBI, _, hB⟩ := hI.exists_subpath hzI htI
    have heq := eq_of_isGraphPathWithEnds_le hL hA (hAP.trans hPL) hB (hBI.trans hIL)
    exact (Set.disjoint_left.mp hd he ((hBI.trans hIC).edgeSet_mono (heq ▸ he))).elim

private theorem extend_ring_grid_at_inner_feet {V : Type} {G : SimpleGraph V}
    {r s : ℕ} (hs : 0 < s) {X : Set V} (R : MinorModel (ringGrid s r) G)
    (hX : ∀ k, R.bag k ⊆ X) {Y : Fin r → Set V} {a b : Fin r → V}
    (hconn : ∀ i, (G.induce (Y i)).Connected)
    (ha : ∀ i, a i ∈ R.bag (toLex (⟨0, hs⟩, i)))
    (hb : ∀ i, b i ∈ Y i) (hY : ∀ i, Y i ∩ X = {a i})
    (hd : Pairwise fun i j => Disjoint (Y i) (Y j)) :
    ∃ R' : MinorModel (ringGrid s r) G, (∀ i, b i ∈ R'.bag (toLex (⟨0, hs⟩, i))) ∧
      ∀ k, R'.bag k ⊆ X ∪ ⋃ i, Y i := by
  let z : Fin s := ⟨0, hs⟩
  let foot (i : Fin r) : CylinderCoordinate s r := toLex (z, i)
  let tail (k : CylinderCoordinate s r) :=
    if (ofLex k).1 = z then Y (ofLex k).2 else ∅
  have htail (i : Fin r) : tail (foot i) = Y i := ite_eq_left rfl
  have ht (k : CylinderCoordinate s r) : tail k = ∅ ∨ ∃ i, foot i = k ∧ tail k = Y i := by
    by_cases h : (ofLex k).1 = z
    · refine Or.inr ⟨(ofLex k).2, ?_, ite_eq_left h⟩
      apply ofLex.injective
      exact Prod.ext h.symm rfl
    · exact Or.inl (ite_eq_right h)
  have hmix {k l : CylinderCoordinate s r} (hne : k ≠ l) : Disjoint (R.bag k) (tail l) := by
    rcases ht l with h | ⟨j, rfl, h⟩
    · rw [h]; exact disjoint_empty _
    rw [h]
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have he := mem_singleton_iff.mp (hY j ▸ ⟨hx', hX k hx⟩ : x ∈ ({a j} : Set V))
    exact Set.disjoint_left.mp (R.disjoint hne) hx (he.symm ▸ ha j)
  refine ⟨{ bag := fun k => R.bag k ∪ tail k, connected := ?_, disjoint := ?_, contact := ?_ },
    ?_, ?_⟩
  · intro k
    rcases ht k with h | ⟨j, rfl, h⟩
    · rw [h, union_empty]; exact R.connected k
    · rw [h]
      exact G.induce_union_connected (R.connected _).preconnected (hconn j).preconnected
        ⟨a j, ha j, ((hY j).symm ▸ mem_singleton (a j) : a j ∈ Y j ∩ X).1⟩
  · intro k l hne
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨R.disjoint hne, hmix hne⟩, ⟨(hmix hne.symm).symm, ?_⟩⟩
    rcases ht k with h | ⟨i, rfl, h⟩
    · rw [h]; exact empty_disjoint _
    rcases ht l with h' | ⟨j, rfl, h'⟩
    · rw [h']; exact disjoint_empty _
    rw [h, h']
    exact hd (fun e => hne (congrArg foot e))
  · intro k l h
    obtain ⟨x, hx, y, hy, hxy⟩ := R.contact h
    exact ⟨x, Or.inl hx, y, Or.inl hy, hxy⟩
  · intro i
    exact Or.inr ((htail i).symm ▸ hb i)
  · rintro k x (h | h)
    · exact Or.inl (hX k h)
    · rcases ht k with e | ⟨i, _, e⟩
      · exact (e ▸ h : x ∈ (∅ : Set V)).elim
      · exact Or.inr (mem_iUnion.mpr ⟨i, e ▸ h⟩)

/-- The ring-grid model also applies to the full rails of a combed nest.
Trimming them between the extreme rings preserves perpendicularity and
leaves every resulting bag inside the rings and original rails. The
unused tails of the rails restore the roots at the inner boundary. -/
theorem rooted_ring_grid_of_combed_rails
    {V : Type} {G : SimpleGraph V} {N : Neighborhood V (Sym2 V)} (hN : N.G ≤ Graph.ofSimpleGraph G)
    {D : Presentation N} {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hs' : 2 ≤ s)
    {C : Fin s → Graph V (Sym2 V)} {L : Fin r → Graph V (Sym2 V)} {a b : Fin r → V}
    (hC : N.IsNest D C) (hd : Pairwise fun i j => Disjoint V(L i) V(L j))
    (hL : ∀ i, IsGraphPathWithEnds N.G (L i) (a i) (b i))
    (hbi : ∀ i, b i ∈ N.Ω₀.bar)
    (hI : ∀ i j, ∃ I, IsGraphPath N.G I ∧ I ≤ L i ∧ I ≤ C j ∧ V(I) = V(L i) ∩ V(C j)) :
    ∃ (σ : Equiv.Perm (Fin r)) (R : MinorModel (ringGrid s r) G),
      (∀ i, b (σ i) ∈ R.bag (toLex (⟨0, hs⟩, i))) ∧
      ∀ k, R.bag k ⊆ (⋃ j, V(C j)) ∪ (⋃ i, V(L i)) := by
  let first : Fin s := ⟨0, hs⟩
  let last : Fin s := ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩
  let rings := ⋃ j, V(C j)
  have hmeet (i : Fin r) (j : Fin s) : (V(L i) ∩ V(C j)).Nonempty := by
    obtain ⟨I, ⟨x, _, hx⟩, _, _, hV⟩ := hI i j
    exact ⟨x, hV ▸ hx.left_mem⟩
  obtain ⟨hc, hdC, K, hK, hKs, hKN⟩ := hC
  have hb (j : Fin s) (v : V) (hv : v ∈ V(C j)) :
      graphDrawingVertexSet D.Γ v ⊆ subBd (K j) :=
    (hK j).2 ▸ graphDrawingVertexSet_subset_subgraphU_of_mem D.Γ hv
  have outside {j k : Fin s} (hle : j ≤ k) (hne : j ≠ k) {v : V} (hv : v ∈ V(C k)) :
      ¬ graphDrawingVertexSet D.Γ v ⊆ K j := by
    intro h
    have hi := (subset_inter h (hb k _ hv)).trans (inter_subBd_subset_subBd (hKN _ _ hle))
    exact Set.disjoint_left.mp (hdC hne)
      (mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU D.Γ (hc j).1
        ((hc k).1.vertexSet_mono hv) ((hK j).2 ▸ hi)) hv
  choose y hy T W hTL hWL hT hW hU hTW _ hTr using fun i =>
    (hL i).symm.exists_first_split_at_mem (Y := rings)
      ((hmeet i first).mono (inter_subset_inter_right _ (subset_iUnion (fun j => V(C j)) first)))
  have hyfirst (i : Fin r) : y i ∈ V(C first) := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hy i).2
    by_cases h : first = j
    · exact h.symm ▸ hj
    have hbK : graphDrawingVertexSet D.Γ (b i) ⊆ K first := by
      rw [graphDrawingVertexSet_eq_singleton D.Γ (N.bar₀_subset (hbi i)), singleton_subset_iff]
      exact (hKs first).1 (isClosedDisc_Δ₀_and_mem_of_mem_bar₀ D (hbi i)).2
    obtain ⟨v, hvT, hvC⟩ := contact_between_inside_and_outside D.Γ (hK first).1 (hc first).1
      ((subBd_eq_discBd_plane (hK first).1).symm.trans (hK first).2)
      ((hT i).mono ((hL i).le)) hbK (outside (Nat.zero_le _) h hj)
    by_cases he : v = y i
    · exact he ▸ hvC
    · exact (Set.disjoint_left.mp (hTr i) ⟨hvT, he⟩ (mem_iUnion.mpr ⟨first, hvC⟩)).elim
  have houter (i : Fin r) : (V(W i) ∩ V(C last)).Nonempty := by
    obtain ⟨x, hx, hxC⟩ := hmeet i last
    have hout : x ∉ V(T i) := by
      intro hxT
      by_cases he : x = y i
      · have hne : first ≠ last := by
          intro e
          have h := congrArg Fin.val e
          change 0 = s - 1 at h
          omega
        exact Set.disjoint_left.mp (hdC hne) (he.symm ▸ hyfirst i) hxC
      · exact Set.disjoint_left.mp (hTr i) ⟨hxT, he⟩ (mem_iUnion.mpr ⟨last, hxC⟩)
    have hV : V(T i) ∪ V(W i) = V(L i) := (vertexSet_subgraphUnion _ _ _).symm.trans
      (congrArg Graph.vertexSet (hU i))
    exact ⟨x, (hV.symm ▸ hx : x ∈ V(T i) ∪ V(W i)).resolve_left hout, hxC⟩
  choose x hx using houter
  choose P hPW _ hP₀ using fun i => (hW i).symm.exists_subpath (hx i).1 (hW i).left_mem
  have hPL (i : Fin r) : P i ≤ L i := (hPW i).trans (hWL i)
  have hP (i : Fin r) := (hP₀ i).mono (hL i).le
  have hPmeet (i : Fin r) (j : Fin s) : (V(C j) ∩ V(P i)).Nonempty := by
    by_cases hj : j = last
    · subst j
      exact ⟨x i, (hx i).2, (hP i).left_mem⟩
    have hyK : graphDrawingVertexSet D.Γ (y i) ⊆ K j :=
      (hb first _ (hyfirst i)).trans
        ((GM09.subBd_subset_of_isClosed (hK first).1.isCompact.isClosed).trans
          (hKN _ _ (Nat.zero_le _)))
    have hxK : ¬ graphDrawingVertexSet D.Γ (x i) ⊆ K j := by
      have hjlast : j ≤ last := by
        change j.val ≤ s - 1
        have := j.isLt
        omega
      exact outside hjlast hj (hx i).2
    have h := contact_between_inside_and_outside D.Γ (hK j).1 (hc j).1
      ((subBd_eq_discBd_plane (hK j).1).symm.trans (hK j).2) (hP i).symm hyK hxK
    rwa [inter_comm] at h
  obtain ⟨σ, R, hfoot, hR⟩ := rooted_ring_grid_of_presented_nest hN hr hs
    ⟨hc, hdC, K, hK, hKs, hKN⟩
    (fun i j hij => (hd hij).mono (hPL i).vertexSet_mono (hPL j).vertexSet_mono)
    hs' (fun i => (hx i).2) hyfirst hP
    (fun i j => trimmed_rail_inter_ring_is_path (hL i) (hP i) (hPL i) (hc j).1 (hI i j) (hPmeet i j))
  let Y (i : Fin r) := V(T (σ i))
  have hTail (i : Fin r) : Y i ∩ (rings ∪ ⋃ j, V(P j)) = {y (σ i)} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr
      ⟨(hT _).right_mem, Or.inl (mem_iUnion.mpr ⟨first, hyfirst _⟩)⟩)
    rintro v ⟨hv, hv' | hv'⟩
    · by_contra h
      exact Set.disjoint_left.mp (hTr _) ⟨hv, h⟩ hv'
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hv'
      by_cases he : j = σ i
      · subst j
        exact hTW _ ▸ ⟨hv, (hPW _).vertexSet_mono hj⟩
      · exact (Set.disjoint_left.mp (hd (fun h => he h.symm)) ((hTL _).vertexSet_mono hv)
          ((hPL _).vertexSet_mono hj)).elim
  obtain ⟨R', hR', hsub⟩ := extend_ring_grid_at_inner_feet hs R hR
    (Y := Y) (a := y ∘ σ) (b := b ∘ σ)
    (fun i => connected_induced_of_graphConnected (((hTL _).trans (hL _).le).trans hN)
      (GM01.graphConnected_of_isGraphPath (hT _))) hfoot (fun i => (hT (σ i)).left_mem) hTail
    (fun i j hij => (hd (σ.injective.ne hij)).mono (hTL _).vertexSet_mono (hTL _).vertexSet_mono)
  refine ⟨σ, R', hR', fun k => (hsub k).trans ?_⟩
  rintro v ((hv | hv) | hv)
  · exact Or.inl hv
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    exact Or.inr (mem_iUnion.mpr ⟨i, (hPL i).vertexSet_mono hi⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    exact Or.inr (mem_iUnion.mpr ⟨σ i, (hTL (σ i)).vertexSet_mono hi⟩)

/-- A subgraph with simple edge labels has its simple shadow in the same host. -/
theorem shadow_le_of_labelled_le {V : Type} {H : Graph V (Sym2 V)} {G : SimpleGraph V}
    (hle : H ≤ Graph.ofSimpleGraph G) : fromEdgeSet E(H) ≤ G := by
  intro u v huv
  obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet ((fromEdgeSet_adj _).mp huv).1
  have h := hab.mono hle
  rw [Graph.ofSimpleGraph_isLink] at h
  exact h.2

/-- Widen the host while keeping each branch set. -/
def widenMinorModel {U V : Type} {F : SimpleGraph U} {G H : SimpleGraph V}
    (hle : G ≤ H) (R : MinorModel F G) : MinorModel F H where
  bag := R.bag
  connected k := (R.connected k).mono (fun _ _ h => hle h)
  disjoint := R.disjoint
  contact := by
    intro _ _ h
    obtain ⟨a, ha, b, hb, hab⟩ := R.contact h
    exact ⟨a, ha, b, hb, hle hab⟩

/-- The cylinder bags and their connecting edges lie in the rural
annulus. Its inner cyclic permutation is the one measuring cap crossings. -/
theorem annular_grid_and_cap_of_perpendicular_matching
    {V : Type} {G : SimpleGraph V} {S : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hN : N.G ≤ Graph.ofSimpleGraph G) {r : ℕ} (hr : 0 < 2 * r) {a b : Fin r → V}
    (h : HasPerpendicularCrossedMatching S N a b) :
    ∃ (M : Fin r → Graph V (Sym2 V)) (x y : Fin r → V) (O : Neighborhood V (Sym2 V))
      (foot : Fin (2 * r) → V)
      (R : MinorModel (ringGrid 3 (2 * r)) (fromEdgeSet E(O.G))),
      O.G ≤ N.G ∧ O.IsRural ∧ (∀ i, foot i ∈ O.Ω₀.bar) ∧
      (∀ i, IsGraphPathWithEnds S.G (M i) (x i) (y i) ∧ x i ≠ y i) ∧
      Pairwise (fun i j => Disjoint V(M i) V(M j)) ∧
      (∀ i j, i ≠ j → (O.Ω₀.Crosses (x i) (y i) (x j) (y j) ↔
        N.Ω.Crosses (a i) (b i) (a j) (b j))) ∧
      SameMatchingEndCrossings N.Ω O.Ω₀ a b x y ∧
      range foot = range x ∪ range y ∧
      (∀ i, R.bag (toLex (0, i)) ∩ (⋃ j, V(M j)) = {foot i}) ∧
      ∀ k : CylinderCoordinate 3 (2 * r), (ofLex k).1 ≠ 0 →
        Disjoint (R.bag k) (⋃ j, V(M j)) := by
  obtain ⟨M, x, y, N', D', C, L, u, v, hNG, hC, hM, hMdisj, hcr, horder, _, hv, hCcap,
    hL, hLd, hI⟩ := h
  let cap := ⋃ j, V(M j)
  have hann : N'.G ≤ Graph.ofSimpleGraph (fromEdgeSet E(N'.G)) := by
    refine ⟨subset_univ _, ?_⟩
    intro e a b he
    have h := he.mono (hNG.trans hN)
    rw [Graph.ofSimpleGraph_isLink] at h ⊢
    obtain ⟨rfl, hab⟩ := h
    exact ⟨rfl, (fromEdgeSet_adj _).mpr ⟨he.edge_mem, (show G.Adj a b from hab).ne⟩⟩
  obtain ⟨σ, R, hR, hsub⟩ := rooted_ring_grid_of_combed_rails hann
    hr (by decide : 0 < 3) (by decide : 2 ≤ 3) hC hLd (fun i => (hL i).1.1)
    (fun i => ((hL i).1.2.2 ▸ mem_singleton (v i) : v i ∈ V(L i) ∩ N'.Ω₀.bar).2) hI
  let foot := v ∘ σ
  have hfeet : range foot = range x ∪ range y := by
    change range (v ∘ σ) = _
    rw [range_comp, σ.surjective.range_eq, image_univ]
    exact hv
  have hcontact {k : CylinderCoordinate 3 (2 * r)} {z : V}
      (hz : z ∈ R.bag k) (hzM : z ∈ cap) : ∃ i, k = toLex (0, i) ∧ z = foot i := by
    rcases hsub k hz with hc | hl
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hc
      exact (Set.disjoint_left.mp (hCcap j) hj hzM).elim
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hl
      have he := mem_singleton_iff.mp ((hL j).2 ▸ ⟨hj, hzM⟩ : z ∈ ({v j} : Set V))
      let i := σ.symm j
      have hzi : z = foot i := by simpa only [foot, Function.comp_apply, i, Equiv.apply_symm_apply] using he
      have hi : z ∈ R.bag (toLex (0, i)) := hzi.symm ▸ hR i
      by_cases hk : k = toLex (0, i)
      · exact ⟨i, hk, hzi⟩
      · exact (Set.disjoint_left.mp (R.disjoint hk) hz hi).elim
  refine ⟨M, x, y, N', foot, R, hNG, ?_, ?_, hM, hMdisj, hcr, horder, hfeet, ?_, ?_⟩
  · exact ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ, D'.U_subset,
      D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩
  · intro i
    exact ((hL (σ i)).1.2.2 ▸ mem_singleton (foot i) :
      foot i ∈ V(L (σ i)) ∩ N'.Ω₀.bar).2
  · intro i
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hR i, ?_⟩)
    · rintro z ⟨hz, hzM⟩
      obtain ⟨j, hj, he⟩ := hcontact hz hzM
      have hij : i = j := congrArg (fun k => (ofLex k).2) hj
      exact mem_singleton_iff.mpr (he.trans (congrArg foot hij.symm))
    · exact ((hL (σ i)).2 ▸ mem_singleton (foot i) : foot i ∈ V(L (σ i)) ∩ cap).2
  · intro k hk
    refine Set.disjoint_left.mpr (fun _ hz hzM => ?_)
    obtain ⟨i, hi, _⟩ := hcontact hz hzM
    exact hk (congrArg (fun p => (ofLex p).1) hi)

/-- Extract a rooted three-ring model and its cap from a combed crossed
matching. Every cap foot is in its own rim bag, and these are the only
contacts of the cap with the cylinder bags. -/
theorem rooted_grid_and_cap_of_perpendicular_matching
    {V : Type} {G : SimpleGraph V} {S : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hN : N.G ≤ Graph.ofSimpleGraph G) {r : ℕ} (hr : 0 < 2 * r) {a b : Fin r → V}
    (h : HasPerpendicularCrossedMatching S N a b) :
    ∃ (M : Fin r → Graph V (Sym2 V)) (x y : Fin r → V) (Ω₀ : CyclicPerm V)
      (foot : Fin (2 * r) → V) (R : MinorModel (ringGrid 3 (2 * r)) G),
      (∀ i, IsGraphPathWithEnds S.G (M i) (x i) (y i) ∧ x i ≠ y i) ∧
      Pairwise (fun i j => Disjoint V(M i) V(M j)) ∧
      (∀ i j, i ≠ j → (Ω₀.Crosses (x i) (y i) (x j) (y j) ↔
        N.Ω.Crosses (a i) (b i) (a j) (b j))) ∧
      range foot = range x ∪ range y ∧
      (∀ i, R.bag (toLex (0, i)) ∩ (⋃ j, V(M j)) = {foot i}) ∧
      ∀ k : CylinderCoordinate 3 (2 * r), (ofLex k).1 ≠ 0 →
        Disjoint (R.bag k) (⋃ j, V(M j)) := by
  obtain ⟨M, x, y, O, foot, R, hON, _, _, hM, hd, hc, _, hf, hroot, hcap⟩ :=
    annular_grid_and_cap_of_perpendicular_matching hN hr h
  let R' := widenMinorModel (shadow_le_of_labelled_le (hON.trans hN)) R
  exact ⟨M, x, y, O.Ω₀, foot, R', hM, hd, hc, hf, hroot, hcap⟩

/-- Lift a certificate on a capped three-ring cylinder using the rail
order and inner feet of the combed drawing. -/
theorem minor_of_cap_on_ordered_nest
    {V U : Type} {G : SimpleGraph V} {F : SimpleGraph U}
    {H : Graph V (Sym2 V)} (hH : H ≤ Graph.ofSimpleGraph G)
    {D : PlanarDrawing H} {r j : ℕ} {C : Fin 3 → Graph V (Sym2 V)}
    {P : Fin r → Graph V (Sym2 V)} {edges : List (Fin (r + j) × Fin (r + j))}
    (hC : IsNestedCircuitSeq D 3 C) (hP : Pairwise fun i j => Disjoint V(P i) V(P j))
    (A : OrderedNestedCylinderData D r 3 (by decide) C P) (B : MinorModel (capGraph edges) G)
    (hfoot : ∀ i : Fin r,
      B.bag (i.castAdd j) ∩ ((⋃ k, V(C k)) ∪ (⋃ k, V(P k))) = {A.b (A.σ i)})
    (hinside : ∀ i : Fin j, Disjoint (B.bag (i.natAdd r)) ((⋃ k, V(C k)) ∪ (⋃ k, V(P k))))
    (certificate : IsMinor F (cappedCylinder edges)) : IsMinor F G := by
  obtain ⟨R, hR, hs⟩ := rooted_ring_grid_of_ordered_nest hH hC hP A
  exact minor_of_cap_on_rooted_model R B (A.b ∘ A.σ) hR hs hfoot hinside certificate

end Paper2.ExtLinkages
