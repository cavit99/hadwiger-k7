module

public import Paper2.ExtLinkages.TargetTemplate
public import Paper2.ExtLinkages.ExcursionWidth
import Paper2.ExtLinkages.SpecialPockets
import Paper2.ExtLinkages.NestCut
import GraphMinor.GM07.CylinderTrim
import GraphMinor.GM09.Section9

/-! An ordinary return of the realised forest remains in a single
template edge when the common centres are inside the core. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface Topology

/-- A leaf has its unique edge and an internal vertex has its three arms. -/
theorem TargetTemplate.exists_incident_edge {n r : ℕ} (J : TargetTemplate n r) (v : Fin n) :
    ∃ e, J.a e = v ∨ J.b e = v := by
  classical
  by_cases hv : v ∈ J.leaves
  · exact (J.leafEdge v hv).exists
  · obtain ⟨f, hf⟩ := J.star v hv
    exact ⟨f 0, (show f 0 ∈ {e | J.a e = v ∨ J.b e = v} from hf ▸ mem_range_self 0)⟩

/-- When every path meets the other pieces only at its own ends, those
contacts determine all its intersections with the marked centres. -/
def TargetTemplate.subdivisionPaths_of_piece_contacts {V E : Type} {G : Graph V E} {n r : ℕ}
    (J : TargetTemplate n r) {c : Fin n → V} (P : Fin r → Graph V E)
    (hP : ∀ i, IsGraphPathWithEnds G (P i) (c (J.a i)) (c (J.b i)))
    (hi : ∀ ⦃i j⦄, i ≠ j → V(P i) ∩ V(P j) ⊆ {c (J.a i), c (J.b i)}) :
    SubdivisionPaths G c J.a J.b where
  path := P
  ends := hP
  centres := by
    intro i
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨hx, ⟨v, rfl⟩⟩
      obtain ⟨j, hj⟩ := J.exists_incident_edge v
      by_cases hji : j = i
      · subst j
        exact hj.elim (fun he => Or.inl (congrArg c he.symm)) (fun he => Or.inr (congrArg c he.symm))
      · have hcv : c v ∈ V(P j) := by
          rcases hj with h | h
          · exact h ▸ (hP j).left_mem
          · exact h ▸ (hP j).right_mem
        exact hi (Ne.symm hji) ⟨hx, hcv⟩
    · rintro _ (rfl | rfl)
      · exact ⟨(hP i).left_mem, mem_range_self _⟩
      · exact ⟨(hP i).right_mem, mem_range_self _⟩
  meet := by
    intro i j hij z hz
    exact (hi hij hz).elim (fun he => he.symm ▸ mem_range_self _) (fun he => he.symm ▸ mem_range_self _)

private theorem simple_walk_edges_le_member_of_no_switch {V E ι : Type} {G : Graph V E}
    {F : ι → Graph V E} (hF : ∀ i, F i ≤ G) {X : Set V}
    (hi : Pairwise fun i j => V(F i) ∩ V(F j) ⊆ X)
    {a b : V} (W : GraphWalk G a b) (hW : W.IsSimple) (hab : a ≠ b)
    (hcover : ∀ e ∈ W.edges, e ∈ ⋃ i, E(F i))
    (hX : ∀ z ∈ W.support, z ≠ a → z ≠ b → z ∉ X) :
    ∃ i, ∀ e ∈ W.edges, e ∈ E(F i) := by
  induction W with
  | nil _ => exact (hab rfl).elim
  | @cons u v t e hlink W ih =>
    have hs : ¬ u ∈ W.support ∧ W.IsSimple := List.nodup_cons.mp hW
    obtain ⟨i, hei⟩ := mem_iUnion.mp (hcover e (List.mem_cons_self))
    by_cases hvt : v = t
    · have hnil : W.edges = [] := by
        subst t
        cases W with
        | nil _ => rfl
        | cons _ R =>
          have hn : ¬ v ∈ R.support ∧ R.IsSimple := List.nodup_cons.mp hs.2
          exact (hn.1 R.end_mem_support).elim
      refine ⟨i, fun f hf => ?_⟩
      rw [GraphWalk.edges_cons, hnil, List.mem_singleton] at hf
      exact hf.symm ▸ hei
    have hTail : ∀ z ∈ W.support, z ≠ v → z ≠ t → z ∉ X := fun z hz _ hn =>
      hX z (List.mem_cons_of_mem _ hz) (fun h => hs.1 (h ▸ hz)) hn
    obtain ⟨j, hE⟩ := ih hs.2 hvt (fun f hf => hcover f (List.mem_cons_of_mem _ hf)) hTail
    obtain ⟨w, f, hfv, T, heq⟩ := GM07.exists_cons_of_ne W hvt
    have hfj := hE f (heq.symm ▸ List.mem_cons_self)
    have hvI := (((hF i).isLink_iff hei).mpr hlink).right_mem
    have hvJ := (((hF j).isLink_iff hfj).mpr hfv).left_mem
    have hij : i = j := by
      by_contra h
      exact hX v (List.mem_cons_of_mem _ W.start_mem_support)
        (fun h' => hs.1 (h' ▸ W.start_mem_support)) hvt (hi h ⟨hvI, hvJ⟩)
    subst j
    refine ⟨i, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hei
    · exact hE f hf

/-- In a family meeting only in a marked set, every nontrivial path
covered edge by edge and avoiding that set internally lies in one member. -/
theorem path_le_member_of_edges_covered {V E ι : Type} {G P : Graph V E}
    {F : ι → Graph V E} (hF : ∀ i, F i ≤ G) {X : Set V}
    (hi : Pairwise fun i j => V(F i) ∩ V(F j) ⊆ X)
    {a b : V} (hP : IsGraphPathWithEnds G P a b) (hab : a ≠ b)
    (hcover : E(P) ⊆ ⋃ i, E(F i)) (hX : Disjoint (V(P) \ {a, b}) X) :
    ∃ i, P ≤ F i := by
  have hPath := hP
  obtain ⟨hPG, W, hW, hVP, hEP⟩ := hP
  obtain ⟨U, hUV, hUE⟩ := exists_walk_up_of_le hPG W
  have hU : U.IsSimple := by unfold GraphWalk.IsSimple; rwa [hUV]
  have hVE : V(P) = {z | z ∈ U.support} := by rw [hUV, hVP]
  have hEE : E(P) = {e | e ∈ U.edges} := by rw [hUE, hEP]
  have hInt (z : V) (hz : z ∈ U.support) (hza : z ≠ a) (hzb : z ≠ b) : z ∉ X :=
    fun hzX => disjoint_left.mp hX ⟨hVE.symm ▸ hz, fun h => h.elim hza hzb⟩ hzX
  have hCover (e : E) (he : e ∈ U.edges) : e ∈ ⋃ i, E(F i) := hcover (hEE.symm ▸ he)
  obtain ⟨i, hEi⟩ := simple_walk_edges_le_member_of_no_switch (fun j => hF j) hi U hU hab hCover hInt
  have hPE (e : E) (he : e ∈ E(P)) : e ∈ E(F i) := hEi e
    (show e ∈ {d | d ∈ U.edges} from hEE ▸ he)
  refine ⟨i, (Compatible.of_le_le hPG (hF i)).le_iff.mpr ⟨?_, hPE⟩⟩
  intro z hz
  obtain ⟨e, _, w, hzw⟩ := hPath.exists_inc_of_mem_of_ne hab hz
  exact (((hF i).isLink_iff (hPE e hzw.edge_mem)).mpr (hzw.mono hPG)).left_mem

/-- When the centres are distinct, an intersection of two template paths
is a centre indexed by a common endpoint of the two template edges. -/
theorem SubdivisionPaths.meet_subset_of_shared_ends {V E : Type} {G : Graph V E}
    {n r : ℕ} {c : Fin n → V} {a b : Fin r → Fin n}
    (P : SubdivisionPaths G c a b) (hc : Function.Injective c) {X : Set V}
    (hX : ∀ i j k, i ≠ j → k ∈ ({a i, b i} : Set (Fin n)) →
      k ∈ ({a j, b j} : Set (Fin n)) → c k ∈ X) :
    Pairwise fun i j => V(P.path i) ∩ V(P.path j) ⊆ X := by
  rintro i j hij z ⟨hzi, hzj⟩
  obtain ⟨k, rfl⟩ := P.meet hij ⟨hzi, hzj⟩
  have hi : c k ∈ ({c (a i), c (b i)} : Set V) := P.centres i ▸ ⟨hzi, mem_range_self _⟩
  have hj : c k ∈ ({c (a j), c (b j)} : Set V) := P.centres j ▸ ⟨hzj, mem_range_self _⟩
  exact hX i j k hij (hi.elim (fun h => Or.inl (hc h)) (fun h => Or.inr (hc h)))
    (hj.elim (fun h => Or.inl (hc h)) (fun h => Or.inr (hc h)))

/-- A placement with leaves on the outer cuff and junctions strictly in
the core is injective. Distinct edge paths can then meet only in that
strict core. -/
theorem TargetTemplate.meet_in_core_after_sweep {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    {n r : ℕ} (J : TargetTemplate n r) {fixed c : Fin n → V} (hc : J.Placement fixed c)
    (P : SubdivisionPaths S.G c J.a J.b)
    (hLeaf : ∀ i ∈ J.leaves, fixed i ∈ N.Ω.bar)
    (hCore : ∀ i ∉ J.leaves, c i ∈ V(T.G) \ N.Ω₀.bar) :
    Function.Injective c ∧
      Pairwise fun i j => V(P.path i) ∩ V(P.path j) ⊆ V(T.G) \ N.Ω₀.bar := by
  have hcuff : V(T.G) ∩ V(N.G) = N.Ω₀.bar := hcomp.2.2.1 ▸ hcomp.2.2.2.symm
  have diff {i j : Fin n} (hi : i ∈ J.leaves) (hj : j ∉ J.leaves) : c i ≠ c j := by
    intro h
    have hN : c i ∈ V(N.G) := N.bar_subset ((hc.1 i hi).symm ▸ hLeaf i hi)
    exact (hCore j hj).2 (hcuff ▸ ⟨(hCore j hj).1, h ▸ hN⟩)
  have hinj : Function.Injective c := by
    intro i j he
    by_contra hij
    rcases (hc.2 i j hij he).1 with h | h
    · exact diff h.1 h.2 he
    · exact diff h.1 h.2 he.symm
  refine ⟨hinj, P.meet_subset_of_shared_ends hinj ?_⟩
  intro i j k hij hi hj
  apply hCore k
  intro hk
  obtain ⟨e, _, huniq⟩ := J.leafEdge k hk
  have hie : i = e := huniq i (hi.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
  have hje : j = e := huniq j (hj.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
  exact hij (hie.trans hje.symm)

/-- Once all contacts between different edge paths are strictly in the
core, an annular return of any reconstructed obstruction path belongs to
one of the original edge paths. -/
theorem SubdivisionPaths.return_le_template_edge {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N) {D : Presentation N}
    {n r : ℕ} {c : Fin n → V} {a b : Fin r → Fin n}
    (P : SubdivisionPaths S.G c a b)
    (hi : Pairwise fun i j => V(P.path i) ∩ V(P.path j) ⊆ V(T.G) \ N.Ω₀.bar)
    (R : InnerReturn D) (hE : E(R.graph) ⊆ ⋃ i, E(P.path i)) :
    ∃ i, R.graph ≤ P.path i := by
  have hcuff : V(T.G) ∩ V(N.G) = N.Ω₀.bar := hcomp.2.2.1 ▸ hcomp.2.2.2.symm
  refine path_le_member_of_edges_covered (fun i => (P.ends i).le) hi
    (R.path.mono hcomp.1.1.2.1) R.ne hE ?_
  exact disjoint_left.mpr fun z hz hzT => hzT.2 (hcuff ▸ ⟨hzT.1, R.path.le.vertexSet_mono hz.1⟩)

/-- An internal vertex of a subpath has two distinct incident edges in
the host path, so it cannot be an end of the host path. -/
private theorem subpath_internal_not_host_end {V E : Type} {G P Q : Graph V E}
    {a b x y v : V} (hP : IsGraphPathWithEnds G P a b) (hQ : IsGraphPathWithEnds G Q x y)
    (hQP : Q ≤ P) (hv : v ∈ V(Q) \ {x, y}) : v ∉ ({a, b} : Set V) := by
  obtain ⟨U, W, hUQ, hWQ, hU, hW, _, _, hUW⟩ := hQ.exists_split_at hv.1
  obtain ⟨e, he, hvE⟩ := hU.symm.exists_inc_left_of_ne (fun h => hv.2 (Or.inl h))
  obtain ⟨f, hf, hvF⟩ := hW.exists_inc_left_of_ne (fun h => hv.2 (Or.inr h))
  have hef : e ≠ f := fun h => disjoint_left.mp hUW he (h.symm ▸ hf)
  have hvEP := hvE.mono (hUQ.trans hQP)
  have hvFP := hvF.mono (hWQ.trans hQP)
  rintro (rfl | rfl)
  · exact hef (hP.inc_left_unique hvEP.edge_mem hvFP.edge_mem hvEP hvFP)
  · exact hef (hP.symm.inc_left_unique hvEP.edge_mem hvFP.edge_mem hvEP hvFP)

/-- After the common centres have entered the strict core, an
edge-minimal subdivision has no returns through the retained rings
beyond twice the host's width bound. This applies also to returns
in obstruction paths reconstructed from several template edges. -/
theorem bounded_width_ordinary_template_returns {V : Type} [Finite V] {G : SimpleGraph V}
    {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {s w : ℕ} {C : Fin s → Graph V (Sym2 V)} (hC : N.IsNest D C)
    (K : Fin s → Set EuclideanPlane) (hK : ∀ j, IsClosedDisc (K j))
    (hbd : ∀ j, discBd (K j) = graphDrawingSubgraphU D.Γ (C j))
    (hinner : ∀ j, D.Δ₀ ⊆ interior (K j))
    (hnest : ∀ j k : Fin s, j < k → K j ⊆ interior (K k))
    (hCo : ∀ j, Disjoint V(C j) N.Ω.bar)
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w)
    {n r : ℕ} {c : Fin n → V} {a b : Fin r → Fin n}
    (P : SubdivisionPaths S.G c a b)
    (hcentres : ∀ i, c i ∈ N.Ω.bar ∨ c i ∈ V(T.G) \ N.Ω₀.bar)
    (hshared : Pairwise fun i j => V(P.path i) ∩ V(P.path j) ⊆ V(T.G) \ N.Ω₀.bar)
    (hd : Pairwise fun i j => Disjoint E(P.path i) E(P.path j))
    (hmin : ∀ Q : SubdivisionPaths S.G c a b,
      (P.offRingEdges (⋃ j, E(C j))).ncard ≤ (Q.offRingEdges (⋃ j, E(C j))).ncard) :
    ∀ (R : InnerReturn D), E(R.graph) ⊆ ⋃ i, E(P.path i) →
      ∀ j : Fin s, 2 * w ≤ j.val → Disjoint V(R.graph) V(C j) := by
  classical
  have hNG := hcomp.1.1.2.1
  have hcuff : V(T.G) ∩ V(N.G) = N.Ω₀.bar := hcomp.2.2.1 ▸ hcomp.2.2.2.symm
  let valid (R : InnerReturn D) : Prop := ∃ i, R.graph ≤ P.path i
  have hRord {R : InnerReturn D} (hR : valid R) :
      Disjoint (V(R.graph) \ N.Ω₀.bar) (range c) := by
    obtain ⟨i, hi⟩ := hR
    refine disjoint_left.mpr fun z hz hc => ?_
    have hEnd := (P.centres i).subset ⟨hi.vertexSet_mono hz.1, hc⟩
    exact subpath_internal_not_host_end (P.ends i) (R.path.mono hNG) hi
      ⟨hz.1, fun h => h.elim (fun h => hz.2 (h.symm ▸ R.a_mem))
        (fun h => hz.2 (h.symm ▸ R.b_mem))⟩ hEnd
  have hCritOut (v : V) (hv : v ∈ range c) (hvN : v ∈ V(N.G)) :
      ∀ R : InnerReturn D, vertexPt D.Γ v ∉ interior R.pocket := by
    obtain ⟨i, rfl⟩ := hv
    rcases hcentres i with h | h
    · intro R hvR
      have hp : vertexPt D.Γ (c i) ∈ graphDrawingVertexSet D.Γ (c i) :=
        (mem_vertexSet_iff D.Γ hvN).mpr rfl
      have hbd' := (D.mem_bd_Δ_iff (c i) hvN).mpr h hp
      rw [subBd_eq_discBd_plane D.isClosedDisc_Δ] at hbd'
      have hi := interior_mono R.pocket_inside hvR
      rw [interior_eq_discInt_plane D.isClosedDisc_Δ] at hi
      exact hi.2 hbd'
    · exact (h.2 (hcuff ▸ ⟨h.1, hvN⟩)).elim
  have hRingCrit (j : Fin s) : Disjoint V(C j) (range c) := by
    refine disjoint_left.mpr fun z hz ⟨i, h⟩ => ?_
    subst z
    rcases hcentres i with hi | hi
    · exact disjoint_left.mp (hCo j) hz hi
    · exact hi.2 (hcuff ▸ ⟨hi.1, (hC.1 j).1.vertexSet_mono hz⟩)
  suffices hBound : ∀ R, valid R → ∀ j : Fin s, 2 * w ≤ j.val →
      Disjoint V(R.graph) V(C j) by
    intro R hR j hj
    exact hBound R (P.return_le_template_edge hcomp hshared R hR) j hj
  refine bounded_width_clean_target_returns hSG hcomp hclean hC K hK hbd hinner hnest hwidth
    (critical := range c) (F := S.G) (R := P.path) (a := c ∘ a) (b := c ∘ b) le_rfl
    (fun i => (P.ends i).le) P.ends (fun i => mem_range_self (a i)) (fun i => mem_range_self (b i))
    (fun i => (P.centres i).subset) valid
    (fun R _ => R.path.le.trans hNG) ?_ ?_ ?_ ?_ ?_ ?_
  · intro R hR v hv
    exact (disjoint_left.mp (hRord hR) hv.1 hv.2).elim
  · intro R hR v hv
    exact (disjoint_left.mp (hRord hR) hv.1 hv.2).elim
  · exact fun R _ v hv hvN => hCritOut v hv hvN R
  · intro R hR i e v u he hv hvcuff hvcrit
    obtain ⟨j, hj⟩ := hR
    have hvJ := hj.vertexSet_mono hv
    have hij : i = j := by
      by_contra h
      exact hvcrit (P.meet h ⟨he.left_mem, hvJ⟩)
    subst j
    exact incident_edges_of_subpath_at_interior_vertex (P.ends i) (R.path.mono hNG) hj
      ⟨hv, fun h => h.elim (fun h => hvcuff (h.symm ▸ R.a_mem))
        (fun h => hvcuff (h.symm ▸ R.b_mem))⟩ ⟨u, he⟩
  · intro R hR j A B x y _ hAC hBR hA hB _ _ he
    obtain ⟨i, hi⟩ := hR
    have hAE : E(A) ⊆ ⋃ k, E(C k) := hAC.edgeSet_mono.trans (subset_iUnion (fun k => E(C k)) j)
    have hAX : V(A) ∩ range c ⊆ {x, y} :=
      fun _ hv => (disjoint_left.mp (hRingCrit j) (hAC.vertexSet_mono hv.1) hv.2).elim
    obtain ⟨q, hq, hqP⟩ := P.ring_shortcut_on_edge_blocked (⋃ j, E(C j)) S.finite_E hmin hd i
      (hB.mono hNG) (hBR.trans hi) (hA.mono hNG) hAE hAX
      (by
        obtain ⟨e, heB, heC⟩ := he
        exact ⟨e, heB, fun h => by obtain ⟨j, hj⟩ := mem_iUnion.mp h; exact heC j hj⟩)
    obtain ⟨k, hk⟩ := mem_iUnion.mp hqP
    exact ⟨k, q, hq, hk⟩
  · exact fun R Q _ i hi _ _ => ⟨i, hi⟩

/-- With the junctions already behind the inner cuff, minimise the
realisation at the same centres and retain rings missed by all returns. -/
theorem target_with_clear_rings_in_strict_core {V : Type} [Finite V] {G : SimpleGraph V}
    {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hcomp : S.IsComposition T N) {w s : ℕ}
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w) (hn : N.HasBreadthGe (2 * w + s + 3))
    {n r : ℕ} (J : TargetTemplate n r) {fixed c : Fin n → V}
    (hc : J.Placement fixed c) (P : SubdivisionPaths S.G c J.a J.b)
    (hleaf : ∀ i ∈ J.leaves, fixed i ∈ N.Ω.bar)
    (hcore : ∀ i ∉ J.leaves, c i ∈ V(T.G) \ N.Ω₀.bar) :
    ∃ (T' : Society V (Sym2 V)) (N' : Neighborhood V (Sym2 V))
      (D' : Presentation N') (C' : Fin s → Graph V (Sym2 V))
      (F : SubdivisionPaths S.G c J.a J.b),
      S.IsComposition T' N' ∧ N'.Ω = N.Ω ∧ IsCleanPresentation D' ∧ N'.IsNest D' C' ∧
      (∀ j, Disjoint V(C' j) N'.Ω.bar) ∧ (∀ j, Disjoint V(C' j) N'.Ω₀.bar) ∧
      (∀ i ∉ J.leaves, c i ∈ V(T'.G) \ N'.Ω₀.bar) ∧ Function.Injective c ∧
      (Pairwise fun i j => V(F.path i) ∩ V(F.path j) ⊆ V(T'.G) \ N'.Ω₀.bar) ∧
      (∀ j (R : InnerReturn D'), E(R.graph) ⊆ ⋃ i, E(F.path i) → Disjoint V(R.graph) V(C' j)) ∧
      N'.G ≤ N.G := by
  classical
  have hsimple : IsSimpleGraph N.G := by
    have hNG := hcomp.1.1.2.1.trans hSG
    constructor
    · intro e _ v h
      have h' := h.mono hNG
      rw [Graph.ofSimpleGraph_isLink] at h'
      obtain ⟨rfl, hAdj⟩ := h'
      exact hAdj.ne rfl
    · intro e _ f _ a b he hf
      have he' := he.mono hNG
      have hf' := hf.mono hNG
      rw [Graph.ofSimpleGraph_isLink] at he' hf'
      exact he'.1.trans hf'.1.symm
  obtain ⟨D, C, hC⟩ := hn
  obtain ⟨T', N', D', Dn, K, hcomp', hN', hΩ', hclean, hDn, hK, hbd, hinner, hCo, hstrict, hTT'⟩ :=
    exists_clean_strict_exterior_with_core (d := 2 * w + s) hcomp hsimple D hC le_rfl
  have hcore' (i : Fin n) (hi : i ∉ J.leaves) : c i ∈ V(T'.G) \ N'.Ω₀.bar := by
    have hh := hcore i hi
    refine ⟨hTT'.vertexSet_mono hh.1, fun h => hh.2 ?_⟩
    have he : N.Ω₀.bar = V(T.G) ∩ V(N.G) := hcomp.2.2.1 ▸ hcomp.2.2.2
    exact he.symm ▸ ⟨hh.1, hN'.vertexSet_mono (N'.bar₀_subset h)⟩
  have hleaf' (i : Fin n) (hi : i ∈ J.leaves) : fixed i ∈ N'.Ω.bar := hΩ'.symm ▸ hleaf i hi
  have hcentres (i : Fin n) : c i ∈ N'.Ω.bar ∨ c i ∈ V(T'.G) \ N'.Ω₀.bar := by
    by_cases hi : i ∈ J.leaves
    · exact Or.inl ((hc.1 i hi).symm ▸ hleaf' i hi)
    · exact Or.inr (hcore' i hi)
  obtain ⟨c', F, he, hmin⟩ := exists_minimal_subdivision_paths (G := S.G)
    (a := J.a) (b := J.b) (⋃ j, E(Dn j)) (fun x => x = c) ⟨c, rfl, ⟨P⟩⟩
  subst c'
  obtain ⟨hinj, hshared⟩ := J.meet_in_core_after_sweep hcomp' hc F hleaf' hcore'
  have hAvoid := bounded_width_ordinary_template_returns hSG hcomp' hclean hDn K hK hbd hinner
    hstrict hCo hwidth F hcentres hshared (J.path_edges_disjoint hc F) (hmin c rfl)
  let f (j : Fin s) : Fin (2 * w + s) := ⟨2 * w + j.val, by have := j.isLt; omega⟩
  have hfi : Function.Injective f := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun x : Fin (2 * w + s) => x.val) h))
  let C' := Dn ∘ f
  have hC' : N'.IsNest D' C' := by
    obtain ⟨h, hd, W, hW, hWs, hm⟩ := hDn
    exact ⟨fun i => h (f i), fun _ _ h => hd (hfi.ne h), W ∘ f,
      fun i => hW (f i), fun i => hWs (f i), fun _ _ h => hm _ _ (Nat.add_le_add_left h _)⟩
  have hCi (j : Fin s) : Disjoint V(C' j) N'.Ω₀.bar := by
    refine disjoint_left.mpr fun z hz hz₀ => ?_
    have h := hinner (f j) (discBd_subset _ (hclean.vertexPt_mem_discBd hz₀))
    rw [interior_eq_discInt_plane (hK (f j))] at h
    exact h.2 (hbd (f j) ▸ vertexPt_mem_subgraphU D'.Γ hz (hC'.1 j).1)
  exact ⟨T', N', D', C', F, hcomp', hΩ', hclean, hC', fun j => hCo (f j), hCi,
    hcore', hinj, hshared, (fun j R hR => hAvoid R hR (f j) (by dsimp [f]; omega)), hN'⟩

end Paper2.ExtLinkages
