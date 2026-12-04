module

public import Paper2.ExtTW2022.AnnulusPresentation
public import Paper2.ExtTW2022.ReturnDepth
public import Paper2.ExtTW2022.VortexArms
import GraphMinor.Compute.Bridge13
import GraphMinor.GM03.Section4a

public section

namespace Paper2.ExtTW2022

open Graph GraphMinor GraphMinor.GM09 Set SimpleGraph Surface Paper2.Surfaces

private theorem edges_toGraphWalk_eq {V : Type} {G : SimpleGraph V} {x y : V} (w : G.Walk x y) :
    w.toGraphWalk.edges = w.edges := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [SimpleGraph.Walk.toGraphWalk, GraphWalk.edges, ih]

private theorem edges_toSimpleGraphWalk_eq {V : Type} {G : SimpleGraph V} {x y : V}
    (w : GraphWalk (Graph.ofSimpleGraph G) x y) : w.toSimpleGraphWalk.edges = w.edges := by
  induction w with
  | nil _ => rfl
  | cons hl _ ih =>
    simp only [GraphWalk.toSimpleGraphWalk, Walk.edges_cons, GraphWalk.edges, ih, hl.1]

private theorem exists_walk_of_graph_path {V : Type} {G : SimpleGraph V}
    {P : Graph V (Sym2 V)} {x y : V} (hP : IsGraphPathWithEnds (Graph.ofSimpleGraph G) P x y) :
    ∃ w : G.Walk x y, w.IsPath ∧ twWalkVertices w = V(P) ∧ w.edgeSet = E(P) := by
  obtain ⟨hPG, p, hp, hPV, hPE⟩ := hP
  obtain ⟨q, hq, hqE⟩ := exists_walk_up_of_le hPG p
  have hSimple : q.IsSimple := by unfold GraphWalk.IsSimple; rwa [hq]
  refine ⟨q.toSimpleGraphWalk, q.isPath_toSimpleGraphWalk hSimple, ?_, ?_⟩
  · ext v
    change v ∈ q.toSimpleGraphWalk.support ↔ v ∈ V(P)
    rw [q.support_toSimpleGraphWalk, hq, hPV]
    rfl
  · ext e
    change e ∈ q.toSimpleGraphWalk.edges ↔ e ∈ E(P)
    rw [edges_toSimpleGraphWalk_eq, hqE, hPE]
    rfl

private theorem graph_path_of_walk {V : Type} {G : SimpleGraph V} {x y : V}
    {w : G.Walk x y} (h : w.IsPath) :
    ∃ P : Graph V (Sym2 V), IsGraphPathWithEnds (Graph.ofSimpleGraph G) P x y ∧
      V(P) = twWalkVertices w ∧ E(P) = w.edgeSet := by
  refine ⟨walkSubgraph w.toGraphWalk, isGraphPathWithEnds_walkSubgraph (Walk.isSimple_toGraphWalk h), ?_, ?_⟩
  · rw [vertexSet_walkSubgraph, w.support_toGraphWalk]
    rfl
  · rw [edgeSet_walkSubgraph, edges_toGraphWalk_eq]
    rfl

private theorem graph_path_le_of_sets {V E : Type} {G P Q : Graph V E} (hPG : P ≤ G) (hQG : Q ≤ G)
    (hV : V(P) ⊆ V(Q)) (hE : E(P) ⊆ E(Q)) : P ≤ Q := by
  exact (Compatible.of_le_le hPG hQG).le_iff.mpr ⟨hV, hE⟩

/-- A simultaneous minimum linkage with prescribed crossed ends has
middle sections avoiding all sufficiently late rings. The excess depth
in this bound depends on the number of crosses. The rerouting retains
the entire packing and all its original endpoint pairs. -/
theorem exists_cross_linkage_with_middle_sections_clear_of_rings (t : ℕ) :
    ∃ d : ℕ, ∀ {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
      {G : SimpleGraph V} {Ω : CyclicPerm V} (_hS : IsClosedSurface S)
      (R : TWCylindricalRendition (S := S) G Ω) (_hClean : HasCleanCells R)
      {n s : ℕ} (N : R.Nest n) (_hn : 2 ≤ n) (pick : Fin s → Fin n)
      (_hFirst : ∀ i, 0 < (pick i).val) (_hLast : ∀ i, (pick i).val + 1 < n)
      (_hGap : ∀ ⦃i j⦄, i < j → (pick i).val + 2 ≤ (pick j).val)
      (K : TWLinkage G Ω.bar Ω.bar (t + t))
      (_hCross : ∀ i, Ω.Crosses (K.first (Fin.castAdd t i)) (K.last (Fin.castAdd t i))
        (K.first (Fin.natAdd t i)) (K.last (Fin.natAdd t i))),
      ∃ F : TWLinkage G Ω.bar Ω.bar (t + t), (F.first = K.first ∧ F.last = K.last) ∧
      ∃ P : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) ((t + t) + (t + t)),
        (∀ i, P.first (Fin.castAdd (t + t) i) = F.first i ∧
          P.first (Fin.natAdd (t + t) i) = F.last i) ∧
        (∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ R.vortex) ∧
        (∀ i j, (twWalkVertices (P.path i) ∩ (N.cycle j).vertices).Nonempty) ∧
        ∃ M : TWLinkage G (R.rendition.dec.boundary R.vortex)
            (R.rendition.dec.boundary R.vortex) (t + t),
          (∀ i, M.first i = P.last (Fin.castAdd (t + t) i) ∧
            M.last i = P.last (Fin.natAdd (t + t) i)) ∧
          (∀ i j, twWalkVertices (M.path i) ∩ twWalkVertices (P.path j) ⊆ {M.first i, M.last i}) ∧
          ∀ i (j : Fin s), d ≤ j.val → Disjoint (twWalkVertices (M.path i)) (N.cycle (pick j)).vertices := by
  obtain ⟨w, hWidth⟩ := exists_bounded_width_comparison_paths (t + t)
  refine ⟨4 * (w + 1), ?_⟩
  intro S V _ _ _ G Ω hS R hClean n s N hn pick hFirst hLast hGap K hCross
  classical
  obtain ⟨A⟩ := exists_presented_cylindrical_exterior hS R hClean (vortex_strictly_inside_of_two_cycles hS N hn)
  obtain ⟨C, D, hC, hCV, _, hCD, hInner, hOuter, hNest, _, _⟩ :=
    A.exists_presented_nest_of_spaced_cycles hS hClean N pick hFirst hLast hGap
  have hOuterBar : A.annulus.Ω.bar = Ω.bar := congrArg CyclicPerm.bar A.composition.2.1
  choose K' hK' hK'V _hK'E using fun i => graph_path_of_walk (K.isPath i)
  have hExists : ∃ F : Fin (t + t) → Graph V (Sym2 V),
      (∀ i, IsGraphPathWithEnds (renditionSociety G Ω).G (F i) (K.first i) (K.last i)) ∧
      Pairwise (fun i j => Disjoint V(F i) V(F j)) := by
    refine ⟨K', hK', fun i j h => ?_⟩
    change Disjoint V(K' i) V(K' j)
    rw [hK'V, hK'V]
    exact K.disjoint h
  obtain ⟨L, hL, hLD, hMin, hStep⟩ := exists_linkage_with_nested_returns A.composition A.clean hC
    K.first K.last (fun i => hOuterBar.symm ▸ K.first_mem i)
    (fun i => hOuterBar.symm ▸ K.last_mem i) hExists
  choose p hp hpV hpE using fun i => exists_walk_of_graph_path (hL i)
  let F : TWLinkage G Ω.bar Ω.bar (t + t) := {
    first := K.first
    last := K.last
    path := p
    isPath := hp
    first_mem := K.first_mem
    last_mem := K.last_mem
    disjoint := by
      intro i j h
      rw [hpV, hpV]
      exact hLD h }
  have hPairNe (i : Fin t) : Fin.castAdd t i ≠ Fin.natAdd t i := by
    rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
    exact fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have hUses i : ∃ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∈ (F.path i).edges := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    rcases x with i | i
    · exact (cross_walks_use_vortex hClean _ _ (F.disjoint (hPairNe i)) (hCross i)).1
    · exact (cross_walks_use_vortex hClean _ _ (F.disjoint (hPairNe i)) (hCross i)).2
  obtain ⟨P, hStarts, hOut, hMeet, M, hEnds, hPM, hMEdge, hUnion⟩ :=
    exists_vortex_arms_of_rim_linkage hS R N hn F hUses
  have hRingHit (i : Fin (t + t)) (j : Fin s) : (twWalkVertices (F.path i) ∩ (N.cycle (pick j)).vertices).Nonempty := by
    obtain ⟨e, he, hep⟩ := hUses i
    exact rim_walk_using_vortex_meets_nest hS N _ (F.first_mem i) he hep (pick j)
  -- For an empty packing the retained linkage is empty and needs no width bound.
  refine ⟨F, ⟨rfl, rfl⟩, P, hStarts, hOut, hMeet, M, hEnds, hPM, ?_⟩
  by_cases ht : 0 < t
  swap
  · intro i
    have := i.isLt
    omega
  let U := (renditionSociety G Ω).G
  have hRingMeet (j : Fin s) : ∃ i k, i ≠ k ∧ (V(C j) ∩ V(L i)).Nonempty ∧
      (V(C j) ∩ V(L k)).Nonempty := by
    let i : Fin t := ⟨0, ht⟩
    refine ⟨Fin.castAdd t i, Fin.natAdd t i, hPairNe i, ?_, ?_⟩
    · rw [hCV, ← hpV]
      exact (hRingHit (Fin.castAdd t i) j).mono (fun _ h => ⟨h.2, h.1⟩)
    · rw [hCV, ← hpV]
      exact (hRingHit (Fin.natAdd t i) j).mono (fun _ h => ⟨h.2, h.1⟩)
  have hCircuit (j : Fin s) : IsGraphCircuit U (C j) :=
    ⟨(hC.1 j).1.trans A.composition.1.1.2.1, (hC.1 j).2⟩
  obtain ⟨x, y, B, _, hB, hBV, hWidthH⟩ := hWidth L C hL hCircuit hLD hC.2.1 hRingMeet hMin
  have hLG : graphFamilyUnion U L ≤ U := subgraphSUnion_le (by rintro _ ⟨i, rfl⟩; exact (hL i).le)
  have hBG : graphFamilyUnion U B ≤ U := subgraphSUnion_le (by rintro _ ⟨i, rfl⟩; exact (hB i).le)
  let H := subgraphUnion U (graphFamilyUnion U L) (graphFamilyUnion U B)
  have hLSub (i) : L i ≤ H := (le_subgraphSUnion (by rintro _ ⟨j, rfl⟩; exact (hL j).le)
    (mem_range_self i)).trans (le_subgraphUnion_left hLG hBG)
  have hBSub (i) : B i ≤ H := (le_subgraphSUnion (by rintro _ ⟨j, rfl⟩; exact (hB j).le)
    (mem_range_self i)).trans (le_subgraphUnion_right hLG hBG)
  let ok (Q : InnerReturn A.presentation) : Prop := ∃ i, Q.graph ≤ L i
  have hNested : ∀ (Q : InnerReturn A.presentation), ok Q → ∀ (j : Fin s) {v : V},
      v ∈ V(Q.graph) → vertexPt A.presentation.Γ v ∉ D j →
      ∃ T : InnerReturn A.presentation, ok T ∧ (V(T.graph) ∩ V(C j)).Nonempty ∧
        T.pocket ⊆ Q.pocket ∧ T.pocket \ A.presentation.Δ₀ ⊆ interior Q.pocket := by
    rintro Q ⟨i, hi⟩ j v hv hvOut
    obtain ⟨k, _, T, a, b, hTL, hTMeet, hT, hNe, ha, hb, hIn, L', U', V', hEar, hp, hp'⟩ :=
      hStep i j Q.path hi hv hvOut (hCD j).1 (hCD j).2 (hInner j) (hOuter j) Q.pocket_inside Q.ear
    exact ⟨⟨T, a, b, hT, hNe, ha, hb, hIn, L', U', V', hEar, hp.trans Q.pocket_inside⟩,
      ⟨k, hTL⟩, hTMeet, hp, hp'⟩
  have hRings (j : Fin s) : ∃ T ≤ H, GraphConnected T ∧ V(T) = V(C j) := by
    refine ⟨B j, hBSub j, ?_, hBV j⟩
    obtain ⟨_, W, _, hWV, hWE⟩ := hB j
    have heq : walkSubgraph W = B j :=
      (Compatible.of_le_le (walkSubgraph_le W) le_rfl).ext
        ((vertexSet_walkSubgraph W).trans hWV.symm) ((edgeSet_walkSubgraph W).trans hWE.symm)
    exact heq ▸ GM03.graphConnected_walkSubgraph W
  have hDeep := bounded_width_returns_of_nested_extensions A.clean hC D (fun j => (hCD j).1)
    (fun j => (hCD j).2) hInner hNest hWidthH ok
    (fun _ ⟨i, hi⟩ => hi.trans (hLSub i)) hRings hNested
  intro i j hj
  obtain ⟨M', hM', hM'V, hM'E⟩ := graph_path_of_walk (M.isPath i)
  have hMSub : M' ≤ L i := graph_path_le_of_sets hM'.le (hL i).le
    (fun v hv => hpV i ▸ hUnion i ▸ Or.inl (hM'V ▸ hv))
    (fun e he => hpE i ▸ hMEdge i (hM'E ▸ he))
  have hOff : Disjoint V(C j) A.annulus.Ω₀.bar := by
    refine Set.disjoint_left.mpr fun v hv hvB => ?_
    have hV := hInner j (isClosedDisc_Δ₀_and_mem_of_mem_bar₀ A.presentation hvB).2
    rw [interior_eq_discInt_plane (hCD j).1, vertexEquiv_eq_vertexPt] at hV
    exact hV.2 ((hCD j).2.symm ▸ vertexPt_mem_subgraphU A.presentation.Γ hv (hC.1 j).1)
  have hResult := middle_path_avoids_retained_ring A.composition A.clean (hC.1 j).1 hOff
    (fun T => hDeep T.toInnerReturn ⟨T.index, T.sub⟩ j hj) hM' hMSub
    (A.innerRim.symm ▸ M.first_mem i) (A.innerRim.symm ▸ M.last_mem i)
  rwa [hM'V, hCV] at hResult

end Paper2.ExtTW2022
