module

public import Paper2.Surfaces.ProjectiveAnnulus
public import Paper2.Surfaces.ProjectiveRootZones
public import Paper2.Surfaces.RootedNestedLinkage
import Paper2.Surfaces.KleinCircuitBoundary
import GraphMinor.GM11.Section4c

/-! Rooted clique linkage in the concentric zones of the projective core. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface GM09 GM09.PlanarNests GM11 GM14 Set SimpleGraph Topology

private theorem SimpleDrawing.circuit_two_vertices {s : SurfaceKind} [T2Space s.Space] {V : Type}
    {F : SimpleGraph V} (D : SimpleDrawing s F) {C : Drawing s.Space}
    (hC : C.IsSubdrawing D.drawing) (hc : C.IsCircuit) :
    2 ≤ C.V.ncard := by
  obtain ⟨f,hf⟩ := GM11.IsCircuit.E_nonempty hc
  let e := D.edge.symm ⟨f,hC.2 hf⟩
  have he : (D.edge e).val = f := congrArg Subtype.val (D.edge.apply_symm_apply _)
  obtain ⟨⟨x,y⟩,hxy⟩ := Sym2.mk_surjective e.val
  have hxy' : s(x,y) = e.val := hxy
  have hfxy : s(x,y) ∈ F.edgeSet := hxy'.symm ▸ e.property
  have hne := (show F.Adj x y from hfxy).ne
  have hmem (v : V) (hv : v ∈ e.val) : (D.vertex v).val ∈ C.V := by
    have hve := (D.incident v e).mpr hv
    rw [he] at hve
    exact ((hC.closure_inter_V hf).symm.subset ⟨hve,(D.vertex v).property⟩).2
  have hpair : ({(D.vertex x).val,(D.vertex y).val} : Set s.Space) ⊆ C.V :=
    pair_subset_iff.mpr ⟨hmem x (hxy ▸ Sym2.mem_mk_left x y),
      hmem y (hxy ▸ Sym2.mem_mk_right x y)⟩
  have hdiff : (D.vertex x).val ≠ (D.vertex y).val :=
    fun h => hne (D.vertex.injective (Subtype.ext h))
  simpa only [ncard_pair hdiff] using ncard_le_ncard hpair C.finite_V

private theorem SimpleDrawing.exists_labelled_walk {s : SurfaceKind} {V : Type}
    {F : SimpleGraph V} (D : SimpleDrawing s F) {a b : s.Space}
    (W : GraphWalk D.drawing.toGraph a b) (hW : W.IsSimple)
    (x y : V) (hx : (D.vertex x).val = a) (hy : (D.vertex y).val = b) :
    ∃ p : F.Walk x y, p.support.map (fun v => (D.vertex v).val) = W.support := by
  induction W generalizing x with
  | nil _ =>
    have hxy : x = y := D.vertex.injective (Subtype.ext (hx.trans hy.symm))
    subst y
    exact ⟨.nil, by simp [GraphWalk.support,hx]⟩
  | @cons a c b e hl W ih =>
    let v := D.vertex.symm ⟨c,hl.right_mem⟩
    have hv : (D.vertex v).val = c := congrArg Subtype.val (D.vertex.apply_symm_apply _)
    have hac : a ≠ c := fun h =>
      (List.nodup_cons.mp hW).1 (h.symm ▸ W.start_mem_support)
    have hlink : D.drawing.toGraph.IsLink e (D.vertex x).val (D.vertex v).val := by
      rw [hx,hv]
      exact hl
    have hAdj : F.Adj x v :=
      (subdrawing_edge_adj_or_eq D (show D.drawing.IsSubdrawing D.drawing from
        ⟨Subset.rfl,Subset.rfl⟩) hlink).resolve_left
          (fun h => hac (hx.symm.trans (h ▸ hv)))
    obtain ⟨p,hp⟩ := ih (List.nodup_cons.mp hW).2 v hv hy
    exact ⟨.cons hAdj p,by simp [GraphWalk.support,hx,hp]⟩

private theorem zone_of_subdisc {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {H : Drawing S} {d : Set S → Set S → ℕ}
    {lam : ℕ} {z B L : Set S} {C : Drawing S}
    (hB : IsClosedDisc B) (hC : C.IsCircuit) (hCs : C.IsSubdrawing H)
    (hBd : subBd B = C.U) (hz : z ⊆ interior B) (hBL : B ⊆ closure L)
    (hL : IsLambdaZoneAround H d lam z L) :
    IsLambdaZoneAround H d lam z (B \ subBd B) := by
  obtain ⟨hOpen,hClosure,hBoundary⟩ := GM14.IsClosedDisc.isOpenDisc_diff_subBd hS hB
  refine ⟨hL.z_mem,hOpen,?_,?_,hClosure.symm ▸ hB,?_,?_,hL.two_le_of_edge⟩
  · rwa [closed_sdiff_subBd_eq_interior hB.isCompact.isClosed]
  · rw [hBoundary,hBd]
    exact GM14.isOArc_of_isCircuit hC
  · rw [hBoundary,hBd]
    exact hCs.U_subset
  · rw [hClosure]
    exact fun x hx hSub => hL.dist_le x hx (hSub.trans hBL)

/-- Lemma 3.5 in the seventeen concentric zones, using the explicit
terminal-preserving rerouting input from Section 2. The sixth terminal
stays outside all five branch sets. -/
theorem rooted_five_in_linkage_zones (hAnnulus : AnnulusRerouting) :
    ∃ threshold : ℕ, ∀ {V : Type} {F : SimpleGraph V}
      (D : SimpleDrawing .projective F) {θ d₀ : ℕ}
      {T : Set (Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space) ×
        Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space))}
      {d : Set SurfaceKind.projective.Space → Set SurfaceKind.projective.Space → ℕ}
      {z : Set SurfaceKind.projective.Space},
      threshold + 5 * (d₀ + 115) + 8 ≤ θ → 5 ≤ d₀ →
      HasTangleMetric D.drawing θ T d →
      ∀ (C : Fin 17 → Drawing SurfaceKind.projective.Space)
        (Λ : Fin 17 → Set SurfaceKind.projective.Space),
      (∀ i, (C i).IsSubdrawing D.drawing ∧ (C i).IsCircuit ∧
        subBd (closure (Λ i)) = (C i).U ∧ closure (Λ i) \ subBd (closure (Λ i)) = Λ i ∧
        IsLambdaZoneAround D.drawing d (d₀ + 3 + 7 * i.val) z (Λ i) ∧
        ∀ x ∈ D.drawing.A, d z x ≤ d₀ + 7 * i.val → x ⊆ Λ i) →
      (∀ i j, i < j → closure (Λ i) ⊆ Λ j) →
      (Pairwise fun i j => Disjoint (C i).V (C j).V) →
      ∀ (Y : Set V), (∀ x ∈ Y, (D.vertex x).val ∈ Λ 0) →
      HasDisjointPaths (F.induce {x | (D.vertex x).val ∈ closure (Λ 16)})
        (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' {x | (D.vertex x).val ∈ (C 16).V}) 6 →
      ∃ (M : MinorModel (clique 5) F) (r : Fin 5 → V) (w : V), w ∈ Y ∧
        ∀ i, r i ∈ Y ∧ r i ∈ M.bag i ∧ w ∉ M.bag i := by
  obtain ⟨threshold,hNested⟩ := rooted_five_of_nested_linkage
  refine ⟨threshold,?_⟩
  intro V F D θ d₀ T d z hθ hd₀ hMetric C Λ hC hNest hDisj Y hY hPaths
  let S := SurfaceKind.projective.Space
  have : ConnectedSpace S := by
    change ConnectedSpace (Quotient (Relation.EqvGen.setoid projectiveSide))
    infer_instance
  have hS := ProjectiveCharts.projective_isClosedSurface
  let H := D.drawing
  let Δ : Fin 17 → Set S := fun i => closure (Λ i)
  have hZone i := (hC i).2.2.2.2.1
  have hDisc (i : Fin 17) : IsClosedDisc (Δ i) := (hZone i).isClosedDisc_closure
  have hBd (i : Fin 17) : frontier (Δ i) = (C i).U :=
    (subBd_eq_frontier _).symm.trans (hC i).2.2.1
  have hInt (i : Fin 17) : interior (Δ i) = Λ i :=
    (closed_sdiff_subBd_eq_interior isClosed_closure).symm.trans (hC i).2.2.2.1
  have hBdDisc (i : Fin 17) : discBd (Δ i) = (C i).U :=
    (GM14.IsClosedDisc.frontier_eq_discBd hS (hDisc i)).symm.trans (hBd i)
  let k (i : Fin 15) : Fin 17 := ⟨i.val + 1,by omega⟩
  let R (i : Fin 15) := C (k i)
  have hk (i : Fin 15) : k i < (16 : Fin 17) := by
    change i.val + 1 < 16
    omega
  have hRU (i : Fin 15) : (R i).U ⊆ Λ 16 :=
    (hBd (k i)).symm.subset.trans
      ((isClosed_closure.frontier_subset).trans (hNest (k i) 16 (hk i)))
  have hIns (i : Fin 15) : discIns (Δ 16) (R i) = Δ (k i) := by
    have h := discIns_spec (hDisc 16) (hC (k i)).2.1
      ((hRU i).trans subset_closure)
    exact (h.2 (Δ (k i)) ((hNest (k i) 16 (hk i)).trans subset_closure)
      (hDisc (k i)) (hBdDisc (k i))).symm
  have hR : IsDiscNest H (Δ 16) (R 0) (R 14) R := by
    refine ⟨fun i => ⟨(hC (k i)).1,(hC (k i)).2.1,(hRU i).trans subset_closure⟩,
      fun i j hij => hDisj (fun e => hij (Fin.ext (by
        have he := congrArg Fin.val e
        dsimp [k] at he
        omega))),?_,fun _ => ⟨rfl,rfl⟩⟩
    intro i j hij
    change discIns (Δ 16) (R i) ⊆ discIns (Δ 16) (R j)
    rw [hIns i,hIns j]
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact Subset.rfl
    · exact (hNest (k i) (k j) (show i.val + 1 < j.val + 1 from Nat.add_lt_add_right hij 1)).trans
        subset_closure
  have hRbd (i : Fin 15) : Disjoint (R i).U (discBd (Δ 16)) := by
    rw [← GM14.IsClosedDisc.frontier_eq_discBd hS (hDisc 16)]
    exact disjoint_left.mpr fun _ hp hb => hb.2 (hInt 16 ▸ hRU i hp)
  have hSmall : Δ 0 ⊆ Δ 16 := (hNest 0 16 (by decide)).trans subset_closure
  obtain ⟨Paths,hPathsDis⟩ := hPaths
  let start (i : Fin 6) : V := (Paths i).first.val
  let finish (i : Fin 6) : V := (Paths i).last.val
  let Q := {x : V | (D.vertex x).val ∈ Δ 16}
  let incl : F.induce Q →g F := ⟨Subtype.val,id⟩
  let p (i : Fin 6) : F.Walk (start i) (finish i) := (Paths i).walk.map incl
  let W (i : Fin 6) := D.drawn_walk (p i)
  let P (i : Fin 6) := walkDrawing H (W i)
  have hSupp (i : Fin 6) :
      (W i).support = (Paths i).walk.support.map (fun u => (D.vertex u.val).val) := by
    rw [D.drawn_walk_support,Walk.support_map,List.map_map]
    rfl
  have hXinj : Function.Injective (fun i => (D.vertex (start i)).val) := by
    intro i j he
    by_contra hij
    have hEq : (Paths i).first = (Paths j).first :=
      Subtype.ext (D.vertex.injective (Subtype.ext he))
    exact disjoint_left.mp (hPathsDis hij) (Paths i).walk.start_mem_support
      (hEq.symm ▸ (Paths j).walk.start_mem_support)
  let X : Fin 6 ↪ S := ⟨fun i => (D.vertex (start i)).val,hXinj⟩
  have hX (i : Fin 6) : X i ∈ interior (Δ 0) := (hInt 0).symm ▸ hY _ (Paths i).first_mem
  have hWP (i : Fin 6) : (W i).IsSimple := by
    change (W i).support.Nodup
    rw [hSupp]
    exact (((Paths i).walk.isPath_def).mp (Paths i).isPath).map
      (fun _ _ h => Subtype.ext (D.vertex.injective (Subtype.ext h)))
  have hPdis : Pairwise fun i j => Disjoint (P i).V (P j).V := by
    intro i j hij
    rw [walkDrawing_V,walkDrawing_V]
    refine disjoint_left.mpr fun x hi hj => ?_
    change x ∈ (W i).support at hi
    change x ∈ (W j).support at hj
    rw [hSupp] at hi hj
    obtain ⟨u,hu,huEq⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,hvEq⟩ := List.mem_map.mp hj
    have huv : u = v := Subtype.ext (D.vertex.injective (Subtype.ext (huEq.trans hvEq.symm)))
    exact disjoint_left.mp (hPathsDis hij) hu (huv.symm ▸ hv)
  obtain ⟨C',P',Y',hC',hDis',hMon,hP',hDisP',hInf⟩ :=
    reroute_annular_paths hAnnulus hS (hDisc 16) (hC 16).1 (hBd 16) R hR hRbd
      (fun i => D.circuit_two_vertices (hC (k i)).1 (hC (k i)).2.1)
      (by rw [hIns]; exact (hNest 0 (k 0) (by change 0 < 1; decide)).trans subset_closure)
      X hX (fun i => interior_mono hSmall (hX i)) P (fun i => (D.vertex (finish i)).val)
      (fun i => (Paths i).last_mem)
      (fun i => ⟨walkDrawing_isSubdrawing H _,walkDrawing_isPathBetween H (hWP i)⟩) hPdis
  let B (i : Fin 6) := discIns (Δ 16) (C' i)
  have hB (i : Fin 6) : B i ⊆ Δ 16 ∧ IsClosedDisc (B i) ∧ subBd (B i) = (C' i).U := by
    obtain ⟨hSub,hDisc',hBd'⟩ :=
      (discIns_spec (hDisc 16) (hC' i).2.1 ((hC' i).2.2.1.trans sdiff_subset)).1
    exact ⟨hSub,hDisc',(GM14.IsClosedDisc.subBd_eq_discBd hS hDisc').trans hBd'⟩
  have hStrict : B 0 ⊆ interior (Δ 16) := by
    rw [← closed_sdiff_subBd_eq_interior isClosed_closure]
    intro x hx
    refine ⟨(hB 0).1 hx,?_⟩
    intro hb
    have hb' := (subBd_eq_frontier _).subset hb
    have hxF : x ∈ frontier (B 0) :=
      ⟨subset_closure hx,fun hi => hb'.2 (interior_mono (hB 0).1 hi)⟩
    have hxC := ((subBd_eq_frontier _).symm.trans (hB 0).2.2).subset hxF
    exact ((hC' 0).2.2.1 hxC).2 ((GM14.IsClosedDisc.frontier_eq_discBd hS (hDisc 16)).subset hb')
  have hZone₀ : IsLambdaZoneAround H d (d₀+115) z (B 0 \ subBd (B 0)) :=
    zone_of_subdisc hS (hB 0).2.1 (hC' 0).2.1 (hC' 0).1 (hB 0).2.2
      (((hZone 0).z_subset.trans subset_closure).trans (hC' 0).2.2.2)
      (hB 0).1 (hZone 16)
  have hZone₁ : IsLambdaZoneAround H d (d₀+115) z (Δ 16 \ subBd (Δ 16)) :=
    (hC 16).2.2.2.1.symm ▸ hZone 16
  have hSplit (i : Fin 6) :
      ∃ v ∈ (C' 0).V, ∃ (L : GraphWalk H.toGraph (X i) v)
        (R : GraphWalk H.toGraph v (Y' i)),
      (L.append R).IsSimple ∧
      P' i = walkDrawing H (L.append R) ∧
      (walkDrawing H L).U \ {v} ⊆ interior (B 0) ∧
      Disjoint (walkDrawing H R).U (interior (B 0)) := by
    have hInf' := hInf i 0
    obtain ⟨a,b,J,_,hJV,_⟩ := hInf'
    have hJ : a ∈ (Drawing.inf H (C' 0) (P' i)).V := by rw [hJV]; exact J.start_mem_support
    rw [Drawing.inf_V (hC' 0).1 (hP' i).1] at hJ
    obtain ⟨v,hv,L,R,hLR,hEq,hMeet⟩ := first_rim_contact (hC' 0).1 (hP' i).1
      (hP' i).2.1 ⟨a,hJ.2,hJ.1⟩
    have hClosed := (hB 0).2.1.isCompact.isClosed
    have hFr : frontier (B 0) = (C' 0).U := (subBd_eq_frontier _).symm.trans (hB 0).2.2
    have hExt : frontier (interior (B 0))ᶜ = (C' 0).U := by
      rw [frontier_compl,← subBd_eq_frontier,← closed_sdiff_subBd_eq_interior hClosed,
        (GM14.IsClosedDisc.isOpenDisc_diff_subBd hS (hB 0).2.1).2.2,(hB 0).2.2]
    have hEnd : Y' i ∉ B 0 := fun he => ((hBd 16).symm.subset
      ((C 16).V_subset_U (hP' i).2.2)).2 (hStrict he)
    have hStart : X i ∈ interior (B 0) := (hC' 0).2.2.2 (interior_subset (hX i))
    refine ⟨v,hv,L,R,hLR,hEq,?_,?_⟩
    · exact (prefix_inside_rim L (GM09.isSimple_of_append hLR).1 hClosed hStart
        (hFr.symm ▸ hMeet)).1
    · exact suffix_outside_uncrossed_rim L R hLR (hC' 0).1 hClosed hFr hExt hv hEnd (hEq ▸ hInf i 0)
  choose v hv L R hLR hEq hLeadInside hTailOut using hSplit
  let gate (i : Fin 6) : V := D.vertex.symm ⟨v i,(hC' 0).1.1 (hv i)⟩
  have hGate (i : Fin 6) : (D.vertex (gate i)).val = v i :=
    congrArg Subtype.val (D.vertex.apply_symm_apply _)
  have hL (i : Fin 6) : (walkDrawing H (L i)).V ⊆ (P' i).V := by
    rw [hEq i,walkDrawing_V,walkDrawing_V]
    exact fun _ hx => (GraphWalk.mem_support_append (L i) (R i)).mpr (Or.inl hx)
  have hR' (i : Fin 6) : (walkDrawing H (R i)).V ⊆ (P' i).V := by
    rw [hEq i,walkDrawing_V,walkDrawing_V]
    exact fun _ hx => (GraphWalk.mem_support_append (L i) (R i)).mpr (Or.inr hx)
  let rim : Fin 6 ↪ V := ⟨gate,fun i j he => by
    by_contra hij
    have he' : v i = v j := (hGate i).symm.trans ((congrArg (fun x =>
      (D.vertex x).val) he).trans (hGate j))
    have ha := hL i (by rw [walkDrawing_V]; exact (L i).end_mem_support)
    have hb := hL j (by rw [walkDrawing_V]; exact (L j).end_mem_support)
    exact disjoint_left.mp (hDisP' hij) ha (he'.symm ▸ hb)⟩
  have hWalk (i : Fin 6) := D.exists_labelled_walk (L i) (GM09.isSimple_of_append (hLR i)).1
    (start i) (rim i) rfl (hGate i)
  choose lead hLead using hWalk
  have hLeadV (i : Fin 6) {x : V} (hx : x ∈ (lead i).support) :
      (D.vertex x).val ∈ (walkDrawing H (L i)).V := by
    rw [walkDrawing_V,← hLead i]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have hΔOpen : Δ 16 \ subBd (Δ 16) = interior (Δ 16) :=
    closed_sdiff_subBd_eq_interior isClosed_closure
  have hBOpen : B 0 \ subBd (B 0) = interior (B 0) :=
    closed_sdiff_subBd_eq_interior (hB 0).2.1.isCompact.isClosed
  let b (i : Fin 3) : Fin 6 := ⟨i.val + 1,by omega⟩
  obtain ⟨M,hM⟩ := hNested D hθ hMetric (hC' 0).2.1 (hC' 0).1 (hB 0).2.1 (hB 0).2.2
    (hC 16).2.1 (hC 16).1 (hDisc 16) (hC 16).2.2.1
    (hΔOpen.symm ▸ hStrict)
    hZone₀ hZone₁ (fun x hx hd => (hC 16).2.2.2.1.symm ▸ (hC 16).2.2.2.2.2 x hx (by omega))
    (C' ∘ b) (B ∘ b)
    (fun i => ⟨(hC' (b i)).2.1,(hC' (b i)).1,(hB (b i)).2.1,(hB (b i)).2.2,
      hMon (Fin.zero_le _),(hB (b i)).1⟩)
    (fun i j h => hDis' (fun e => h (Fin.ext (by
      have he := congrArg Fin.val e
      dsimp [b] at he
      omega)))) rim (fun i => walkDrawing H (R i)) Y'
    (fun i => ⟨(hGate i).symm ▸ walkDrawing_isPathBetween H (GM09.isSimple_of_append (hLR i)).2,
      walkDrawing_isSubdrawing H _,(hGate i).symm ▸ hv i,(hP' i).2.2,
      hBOpen.symm ▸ hTailOut i⟩)
    (fun i j h => (hDisP' h).mono (hR' i) (hR' j)) lead
    (fun i j h => disjoint_left.mpr fun x hi hj =>
      disjoint_left.mp (hDisP' h) (hL i (hLeadV i hi)) (hL j (hLeadV j hj)))
    (fun i x hx hne => hBOpen.symm ▸
      hLeadInside i ⟨(walkDrawing H (L i)).V_subset_U (hLeadV i hx),
        fun he => hne (D.vertex.injective (Subtype.ext (he.trans (hGate i).symm)))⟩)
    (hBOpen.symm ▸
      (hC' 0).2.2.2 (interior_subset (hX 5)))
  exact ⟨M,fun i => start i.castSucc,start 5,(Paths 5).first_mem,
    fun i => ⟨(Paths i.castSucc).first_mem,hM i⟩⟩

end Paper2.Surfaces
