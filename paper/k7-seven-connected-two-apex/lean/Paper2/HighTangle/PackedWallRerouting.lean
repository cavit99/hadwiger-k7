module

public import Paper2.HighTangle.AnnulusComplement
public import Paper2.HighTangle.FanAnnulusRegistration
public import Paper2.HighTangle.CleanWallFanPacking
public import Paper2.HighTangle.PlaneSphereDrawing

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 SimpleGraph Set Surface GM09.PlanarNests

/-- Passing a walk along a label map that preserves the drawing gives the
same subdrawing, with every original edge and vertex retained. -/
theorem SurfaceGraphDrawing.walkDrawing_map_eq {S U V : Type} [TopologicalSpace S] [T2Space S]
    {F : SimpleGraph U} {G : SimpleGraph V} (D : SurfaceGraphDrawing S F) (E : SurfaceGraphDrawing S G)
    (f : F →g G) (hPt : ∀ a, E.vertexPoint (f a) = D.vertexPoint a)
    (hEdge : ∀ a b, ∀ e : F.Adj a b, (E.edge ⟨s(f a, f b), f.map_adj e⟩).val = (D.edge ⟨s(a, b), e⟩).val)
    {a b : U} (P : F.Walk a b) :
    GM11.walkDrawing E.drawing (E.walk (P.map f)) = GM11.walkDrawing D.drawing (D.walk P) := by
  classical
  apply Drawing.ext_of_V_E
  · rw [GM11.walkDrawing_V, GM11.walkDrawing_V, D.walk_support, E.walk_support, Walk.support_map,
      List.map_map, show E.vertexPoint ∘ f = D.vertexPoint from funext hPt]
  · rw [GM11.walkDrawing_E, GM11.walkDrawing_E, D.walk_edges, E.walk_edges, Walk.edges_map, List.map_map]
    have hL : List.map (E.edgePoint ∘ Sym2.map f) P.edges = List.map D.edgePoint P.edges := by
      apply List.map_congr_left
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have h := F.mem_edgeSet.1 (P.edges_subset_edgeSet he)
        change E.edgePoint s(f x, f y) = D.edgePoint s(x, y)
        simpa only [SurfaceGraphDrawing.edgePoint, dite_eq_left (F.mem_edgeSet.2 h),
          dite_eq_left (G.mem_edgeSet.2 (f.map_adj h))] using hEdge x y h
    rw [hL]

attribute [local instance] wallVertexOrder

variable {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

/-- The working rims of the planted system are literal circuits in the
component used for the fan packing. -/
theorem SphericalCut.CleanWallSystem.draw_working_rings
    {cut : SphericalCut T A₀ a₁ u₁ b₁ h} {b rings guards width : ℕ}
    {C : TrackedClearing cut.coreDrawing.drawing cut.designated b} (S : cut.CleanWallSystem C rings guards width)
    {W : Set (Fin n)} (inc : W ⊆ cut.vertices) (hCore : cut.coreVertices ⊆ W)
    (D : SurfaceGraphDrawing SphereSpace (G.induce W))
    (hPt : ∀ a : W, D.vertexPoint a = cut.drawing.vertexPoint ⟨a.val, inc a.2⟩)
    (hEdge : ∀ a b : W, ∀ e : (G.induce W).Adj a b,
      (D.edge ⟨s(a, b), e⟩).val = (cut.drawing.edge ⟨s(⟨a.val, inc a.2⟩, ⟨b.val, inc b.2⟩), e⟩).val) :
    ∃ (R : Fin (rings + 1) → Drawing SphereSpace)
      (v : Fin (rings + 1) → W) (P : ∀ j, (G.induce W).Walk (v j) (v j)),
      ∀ j, (R j).IsSubdrawing D.drawing ∧ (R j).IsCircuit ∧ (P j).IsCycle ∧
        (R j).V = D.vertexPoint '' walkVertices (P j) ∧ 2 ≤ (R j).V.ncard ∧
        frontier (S.workingDisc j).disc = (R j).U := by
  classical
  let I := cut.coreDrawing.restrictDrawing C.subdrawing
  let f : (cut.coreDrawing.restrictGraph C.drawing) →g (G.induce W) :=
    ⟨fun x => ⟨x.val.val, hCore x.val.2⟩, fun e => cut.core_literal e.1⟩
  have hf : Function.Injective f := fun _ _ eq =>
    Subtype.ext (Subtype.ext (congrArg (fun x : W => x.val) eq))
  let B (j) := S.subdivision.liftWalk (S.workingDisc j).circuit
  let P (j) := (B j).map f
  have hP (j) : (P j).IsCycle := (S.subdivision.liftWalk_isCycle (S.workingDisc j).isCycle).map hf
  have hVp (a : cut.coreDrawing.SurvivingVertices C.drawing) : D.vertexPoint (f a) = I.vertexPoint a := by
    exact (hPt (f a)).trans (cut.same_vertex a.val)
  have hEp (a b : cut.coreDrawing.SurvivingVertices C.drawing) (e : (cut.coreDrawing.restrictGraph C.drawing).Adj a b) :
      (D.edge ⟨s(f a, f b), f.map_adj e⟩).val = (I.edge ⟨s(a, b), e⟩).val := by
    exact (hEdge (f a) (f b) (f.map_adj e)).trans (cut.same_edge a.val b.val e.1)
  have same (j) := I.walkDrawing_map_eq D f hVp hEp (B j)
  have hR (j) := D.circuit_subdrawing (hP j)
  choose R hRD hRC hRV hRE using hR
  refine ⟨R, fun j => f (S.subdivision.vertex (S.workingDisc j).anchor), P, fun j =>
    ⟨hRD j, hRC j, hP j, hRV j, ?_, ?_⟩⟩
  · have hCycle := (hP j).three_le_length
    have hOne := cycle_vertex_inj (hP j) (i := 0) (j := 1) (by omega) (by omega)
    let X := ({(P j).getVert 0, (P j).getVert 1} : Set W)
    have hs : D.vertexPoint '' X ⊆ (R j).V := by
      rw [hRV j]
      apply image_mono
      rintro _ (h | h)
      · exact h.symm ▸ (P j).getVert_mem_support 0
      · exact h.symm ▸ (P j).getVert_mem_support 1
    have hc : (D.vertexPoint '' X).ncard = 2 := by
      rw [ncard_image_of_injective _ D.vertexPoint_injective, ncard_pair (fun h => Nat.zero_ne_one (hOne h))]
    exact hc ▸ ncard_le_ncard hs ((hRV j).symm ▸ (Set.toFinite (walkVertices (P j))).image D.vertexPoint)
  · have hr : R j = GM11.walkDrawing D.drawing (D.walk (P j)) := by
      apply Drawing.ext_of_V_E
      · rw [hRV, GM11.walkDrawing_V, D.walk_support]
        ext z
        exact List.mem_map.symm
      · rw [hRE, GM11.walkDrawing_E, D.walk_edges]
        ext e
        exact List.mem_map.symm
    rw [hr, same j]
    exact (S.workingDisc j).frontier_eq

/-- Use the annulus between the protected wall core and the outer
buffers to reroute literal tails on their original component. -/
theorem SphericalCut.CleanWallSystem.reroute_working_tails [ConnectedSpace SphereSpace]
    (dkw : DKW2012_5_1) {cut : SphericalCut T A₀ a₁ u₁ b₁ h} {b t guards width : ℕ} (ht : 0 < t)
    {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
    (S : cut.CleanWallSystem C (20 + (t + 5)) guards width)
    {W : Set (Fin n)} (inc : W ⊆ cut.vertices) (hCore : cut.coreVertices ⊆ W)
    (D : SurfaceGraphDrawing SphereSpace (G.induce W))
    (hPt : ∀ a : W, D.vertexPoint a = cut.drawing.vertexPoint ⟨a.val, inc a.2⟩)
    (hEdge : ∀ a b : W, ∀ e : (G.induce W).Adj a b,
      (D.edge ⟨s(a, b), e⟩).val = (cut.drawing.edge ⟨s(⟨a.val, inc a.2⟩, ⟨b.val, inc b.2⟩), e⟩).val)
    (a : Fin t ↪ W) (b : Fin t → W) (P : ∀ i, (G.induce W).Walk (a i) (b i))
    (hP : ∀ i, (P i).IsPath) (hApart : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (ha : ∀ i, D.vertexPoint (a i) ∉ (S.workingDisc ⟨20, by omega⟩).disc)
    (hb : ∀ i, D.vertexPoint (b i) ∈ interior (S.workingDisc (Fin.last (20 + (t + 5)))).disc) :
    let Δ := (interior (S.workingDisc (Fin.last (20 + (t + 5)))).disc)ᶜ
    ∃ (C : Fin 2 → Drawing SphereSpace) (Q : Fin t → Drawing SphereSpace) (Y' : Fin t ↪ SphereSpace),
      (∀ j, (C j).IsSubdrawing D.drawing ∧ (C j).IsCircuit ∧ (C j).U ⊆ Δ \ discBd Δ ∧
        ((S.workingDisc ⟨20, by omega⟩).disc)ᶜ ⊆ interior (GM14.discIns Δ (C j))) ∧
      (Pairwise fun i j => Disjoint (C i).V (C j).V) ∧
      Monotone (fun j => GM14.discIns Δ (C j)) ∧
      range Y' ⊆ discBd Δ ∧
      (∀ i, (Q i).IsSubdrawing D.drawing ∧ (Q i).IsPathBetween (D.vertexPoint (a i)) (Y' i)) ∧
      (Pairwise fun i j => Disjoint (Q i).V (Q j).V) ∧
      (∀ i j, IsDrawingPath (Drawing.inf D.drawing (C j) (Q i))) ∧
      (∀ i, (Q i).U ⊆ (⋃ j : Fin (t + 2 + 3), frontier (S.workingDisc ⟨20 + j.val, by omega⟩).disc) ∪
        ⋃ j, (GM11.walkDrawing D.drawing (D.walk (P j))).U) := by
  classical
  obtain ⟨R, _, _, hR⟩ := S.draw_working_rings inc hCore D hPt hEdge
  let last := Fin.last (20 + (t + 5))
  let Y := (S.workingDisc last).disc
  let Δ := (interior Y)ᶜ
  let k (j : Fin (t + 2 + 3)) : Fin (20 + (t + 5) + 1) := ⟨20 + j.val, by omega⟩
  let A (j : Fin (t + 2 + 3)) := (S.workingDisc (k j)).disc
  let B := R ∘ k
  have hnested (i j : Fin (t + 2 + 3)) (hij : i < j) : A j ⊆ interior (A i) :=
    S.ordered (show k i < k j from Nat.add_lt_add_left hij _)
  have hYin (i : Fin (t + 2 + 3)) : Y ⊆ interior (A i) := by
    apply S.ordered
    change 20 + i.val < 20 + (t + 5)
    omega
  have hCircuit (j) := (hR (k j)).2.1
  have hSub (j) := (hR (k j)).1
  have hFront (j) : frontier (A j) = (B j).U := (hR (k j)).2.2.2.2.2
  obtain ⟨hΔ, hNest, hRbd, hOutside⟩ := exterior_nest_for_working_circles sphereSpace_isClosedSurface
    sphereSpace_isSphere (by omega : 0 < t + 2 + 3) (S.workingDisc last).isClosedDisc A B
    (fun j => (S.workingDisc (k j)).isClosedDisc) (fun j => ⟨hSub j, hCircuit j⟩) hFront hnested hYin
  obtain ⟨_, hbd⟩ := sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere
    (S.workingDisc last).isClosedDisc
  have hZ : discBd Δ = (R last).U := hbd.trans
    ((GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface (S.workingDisc last).isClosedDisc).symm.trans
      (hR last).2.2.2.2.2)
  let PN (i) := GM11.walkDrawing D.drawing (D.walk (P i))
  have hVp (i) : (PN i).V = D.vertexPoint '' walkVertices (P i) := by
    rw [GM11.walkDrawing_V, D.walk_support]
    ext z
    exact List.mem_map
  have hPn (i) : (PN i).IsPathBetween (D.vertexPoint (a i)) (D.vertexPoint (b i)) := by
    apply GM11.walkDrawing_isPathBetween
    rw [GraphWalk.IsSimple, D.walk_support]
    exact List.Nodup.map D.vertexPoint_injective (hP i).support_nodup
  let x : Fin t ↪ SphereSpace := a.trans ⟨D.vertexPoint, D.vertexPoint_injective⟩
  have hPNapart : Pairwise fun i j => Disjoint (PN i).V (PN j).V := by
    intro i j hij
    rw [hVp, hVp]
    exact Set.disjoint_image_of_injective D.vertexPoint_injective (hApart hij)
  obtain ⟨K, Q, Z, hK, hKd, hKn, hZRange, hQ, hQd, hContacts, hTrace⟩ := reroute_tails_into_working_annulus
    dkw sphereSpace_isClosedSurface hΔ (hR last).1 hZ ht B hNest hRbd
    (fun j => (hR (k j)).2.2.2.2.1) x (D.vertexPoint ∘ b) PN
    (fun i => (hOutside 0).2 (ha i)) (fun i hi => hi (hb i))
    (fun i => ⟨GM11.walkDrawing_isSubdrawing .., hPn i⟩) hPNapart
  refine ⟨K, Q, Z, fun j => ⟨(hK j).1, (hK j).2.1, (hK j).2.2.1,
    (hOutside 0).2.trans (interior_subset.trans (hK j).2.2.2)⟩, hKd, hKn,
    hZ.symm ▸ hZRange.trans (R last).V_subset_U, hQ, hQd, hContacts, fun i => ?_⟩
  exact (hTrace i).trans (union_subset_union (iUnion_mono fun j => (hFront j).symm.subset) Subset.rfl)

/-- Read both working rims and the private annular rails in the same
literal graph, recording their full contact paths and crossing order. -/
theorem SurfaceGraphDrawing.register_working_rims {V : Type} {F : SimpleGraph V}
    (d : SurfaceGraphDrawing SphereSpace F) {Δ : Set SphereSpace} (hΔ : IsClosedDisc Δ)
    (C : Fin 2 → Drawing SphereSpace)
    (hC : ∀ j, (C j).IsSubdrawing d.drawing ∧ (C j).IsCircuit ∧ (C j).U ⊆ Δ \ discBd Δ)
    (hDis : Disjoint (C 0).V (C 1).V) (hNest : GM14.discIns Δ (C 0) ⊆ GM14.discIns Δ (C 1))
    {ι : Type} (a : ι → V) (Y : ι → SphereSpace) (Q : ι → Drawing SphereSpace)
    (hQ : ∀ i, (Q i).IsSubdrawing d.drawing ∧ (Q i).IsPathBetween (d.vertexPoint (a i)) (Y i))
    (hQD : Pairwise fun i j => Disjoint (Q i).V (Q j).V)
    (hStart : ∀ i, d.vertexPoint (a i) ∈ interior (GM14.discIns Δ (C 0)))
    (hFinish : ∀ i, Y i ∈ discBd Δ)
    (hContacts : ∀ i j, IsDrawingPath (Drawing.inf d.drawing (C j) (Q i))) :
    ∃ (x y : V) (L : F.Walk x x) (R : F.Walk y y) (b : ι → V) (P : ∀ i, F.Walk (a i) (b i))
      (W : ∀ i, AnnularArm (P i) L R),
      L.IsCycle ∧ R.IsCycle ∧ (C 0).V = d.vertexPoint '' walkVertices L ∧
      (C 1).V = d.vertexPoint '' walkVertices R ∧
      (C 0).E = d.edgePoint '' {e | e ∈ L.edges} ∧ (C 1).E = d.edgePoint '' {e | e ∈ R.edges} ∧
      GM14.discIns Δ (C 0) ⊆ interior (GM14.discIns Δ (C 1)) ∧
      (∀ i, d.vertexPoint (b i) = Y i ∧ (P i).IsPath ∧ (Q i).V = d.vertexPoint '' walkVertices (P i)) ∧
      (Pairwise fun k l : ι × Bool => Disjoint (walkVertices ((W k.1).contact k.2))
        (walkVertices ((W l.1).contact l.2))) ∧
      (∀ i, d.vertexPoint '' walkInterior (W i).rail ⊆ interior (GM14.discIns Δ (C 1)) \ GM14.discIns Δ (C 0)) ∧
      ∀ i k j l,
        PairsCrossOn (C 0).U (d.vertexPoint (W i).left) (d.vertexPoint (W k).left)
          (d.vertexPoint (W j).left) (d.vertexPoint (W l).left) ↔
        PairsCrossOn (C 1).U (d.vertexPoint (W i).right) (d.vertexPoint (W k).right)
          (d.vertexPoint (W j).right) (d.vertexPoint (W l).right) := by
  let A := GM14.discIns Δ (C 0)
  let B := GM14.discIns Δ (C 1)
  have hInner := (GM14.discIns_spec hΔ (hC 0).2.1 ((hC 0).2.2.trans sdiff_subset)).1
  have hOuter := (GM14.discIns_spec hΔ (hC 1).2.1 ((hC 1).2.2.trans sdiff_subset)).1
  have hABU : Disjoint (C 0).U (C 1).U := by
    rwa [Set.disjoint_iff_inter_eq_empty, GM14.U_inter_of_disjoint (hC 0).1 (hC 1).1
      (disjoint_E_of_disjoint_V (hC 0).1 (hC 1).1 hDis), ← Set.disjoint_iff_inter_eq_empty]
  have hFront (a : Set SphereSpace) (ha : IsClosedDisc a) :=
    GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface ha
  have hAB : A ⊆ interior B := by
    intro p hp
    by_contra hn
    have hBdy : p ∈ frontier B := ⟨subset_closure (hNest hp), hn⟩
    have hAdy : p ∈ frontier A := ⟨subset_closure hp, fun ha => hn (interior_mono hNest ha)⟩
    exact Set.disjoint_left.1 hABU ((hFront _ hInner.2.1).trans hInner.2.2 ▸ hAdy)
      ((hFront _ hOuter.2.1).trans hOuter.2.2 ▸ hBdy)
  have hBΔ : B ⊆ interior Δ := by
    intro p hp
    by_contra hn
    have hOut : p ∈ frontier Δ := ⟨subset_closure (hOuter.1 hp), hn⟩
    have hBdy : p ∈ frontier B := ⟨subset_closure hp, fun hb => hn (interior_mono hOuter.1 hb)⟩
    exact ((hC 1).2.2 ((hFront _ hOuter.2.1).trans hOuter.2.2 ▸ hBdy)).2 (hFront Δ hΔ ▸ hOut)
  have hbOut (i) : Y i ∉ B := fun hy => ((hFront Δ hΔ).symm ▸ hFinish i : Y i ∈ frontier Δ).2 (hBΔ hy)
  let b (i) := d.vertex.symm ⟨Y i, (hQ i).1.1 (path_start_mem (Drawing.IsPathBetween.symm (hQ i).2))⟩
  have hPos (i) : d.vertexPoint (b i) = Y i := congrArg Subtype.val (d.vertex.apply_symm_apply _)
  have labels (i) := d.path_of_subdrawing_with_edges (hQ i).1 (a := a i) (b := b i) (by
    rw [hPos]
    exact (hQ i).2)
  choose P hP hPV hPE using labels
  obtain ⟨x, L, hL, hLV, hLE⟩ := d.cycle_of_subdrawing (hC 0).1 (hC 0).2.1
  obtain ⟨y, R, hR, hRV, hRE⟩ := d.cycle_of_subdrawing (hC 1).1 (hC 1).2.1
  have touch (i j) : IsDrawingPath (Drawing.inf d.drawing (Q i) (C j)) := by
    rw [Drawing.inf_comm (hQ i).1 (hC j).1]
    exact hContacts i j
  obtain ⟨W, hApart, hIn, hOrder⟩ := labelled_annular_arms d sphereSpace_isClosedSurface sphereSpace_isSphere
    hInner.2.1 hOuter.2.1 hAB (hC 0).1 (hC 1).1 hInner.2.2 hOuter.2.2 L R hLV hRV hLE hRE a b P Q
    (fun i => ⟨(hQ i).1, by rw [hPos]; exact (hQ i).2⟩) hPV hPE hQD hStart
    (fun i => by rw [hPos]; exact hbOut i) (fun i => touch i 0) (fun i => touch i 1)
  exact ⟨x, y, L, R, b, P, W, hL, hR, hLV, hRV, hLE, hRE, hAB,
    fun i => ⟨hPos i, hP i, hPV i⟩, hApart, hIn, hOrder⟩

/-- Stop a rerouted arm at its first working-rim vertex and keep the
original prefix labels. Its last vertex and the proper rail's first
vertex lie in the same recorded contact path. -/
theorem AnnularArm.first_prefix {V : Type} {F : SimpleGraph V}
    (d : SurfaceGraphDrawing SphereSpace F) {a b c e : V} {P : F.Walk a b} {C : F.Walk c c} {D : F.Walk e e}
    (R : AnnularArm P C D) {PN CN : Drawing SphereSpace} (hPN : PN.IsSubdrawing d.drawing)
    (hCN : CN.IsSubdrawing d.drawing) (hPath : PN.IsPathBetween (d.vertexPoint a) (d.vertexPoint b))
    (hPV : PN.V = d.vertexPoint '' walkVertices P) (hCV : CN.V = d.vertexPoint '' walkVertices C)
    {A : Set SphereSpace} (hA : IsClosed A) (hbd : frontier A = CN.U)
    (ha : d.vertexPoint a ∈ interior A) (hb : d.vertexPoint b ∉ A) :
    ∃ v : V, ∃ W : F.Walk a v, W.IsPath ∧ walkVertices W ⊆ walkVertices P ∧
      walkVertices W ∩ walkVertices C = {v} ∧ (GM11.walkDrawing d.drawing (d.walk W)).U ⊆ A ∧
      v ∈ walkVertices (R.contact false) ∧ R.left ∈ walkVertices (R.contact false) := by
  obtain ⟨z, hz, J, hJ, hJpath, hJA, hJbd⟩ := first_drawn_disc_contact hPN hCN hA hbd hPath ha hb
  let v := d.vertex.symm ⟨z, hCN.1 hz⟩
  have hv : d.vertexPoint v = z := congrArg Subtype.val (d.vertex.apply_symm_apply _)
  obtain ⟨W, hW, hWV, hWE⟩ := d.path_of_subdrawing_with_edges (hJ.trans hPN) (a := a) (b := v) (by
    rw [hv]
    exact hJpath)
  have hWD : GM11.walkDrawing d.drawing (d.walk W) = J := by
    apply Drawing.ext_of_V_E
    · rw [hWV, GM11.walkDrawing_V, d.walk_support]
      ext x
      exact List.mem_map
    · rw [hWE, GM11.walkDrawing_E, d.walk_edges]
      ext x
      exact List.mem_map
  have hWsub : walkVertices W ⊆ walkVertices P := by
    intro u hu
    apply d.vertexPoint_injective.mem_set_image.1
    rw [← hPV]
    exact hJ.1 (hWV.symm ▸ mem_image_of_mem d.vertexPoint hu)
  have hvC : v ∈ walkVertices C := by
    have := hz
    rwa [← hv, hCV, d.vertexPoint_injective.mem_set_image] at this
  have hvP : v ∈ walkVertices P := hWsub W.end_mem_support
  have hleft : R.left ∈ walkVertices R.rail ∩ walkVertices C := R.left_contact.symm ▸ mem_singleton _
  refine ⟨v, W, hW, hWsub, ?_, ?_, ?_, ?_⟩
  · ext u
    constructor
    · rintro ⟨hW, hC⟩
      have hzJ := J.V_subset_U (hWV.symm ▸ mem_image_of_mem d.vertexPoint hW)
      have hzC := CN.V_subset_U (hCV.symm ▸ mem_image_of_mem d.vertexPoint hC)
      have he : d.vertexPoint u ∈ J.U ∩ CN.U := ⟨hzJ, hzC⟩
      rw [hJbd] at he
      exact d.vertexPoint_injective ((mem_singleton_iff.1 he).trans hv.symm)
    · rintro (rfl : u = v)
      exact ⟨W.end_mem_support, hvC⟩
  · rwa [hWD]
  · rw [R.contact_vertices false]
    exact ⟨hvP, hvC⟩
  · rw [R.contact_vertices false]
    exact ⟨R.rail_subset hleft.1, hleft.2⟩

end Paper2.HighTangle
