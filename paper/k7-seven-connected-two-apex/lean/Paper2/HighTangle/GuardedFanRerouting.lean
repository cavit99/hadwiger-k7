module

public import Paper2.HighTangle.PackedWallRerouting
public import Paper2.HighTangle.PackedWallPlane

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface GraphMinor.GM09.PlanarNests

variable {W : Type} {F : SimpleGraph W}

/-- Host vertices on a subdrawing are vertices of that subdrawing. -/
theorem SurfaceGraphDrawing.vertex_mem_of_subdrawing_trace {Z : Type} [TopologicalSpace Z]
    (D : SurfaceGraphDrawing Z F) {A : Drawing Z} (hA : A.IsSubdrawing D.drawing) {v : W}
    (hv : D.vertexPoint v ∈ A.U) : D.vertexPoint v ∈ A.V := by
  by_contra h
  obtain ⟨e, he, heV⟩ := A.exists_edge_of_mem hv h
  exact ((hA.2 he).2.1 heV).2 (D.vertex v).property

/-- The original tails of the packed fans give a single disjoint path
family indexed by their centre and first edge. -/
theorem disjoint_packed_fan_tails {u : ℕ} {centre : Fin u → W} {Y : Set W}
    (P : ∀ i, Fan F (centre i) Y 3) (hP : Pairwise fun i j => Disjoint (P i).vertices (P j).vertices) :
    (Pairwise fun k l : Fin u × Fin 3 => Disjoint (walkVertices ((P k.1).walk k.2))
      (walkVertices ((P l.1).walk l.2))) ∧
    ∀ (i : Fin u) (k : Fin u × Fin 3), centre i ∉ walkVertices ((P k.1).walk k.2) := by
  have sub (k : Fin u × Fin 3) : walkVertices ((P k.1).walk k.2) ⊆ (P k.1).vertices :=
    fun _ h => Or.inr (mem_iUnion.2 ⟨k.2, h⟩)
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    by_cases he : i = j
    · subst j
      exact (P i).disjoint (fun e => h (Prod.ext rfl e))
    · exact (hP he).mono (sub (i, k)) (sub (j, l))
  · rintro i ⟨j, k⟩ hj
    by_cases he : i = j
    · subst j
      exact (P i).center_avoided k hj
    · exact Set.disjoint_left.1 (hP he) (mem_insert (centre i) _) (sub (j, k) hj)

variable {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

/-- The three prefixes at every centre, with their proper annular rails.
The first-foot contact paths retain the relation between the prefixes and
the rails without identifying any centre or spoke. -/
theorem SphericalCut.CleanWallSystem.reroute_packed_fans [ConnectedSpace SphereSpace]
    (dkw : DKW2012_5_1) {cut : SphericalCut T A₀ a₁ u₁ b₁ h} {b u guards width : ℕ} (hu : 0 < u)
    {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
    (S : cut.CleanWallSystem C (20 + (u * 3 + 5)) guards width)
    {X : Set (Fin n)} (inc : X ⊆ cut.vertices) (core : cut.coreVertices ⊆ X)
    (D : SurfaceGraphDrawing SphereSpace (G.induce X)) (d : PlaneEmbedding (G.induce X) univ)
    (hPt : ∀ a : X, D.vertexPoint a = cut.drawing.vertexPoint ⟨a.val, inc a.2⟩)
    (hEdge : ∀ a b : X, ∀ e : (G.induce X).Adj a b,
      (D.edge ⟨s(a, b), e⟩).val = (cut.drawing.edge ⟨s(⟨a.val, inc a.2⟩, ⟨b.val, inc b.2⟩), e⟩).val)
    (centre : Fin u → X) (star : ∀ i, ShortClosedStar d (centre i))
    (seen : ∀ i, ∃ a ∈ cut.apices, G.Adj (centre i).val a)
    (P : ∀ i, Fan (G.induce X) (centre i) {v | D.vertexPoint v ∈
      interior (S.workingDisc (Fin.last (20 + (u * 3 + 5)))).disc} 3)
    (hP : Pairwise fun i j => Disjoint (P i).vertices (P j).vertices) :
    let Δ := (interior (S.workingDisc (Fin.last (20 + (u * 3 + 5)))).disc)ᶜ
    ∃ (e : (Fin u × Fin 3) ≃ Fin (u * 3)) (K : Fin 2 → Drawing SphereSpace)
      (x y : X) (L : (G.induce X).Walk x x) (R : (G.induce X).Walk y y)
      (ends : Fin (u * 3) → X) (arms : ∀ j : Fin (u * 3),
        (G.induce X).Walk ((P (e.symm j).1).first (e.symm j).2) (ends j))
      (rail : ∀ j, AnnularArm (arms j) L R) (Q : ∀ i, Fan (G.induce X) (centre i) (walkVertices L) 3),
      (∀ j, (K j).IsSubdrawing D.drawing ∧ (K j).IsCircuit ∧ (K j).U ⊆ Δ \ discBd Δ ∧
        ((S.workingDisc ⟨20, by omega⟩).disc)ᶜ ⊆ interior (GM14.discIns Δ (K j))) ∧
      L.IsCycle ∧ R.IsCycle ∧ (K 0).V = D.vertexPoint '' walkVertices L ∧
      (K 1).V = D.vertexPoint '' walkVertices R ∧
      (K 0).E = D.edgePoint '' {e | e ∈ L.edges} ∧ (K 1).E = D.edgePoint '' {e | e ∈ R.edges} ∧
      GM14.discIns Δ (K 0) ⊆ interior (GM14.discIns Δ (K 1)) ∧
      Disjoint (walkVertices L) (walkVertices R) ∧
      (∀ i j, (Q i).first j = (P i).first j ∧
        walkVertices ((Q i).walk j) ⊆ walkVertices (arms (e (i, j))) ∧
        walkVertices ((Q i).walk j) ∩ walkVertices L = {(Q i).last j} ∧
        (GM11.walkDrawing D.drawing (D.walk ((Q i).walk j))).U ⊆ GM14.discIns Δ (K 0) ∧
        (Q i).last j ∈ walkVertices ((rail (e (i, j))).contact false)) ∧
      (Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices) ∧
      (Pairwise fun i j => Disjoint (walkVertices (arms i)) (walkVertices (arms j))) ∧
      (∀ i j, centre i ∉ walkVertices (arms j)) ∧
      (∀ i, D.vertexPoint '' (star i).vertices ⊆ interior (GM14.discIns Δ (K 0))) ∧
      (Pairwise fun k l : Fin (u * 3) × Bool => Disjoint (walkVertices ((rail k.1).contact k.2))
        (walkVertices ((rail l.1).contact l.2))) ∧
      (∀ i, D.vertexPoint '' walkInterior (rail i).rail ⊆ interior (GM14.discIns Δ (K 1)) \ GM14.discIns Δ (K 0)) ∧
      ∀ i k j l,
        PairsCrossOn (K 0).U (D.vertexPoint (rail i).left) (D.vertexPoint (rail k).left)
          (D.vertexPoint (rail j).left) (D.vertexPoint (rail l).left) ↔
        PairsCrossOn (K 1).U (D.vertexPoint (rail i).right) (D.vertexPoint (rail k).right)
          (D.vertexPoint (rail j).right) (D.vertexPoint (rail l).right) := by
  classical
  let t := u * 3
  let e : (Fin u × Fin 3) ≃ Fin t := finProdFinEquiv
  let Z := (S.workingDisc (Fin.last (20 + (t + 5)))).disc
  let Δ := (interior Z)ᶜ
  let k₀ : Fin (20 + (t + 5) + 1) := ⟨20, by omega⟩
  obtain ⟨hApart, hCentreOff⟩ := disjoint_packed_fan_tails P hP
  have onset (k : Fin u × Fin 3) : D.vertexPoint ((P k.1).first k.2) ∉ (S.workingDisc k₀).disc := by
    intro hx
    exact Set.disjoint_left.1 (S.star_avoids_working_disc (by omega) inc (star k.1) (seen k.1))
      (Or.inr (Or.inl ((P k.1).edge k.2))) (hPt _ ▸ hx)
  have hStar (i) (v : X) (hv : v ∈ (star i).vertices) : D.vertexPoint v ∉ (S.workingDisc k₀).disc := by
    intro hx
    exact Set.disjoint_left.1 (S.star_avoids_working_disc (by omega) inc (star i) (seen i)) hv (hPt _ ▸ hx)
  let a : Fin t ↪ X := ⟨fun k => (P (e.symm k).1).first (e.symm k).2, by
    intro j k he
    by_contra ne
    have hne : e.symm j ≠ e.symm k := e.symm.injective.ne ne
    change (P (e.symm j).1).first (e.symm j).2 = (P (e.symm k).1).first (e.symm k).2 at he
    exact Set.disjoint_left.1 (hApart hne) ((P (e.symm j).1).walk (e.symm j).2).start_mem_support
      (he.symm ▸ ((P (e.symm k).1).walk (e.symm k).2).start_mem_support)⟩
  let m (k : Fin t) := (P (e.symm k).1).last (e.symm k).2
  let p (k : Fin t) := (P (e.symm k).1).walk (e.symm k).2
  obtain ⟨K, J, Y', hK, hKd, hKn, hY', hJ, hJd, hContact, hUse⟩ := S.reroute_working_tails dkw
    (show 0 < t from Nat.mul_pos hu (by decide)) inc core D hPt hEdge a m p
    (fun k => (P (e.symm k).1).isPath (e.symm k).2)
    (fun _ _ h => hApart (e.symm.injective.ne h)) (fun k => onset (e.symm k))
    (fun k => (P (e.symm k).1).last_mem (e.symm k).2)
  obtain ⟨hΔ, _⟩ := sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere
    (S.workingDisc (Fin.last (20 + (t + 5)))).isClosedDisc
  have hStart (k : Fin t) : D.vertexPoint (a k) ∈ interior (GM14.discIns Δ (K 0)) :=
    (hK 0).2.2.2 (onset (e.symm k))
  obtain ⟨x, y, L, R, ends, arms, rail, hL, hR, hLV, hRV, hLE, hRE, hAB, hArms, apart, hRailSide, reg⟩ :=
    D.register_working_rims hΔ K (fun j => ⟨(hK j).1, (hK j).2.1, (hK j).2.2.1⟩)
      (hKd (by decide : (0 : Fin 2) ≠ 1)) (hKn (by decide : (0 : Fin 2) ≤ 1)) a Y' J
      hJ hJd hStart (fun i => hY' (mem_range_self i)) hContact
  let A := GM14.discIns Δ (K 0)
  have hA := (GM14.discIns_spec hΔ (hK 0).2.1 ((hK 0).2.2.1.trans sdiff_subset)).1
  have hFront := (GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hA.2.1).trans hA.2.2
  have endOut (k : Fin t) : D.vertexPoint (ends k) ∉ A := by
    have hY : Y' k ∈ discBd Δ := hY' (mem_range_self k)
    rw [(hArms k).1]
    intro hk
    have hf : Y' k ∈ frontier Δ :=
      (GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hΔ).symm ▸ hY
    have hA' : Y' k ∈ frontier A := ⟨subset_closure hk, fun ha => hf.2 (interior_mono hA.1 ha)⟩
    exact ((hK 0).2.2.1 (hFront ▸ hA')).2 hY
  have prefixes (k : Fin t) := (rail k).first_prefix D (hJ k).1 (hK 0).1
    (by rw [(hArms k).1]; exact (hJ k).2) (hArms k).2.2 hLV hA.2.1.isClosed hFront (hStart k) (endOut k)
  choose f pre hp hsub htouch hside hfoot _hleft using prefixes
  have hArmsOff (i : Fin u) (k : Fin t) : centre i ∉ walkVertices (arms k) := by
    intro hv
    have hw : D.vertexPoint (centre i) ∈ (J k).U :=
      (J k).V_subset_U ((hArms k).2.2.symm ▸ mem_image_of_mem _ hv)
    rcases hUse k hw with hRim | hTail
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hRim
      let j' : Fin (20 + (t + 5) + 1) := ⟨20 + j.val, by omega⟩
      have sub : (S.workingDisc j').disc ⊆ (S.workingDisc k₀).disc := by
        have hj' : k₀ ≤ j' := Nat.le_add_right _ _
        rcases hj'.lt_or_eq with hl | he
        · exact (S.ordered hl).trans interior_subset
        · exact he ▸ Subset.rfl
      exact hStar i (centre i) (mem_insert _ _) (sub ((S.workingDisc j').isClosedDisc.isClosed.frontier_subset hj))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hTail
      have hm := D.vertex_mem_of_subdrawing_trace (GM11.walkDrawing_isSubdrawing ..) hj
      rw [GM11.walkDrawing_V, D.walk_support] at hm
      obtain ⟨z, hz, he⟩ := List.mem_map.1 hm
      exact hCentreOff i (e.symm j) (D.vertexPoint_injective he ▸ hz)
  have hVoff (i : Fin u) (k : Fin t) : centre i ∉ walkVertices (pre k) :=
    fun hv => hArmsOff i k (hsub k hv)
  have hdisP : Pairwise fun j k => Disjoint (walkVertices (pre j)) (walkVertices (pre k)) := by
    intro j k he
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    exact Set.disjoint_left.1 (hJd he) ((hArms j).2.2.symm ▸ mem_image_of_mem D.vertexPoint (hsub j hz))
      ((hArms k).2.2.symm ▸ mem_image_of_mem D.vertexPoint (hsub k hz'))
  have he (k : Fin u × Fin 3) : a (e k) = (P k.1).first k.2 := by
    change (P (e.symm (e k)).1).first (e.symm (e k)).2 = _
    rw [Equiv.symm_apply_apply]
  let Q (i) : Fan (G.induce X) (centre i) (walkVertices L) 3 :=
    { first := (P i).first, last := fun j => f (e (i, j)), edge := (P i).edge
      walk := fun j => (pre (e (i, j))).copy (he (i, j)) rfl
      isPath := fun j => ((pre (e (i, j))).isPath_copy _ _).2 (hp (e (i, j)))
      last_mem := fun j => by
        have hm := hfoot (e (i, j))
        rw [(rail (e (i, j))).contact_vertices false] at hm
        exact hm.2
      center_avoided := fun j => by
        rw [Walk.support_copy]
        exact hVoff i (e (i, j))
      disjoint := fun j k h => by
        have he' : e (i, j) ≠ e (i, k) := fun he' => h (congrArg Prod.snd (e.injective he'))
        simpa only [walkVertices, Walk.support_copy] using hdisP he' }
  have hQwalk (i j) : walkVertices ((Q i).walk j) = walkVertices (pre (e (i, j))) := by
    simp only [Q, walkVertices, Walk.support_copy]
  have hQd : Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro v (rfl | hv) (hv' | hv')
    · exact Set.disjoint_left.1 (hP hij) (mem_insert (centre i) _) (hv'.symm ▸ mem_insert (centre j) _)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hv'
      exact hVoff i (e (j, k)) (hQwalk j k ▸ hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hv
      exact hVoff j (e (i, k)) (hv' ▸ (hQwalk i k ▸ hk))
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hv
      obtain ⟨l, hl⟩ := mem_iUnion.1 hv'
      have hne : e (i, k) ≠ e (j, l) := fun he' => hij (congrArg Prod.fst (e.injective he'))
      have hk' : v ∈ walkVertices (pre (e (i, k))) := hQwalk i k ▸ (show v ∈ walkVertices ((Q i).walk k) from hk)
      have hl' : v ∈ walkVertices (pre (e (j, l))) := hQwalk j l ▸ (show v ∈ walkVertices ((Q j).walk l) from hl)
      exact Set.disjoint_left.1 (hdisP hne) hk' hl'
  have harmsApart : Pairwise fun i j => Disjoint (walkVertices (arms i)) (walkVertices (arms j)) := by
    intro i j h
    exact Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 (hJd h)
      ((hArms i).2.2.symm ▸ mem_image_of_mem D.vertexPoint hz)
      ((hArms j).2.2.symm ▸ mem_image_of_mem D.vertexPoint hz')
  refine ⟨e, K, x, y, L, R, ends, arms, rail, Q, hK, hL, hR, hLV, hRV, hLE, hRE, hAB,
    ?_, ?_, hQd, harmsApart, hArmsOff, ?_, apart, hRailSide, reg⟩
  · refine Set.disjoint_left.2 fun z hz hz' => ?_
    exact Set.disjoint_left.1 (hKd (by decide : (0 : Fin 2) ≠ 1))
      (hLV.symm ▸ mem_image_of_mem D.vertexPoint hz) (hRV.symm ▸ mem_image_of_mem D.vertexPoint hz')
  · intro i j
    refine ⟨rfl, (hQwalk i j).symm ▸ hsub (e (i, j)), ?_, ?_, hfoot (e (i, j))⟩
    · rw [hQwalk]
      exact htouch (e (i, j))
    · have draw : GM11.walkDrawing D.drawing (D.walk ((Q i).walk j)) =
          GM11.walkDrawing D.drawing (D.walk (pre (e (i, j)))) := by
        apply Drawing.ext_of_V_E
        · rw [GM11.walkDrawing_V, GM11.walkDrawing_V, D.walk_support, D.walk_support]
          simp only [Q, Walk.support_copy]
        · rw [GM11.walkDrawing_E, GM11.walkDrawing_E, D.walk_edges, D.walk_edges]
          simp only [Q, Walk.edges_copy]
      rw [draw]
      exact hside (e (i, j))
  · intro i z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (hK 0).2.2.2 (hStar i v hv)

end Paper2.HighTangle
