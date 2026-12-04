module

public import Paper2.HighTangle.WheelSides
public import Paper2.HighTangle.CleanDiscWallNest
import GraphMinor.GM11.CircuitRegions
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM11.Separate

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.Surface

attribute [local instance] wheelCopyOrder

def wheelCopyRing {p : ℕ} (i : Fin p) (j : Fin 6) :
    (wheelCopies p).Walk (i, wheelRingVertex (wheelMiddle j) 0) (i, wheelRingVertex (wheelMiddle j) 0) :=
  (wheelGadgetRing (wheelMiddle j)).map (wheelCopyEmbedding i).toHom

theorem wheelCopyRing_isCycle {p : ℕ} (i : Fin p) (j : Fin 6) : (wheelCopyRing i j).IsCycle :=
  (wheelGadgetRing_isCycle (wheelMiddle j)).map (wheelCopyEmbedding i).injective

theorem wheelCopyRing_vertices {p : ℕ} (i : Fin p) (j : Fin 6) :
    walkVertices (wheelCopyRing i j) = {v | v.1 = i ∧ wheelLayer v.2 = (wheelMiddle j).val} := by
  have hj : wheelMiddle j ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    change j.val + 1 = 0 at he
    omega
  have he := wheelGadgetRing_vertices (wheelMiddle j) hj
  ext v
  change v ∈ ((wheelGadgetRing (wheelMiddle j)).map (wheelCopyEmbedding i).toHom).support ↔ _
  rw [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨rfl, ?_⟩
    change u ∈ walkVertices (wheelGadgetRing (wheelMiddle j)) at hu
    rw [he] at hu
    exact hu
  · rintro ⟨hv, hw⟩
    refine ⟨v.2, ?_, Prod.ext hv.symm rfl⟩
    change v.2 ∈ walkVertices (wheelGadgetRing (wheelMiddle j))
    rwa [he]

private theorem copy_interior_mem {p : ℕ} (i : Fin p) {a b : Fin 93} {P : wheelGadget.Walk a b}
    {v : Fin p × Fin 93} (hv : v ∈ walkInterior (P.map (wheelCopyEmbedding i).toHom)) :
    ∃ w ∈ walkInterior P, (i, w) = v := by
  obtain ⟨hs, hn⟩ := hv
  change v ∈ (P.map (wheelCopyEmbedding i).toHom).support at hs
  rw [Walk.support_map, List.mem_map] at hs
  obtain ⟨w, hw, rfl⟩ := hs
  exact ⟨w, ⟨hw, fun h => hn (h.imp (congrArg (Prod.mk i)) (congrArg (Prod.mk i)))⟩, rfl⟩

/-- The literal drawing of a planted cycle retains its circuit structure. -/
theorem TemplateSubdivision.drawn_cycle_isCircuit {U V X : Type} [LinearOrder U]
    [TopologicalSpace X] [T2Space X] {H : SimpleGraph U} {G : SimpleGraph V}
    (S : TemplateSubdivision H G) (D : SurfaceGraphDrawing X G)
    {x : U} (P : H.Walk x x) (hP : P.IsCycle) : (S.drawnWalk D P).IsCircuit := by
  obtain ⟨J, _, hJ, hJV, hJE⟩ := D.circuit_subdrawing (S.liftWalk_isCycle hP)
  have heq : J = S.drawnWalk D P := by
    apply Drawing.ext_of_V_E
    · rw [hJV]
      change _ = (GM11.walkDrawing D.drawing (D.walk (S.liftWalk P))).V
      rw [GM11.walkDrawing_V, D.walk_support]
      ext z
      exact List.mem_map.symm
    · rw [hJE]
      change _ = (GM11.walkDrawing D.drawing (D.walk (S.liftWalk P))).E
      rw [GM11.walkDrawing_E, D.walk_edges]
      ext e
      exact List.mem_map.symm
  exact heq ▸ hJ

/-- A planted ring separates its entire inner and outer structures. -/
structure WheelEnclosure {p : ℕ} {V : Type} {G : SimpleGraph V}
    (S : TemplateSubdivision (wheelCopies p) G) (D : SurfaceGraphDrawing SphereSpace G)
    (i : Fin p) (j : Fin 6) where
  disc : Set SphereSpace
  isClosedDisc : IsClosedDisc disc
  frontier_eq : frontier disc = (S.drawnWalk D (wheelCopyRing i j)).U
  inside {x y : Fin p × Fin 93} (W : (wheelCopies p).Walk x y) :
    walkVertices W ⊆ wheelInside i (wheelMiddle j) → (S.drawnWalk D W).U ⊆ interior disc
  exterior : Set SphereSpace
  exterior_disjoint : Disjoint disc exterior
  outside {x y : Fin p × Fin 93} (W : (wheelCopies p).Walk x y) :
    walkVertices W ⊆ wheelOutside i (wheelMiddle j) → (S.drawnWalk D W).U ⊆ exterior

theorem drawn_wheel_enclosure {p : ℕ} {V : Type} {G : SimpleGraph V}
    (S : TemplateSubdivision (wheelCopies p) G) (D : SurfaceGraphDrawing SphereSpace G)
    (i : Fin p) (j : Fin 6) : Nonempty (WheelEnclosure S D i j) := by
  let : ConnectedSpace SphereSpace := (GM11.IsSphere.isClosedSurface sphereSpace_isSphere).2
  let W := wheelCopyRing i j
  let f := wheelCopyEmbedding i
  let P := (wheelInDetour j).map f.toHom
  let Q := (wheelOutDetour j).map f.toHom
  let a := (i, wheelRingVertex (wheelMiddle j) 0)
  let b := (i, wheelRingVertex (wheelMiddle j) 1)
  let c := (i, wheelRingVertex (wheelMiddle j) 2)
  let d := (i, wheelRingVertex (wheelMiddle j) 3)
  have hW := wheelCopyRing_isCycle i j
  have hCirc := S.drawn_cycle_isCircuit D W hW
  have hEq := wheelCopyRing_vertices i j
  have hCross := S.drawn_cycle_alternates D W hW (i := 1) (j := 2) (k := 3)
    (by decide) (by decide) (by decide) (by change 3 < 8; decide)
  change PairsCrossOn (S.drawnWalk D W).U (D.vertexPoint (S.vertex a))
    (D.vertexPoint (S.vertex c)) (D.vertexPoint (S.vertex b)) (D.vertexPoint (S.vertex d)) at hCross
  have four_feet (k : Fin 8) : (i, wheelRingVertex (wheelMiddle j) k) ∈ W.support := by
    change (i, wheelRingVertex (wheelMiddle j) k) ∈ walkVertices (wheelCopyRing i j)
    rw [hEq]
    exact ⟨rfl, wheelRing_layer _ _⟩
  have hPI : walkInterior P ⊆ wheelInside i (wheelMiddle j) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := copy_interior_mem i hv
    exact ⟨rfl, wheelInDetour_inside j hw⟩
  have hQO : walkInterior Q ⊆ wheelOutside i (wheelMiddle j) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := copy_interior_mem i hv
    exact Or.inr (wheelOutDetour_outside j hw)
  have hIW : Disjoint (wheelInside i (wheelMiddle j)) (walkVertices W) :=
    Set.disjoint_left.2 fun _ hI hV => hI.2.ne (hEq ▸ hV).2
  have hOW : Disjoint (wheelOutside i (wheelMiddle j)) (walkVertices W) := by
    refine Set.disjoint_left.2 ?_
    intro v ho hw
    have hv := hEq ▸ hw
    exact ho.elim (fun h => h hv.1) (fun h => h.ne hv.2.symm)
  have hPq : Disjoint (walkVertices P) (walkVertices Q) := by
    refine Set.disjoint_left.2 ?_
    intro v hv hv'
    change v ∈ ((wheelInDetour j).map f.toHom).support at hv
    change v ∈ ((wheelOutDetour j).map f.toHom).support at hv'
    rw [Walk.support_map, List.mem_map] at hv hv'
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨u, hu, he⟩ := hv'
    exact Set.disjoint_left.1 (wheelDetours_disjoint j) hw (f.injective he ▸ hu)
  have hInNe' : wheelRingVertex (wheelMiddle j) 0 ≠ wheelRingVertex (wheelMiddle j) 2 := by
    fin_cases j <;> decide
  have hOutNe' : wheelRingVertex (wheelMiddle j) 1 ≠ wheelRingVertex (wheelMiddle j) 3 := by
    fin_cases j <;> decide
  have hInNe : a ≠ c := fun h => hInNe' (congrArg Prod.snd h)
  have hOutNe : b ≠ d := fun h => hOutNe' (congrArg Prod.snd h)
  have hInNonadj : ¬ (wheelCopies p).Adj a c := fun h =>
    (wheelDetours_ends_nonadjacent j).1 (f.map_adj_iff.1 h)
  have hOutNonadj : ¬ (wheelCopies p).Adj b d := fun h =>
    (wheelDetours_ends_nonadjacent j).2 (f.map_adj_iff.1 h)
  obtain ⟨I, hI, hID, hPI', hInside⟩ := extend_side_by_detour S D W P
    ((wheelInDetour_path j).map f.injective) hInNe hInNonadj
    (wheelInside_connected i (wheelMiddle j) (by change 0 < j.val + 1; omega)) hIW hPI
    (four_feet 0) (four_feet 2)
  obtain ⟨O, hO, hOD, hQO', hOutside⟩ := extend_side_by_detour S D W Q
    ((wheelOutDetour_path j).map f.injective) hOutNe hOutNonadj
    (wheelOutside_connected i (wheelMiddle j)) hOW hQO (four_feet 1) (four_feet 3)
  obtain ⟨Δ, hΔ, hF, hInside', hOut⟩ := enclosing_disc_of_alternating_paths
    sphereSpace_isClosedSurface sphereSpace_isSphere (GM11.IsCircuit.isOArc_U hCirc) hI hO hID hOD
    (S.drawnWalk D P).isClosed_U.isCompact (S.drawnWalk D Q).isClosed_U.isCompact
    (S.drawnWalk_connected D P) (S.drawnWalk_connected D Q) hPI' hQO'
    (draw_disjoint_walks S D P Q hPq)
    (S.drawnWalk_mem_of_mem_support D P P.start_mem_support)
    (S.drawnWalk_mem_of_mem_support D P P.end_mem_support)
    (S.drawnWalk_mem_of_mem_support D Q Q.start_mem_support)
    (S.drawnWalk_mem_of_mem_support D Q Q.end_mem_support) hCross
  exact ⟨⟨Δ, hΔ, hF, fun W hW => (hInside W hW).trans hInside', O, hOut, hOutside⟩⟩

/-- The discs of the six working rings occur in strict layer order. -/
theorem WheelEnclosure.nested {p : ℕ} {V : Type} {G : SimpleGraph V}
    {S : TemplateSubdivision (wheelCopies p) G} {D : SurfaceGraphDrawing SphereSpace G}
    {i : Fin p} {j k : Fin 6} (A : WheelEnclosure S D i j) (B : WheelEnclosure S D i k)
    (h : j < k) : A.disc ⊆ interior B.disc := by
  have hLayer : (wheelMiddle j).val < (wheelMiddle k).val :=
    Nat.succ_lt_succ (show j.val < k.val from h)
  have hInner : walkVertices (wheelCopyRing i j) ⊆ wheelInside i (wheelMiddle k) := by
    rw [wheelCopyRing_vertices]
    rintro v ⟨hv, hm⟩
    exact ⟨hv, hm.symm ▸ hLayer⟩
  have hOuter : walkVertices (wheelCopyRing i k) ⊆ wheelOutside i (wheelMiddle j) := by
    rw [wheelCopyRing_vertices]
    rintro v ⟨_, hm⟩
    exact Or.inr (hm.symm ▸ hLayer)
  have hDis : Disjoint A.disc (frontier B.disc) := by
    rw [B.frontier_eq]
    exact A.exterior_disjoint.mono_right (A.outside _ hOuter)
  rcases GM11.subset_or_disjoint_of_frontier B.isClosedDisc.isClosed
      A.isClosedDisc.isPathConnected.isConnected.isPreconnected hDis with hh | hh
  · intro z hz
    by_contra hn
    exact Set.disjoint_left.1 hDis hz ⟨subset_closure (hh hz), hn⟩
  · have htrace := S.drawnWalk_mem_of_mem_support D (wheelCopyRing i j) (wheelCopyRing i j).start_mem_support
    exact (Set.disjoint_left.1 hh (A.isClosedDisc.isClosed.frontier_subset (A.frontier_eq.symm ▸ htrace))
      (interior_subset (B.inside _ hInner htrace))).elim

/-- At most `b` designated open faces leave one clean copy among `b + 1`
rooted wheel gadgets. Each of its six working discs keeps its literal boundary. -/
theorem some_clean_wheel_copy {b : ℕ} {V : Type} {G : SimpleGraph V}
    (S : TemplateSubdivision (wheelCopies (b + 1)) G) (D : SurfaceGraphDrawing SphereSpace G)
    (F : Set (Set SphereSpace)) (hF : F ⊆ D.drawing.R) (hsize : F.ncard ≤ b) :
    ∃ i : Fin (b + 1), ∃ A : ∀ j : Fin 6, WheelEnclosure S D i j,
      ∀ f ∈ F, Disjoint (A 5).disc f := by
  classical
  let : ConnectedSpace SphereSpace := (GM11.IsSphere.isClosedSurface sphereSpace_isSphere).2
  let A (i : Fin (b + 1)) (j : Fin 6) := Classical.choice (drawn_wheel_enclosure S D i j)
  let C (i : Fin (b + 1)) := S.drawnWalk D (wheelCopyRing i 5)
  have hC (i : Fin (b + 1)) : (C i).IsSubdrawing D.drawing := GM11.walkDrawing_isSubdrawing _ _
  have disj : Pairwise fun i j => Disjoint (A i 5).disc (A j 5).disc := by
    refine disjoint_discs_of_distinct_exteriors (fun i => (A i 5).disc) (fun i => (C i).U)
      (fun i => (A i 5).exterior) (fun i => (A i 5).isClosedDisc) (fun i => (A i 5).frontier_eq) ?_
      (fun i => (A i 5).exterior_disjoint) ?_
    · intro i
      exact ⟨_, S.drawnWalk_mem_of_mem_support D (wheelCopyRing i 5) (wheelCopyRing i 5).start_mem_support⟩
    · intro i j hij
      apply (A i 5).outside
      rw [wheelCopyRing_vertices]
      rintro v ⟨hv, _⟩
      exact Or.inl (hv.symm ▸ hij.symm)
  let F' := ((GM11.finite_R sphereSpace_isClosedSurface D.drawing).subset hF).toFinset
  have hF' : (F' : Set (Set SphereSpace)) = F := Set.Finite.coe_toFinset _
  have hFsubset : (F' : Set (Set SphereSpace)) ⊆ D.drawing.R := hF'.symm ▸ hF
  have hcard : F'.card < b + 1 := by
    rw [← Set.ncard_coe_finset, hF']
    omega
  obtain ⟨i, hi⟩ := some_disc_avoids_designated_faces F' hFsubset hcard (fun i => (A i 5).disc)
    (fun i => (A i 5).isClosedDisc.isClosed) (fun i => (A i 5).frontier_eq.symm ▸ (hC i).U_subset) disj
  exact ⟨i, A i, fun f hf => hi f (Finset.mem_coe.1 (hF'.symm ▸ hf))⟩

end Paper2.HighTangle
