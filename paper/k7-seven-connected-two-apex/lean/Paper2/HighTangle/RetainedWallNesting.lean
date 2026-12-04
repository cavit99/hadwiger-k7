module

public import Paper2.HighTangle.ReceiverShellEnclosure
import GraphMinor.GM11.NiceStatements

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.Surface

variable {n : ℕ} {V : Type} {G : SimpleGraph V} {keep : Set (WallVertex n)} [LinearOrder ↥keep]

/-- A working ring in a retained wall and the two sides certified by its
surviving top detours. -/
structure RetainedWallEnclosure (R : WallRectangle n) (low : Fin n)
    (S : TemplateSubdivision ((sphereWallSimpleGraph n).induce keep) G)
    (D : SurfaceGraphDrawing SphereSpace G) where
  anchor : ↥keep
  circuit : ((sphereWallSimpleGraph n).induce keep).Walk anchor anchor
  isCycle : circuit.IsCycle
  inBand : walkVertices circuit ⊆ Subtype.val ⁻¹' R.band
  rows : ∀ v : ↥keep, (v.val.2 = R.bottom ∨ v.val.2 = R.top) →
    R.left + 1 ≤ v.val.1.val → v.val.1.val ≤ R.right → v ∈ walkVertices circuit
  disc : Set SphereSpace
  isClosedDisc : IsClosedDisc disc
  frontier_eq : frontier disc = (S.drawnWalk D circuit).U
  inside : ∀ {a b : ↥keep} (P : ((sphereWallSimpleGraph n).induce keep).Walk a b),
    walkVertices P ⊆ R.retainedUpperBox keep low → (S.drawnWalk D P).U ⊆ interior disc
  exterior : Set SphereSpace
  connected : IsPreconnected exterior
  apart : Disjoint disc exterior
  above : ∀ {a b : ↥keep} (P : ((sphereWallSimpleGraph n).induce keep).Walk a b),
    walkVertices P ⊆ {v | R.top < v.val.2} → (S.drawnWalk D P).U ⊆ exterior

theorem retained_wall_enclosure (R : WallRectangle n) (low : Fin n)
    (below : R.bottom < low) (space : low.val + 1 < R.top.val) (keepBand : R.band ⊆ keep)
    (keepUpper : {v : WallVertex n | low ≤ v.2} ⊆ keep)
    (S : TemplateSubdivision ((sphereWallSimpleGraph n).induce keep) G)
    (D : SurfaceGraphDrawing SphereSpace G) : Nonempty (RetainedWallEnclosure R low S D) := by
  obtain ⟨x, W, Δ, E, hW, hΔ, front, band, rows, inside, conn, apart, outside⟩ :=
    R.drawn_retained_wall_enclosure keep low below space keepBand keepUpper S D
  exact ⟨⟨x, W, hW, band, rows, Δ, hΔ, front, inside, E, conn, apart, outside⟩⟩

variable {R K : WallRectangle n} {low : Fin n}
  {S : TemplateSubdivision ((sphereWallSimpleGraph n).induce keep) G}
  {D : SurfaceGraphDrawing SphereSpace G}

omit [LinearOrder ↥keep] in
private theorem retained_to_top_row (K : WallRectangle n) (low : Fin n)
    (upper : {v : WallVertex n | low ≤ v.2} ⊆ keep) (top : low ≤ K.top) :
    ∃ (x y : ↥keep) (P : ((sphereWallSimpleGraph n).induce keep).Walk x y),
      x.val.1.val = K.left + 1 ∧ x.val.2 = K.top ∧ y.val.2.val = n - 1 ∧
      ∀ v ∈ walkVertices P, K.left + 1 ≤ v.val.1.val ∧ v.val.1.val ≤ K.left + 2 ∧ K.top ≤ v.val.2 := by
  obtain ⟨x, y, P, hx, hxt, hy, _, hP⟩ := K.to_top_row
  have stay (v : WallVertex n) (hv : v ∈ P.support) : v ∈ keep := upper (top.trans (hP v hv).2.2)
  let Q := P.induce keep stay
  let g := (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) keep).toHom
  have hMap : Q.map g = P := Walk.map_induce ..
  have supp : Q.support.map g = P.support := by
    rw [← Walk.support_map, hMap]
    rfl
  exact ⟨_, _, Q, hx, hxt, hy, fun v hv => hP v.val (supp ▸ List.mem_map.2 ⟨v, hv, rfl⟩)⟩

private theorem RetainedWallEnclosure.route_exterior
    (A : RetainedWallEnclosure R low S D) (B : RetainedWallEnclosure K low S D)
    (upper : {v : WallVertex n | low ≤ v.2} ⊆ keep) (top : low ≤ K.top)
    (bands : Disjoint K.band R.band)
    (route : Disjoint {v : WallVertex n |
      K.left + 1 ≤ v.1.val ∧ v.1.val ≤ K.left + 2 ∧ K.top ≤ v.2} R.band) :
    Disjoint (S.drawnWalk D B.circuit).U A.disc := by
  let : ConnectedSpace SphereSpace := sphereSpace_isSphere.some.connectedSpace_iff.2 inferInstance
  obtain ⟨x, y, P, hx, hxt, hy, hP⟩ := retained_to_top_row K low upper top
  have hasP : Disjoint (walkVertices P) (walkVertices A.circuit) :=
    disjoint_left.2 fun v hv h => disjoint_left.1 route (hP v hv) (A.inBand h)
  have hasB : Disjoint (walkVertices B.circuit) (walkVertices A.circuit) :=
    disjoint_left.2 fun _ hv hw => disjoint_left.1 bands (B.inBand hv) (A.inBand hw)
  have hxB : x ∈ B.circuit.support := B.rows x (Or.inr hxt) hx.ge (by have := K.width; omega)
  have hyR : R.top < y.val.2 := by
    have := R.above
    change R.top.val < y.val.2.val
    omega
  let Q : ((sphereWallSimpleGraph n).induce keep).Walk y y := .nil
  have hyQ : walkVertices Q ⊆ {v | R.top < v.val.2} := by
    intro v hv
    have he := List.mem_singleton.1 hv
    exact he.symm ▸ hyR
  have hyO : D.vertexPoint (S.vertex y) ∈ A.exterior := A.above Q hyQ
    (S.drawnWalk_mem_of_mem_support D Q Q.start_mem_support)
  apply disjoint_from_disc_of_exterior_connection A.isClosedDisc.isClosed A.connected
    (S.drawnWalk_connected D P).isPreconnected (S.drawnWalk_connected D B.circuit).isPreconnected
  · exact ⟨_, hyO, S.drawnWalk_mem_of_mem_support D P P.end_mem_support⟩
  · exact ⟨_, S.drawnWalk_mem_of_mem_support D P P.start_mem_support,
      S.drawnWalk_mem_of_mem_support D B.circuit hxB⟩
  · exact A.apart.symm
  · rw [A.frontier_eq]
    exact draw_disjoint_walks S D P A.circuit hasP
  · rw [A.frontier_eq]
    exact draw_disjoint_walks S D B.circuit A.circuit hasB

/-- Horizontally separated copies have disjoint enclosing discs in every
embedding of the common wall. -/
theorem RetainedWallEnclosure.disjoint
    (A : RetainedWallEnclosure R low S D) (B : RetainedWallEnclosure K low S D)
    (upper : {v : WallVertex n | low ≤ v.2} ⊆ keep) (topR : low ≤ R.top) (topK : low ≤ K.top)
    (apart : R.right + 1 < K.left) : Disjoint A.disc B.disc := by
  have bands : Disjoint R.band K.band :=
    disjoint_left.2 fun _ hr hk => (apart.trans_le hk.1).not_ge hr.2.1
  have hOutA : Disjoint (S.drawnWalk D A.circuit).U B.disc := by
    apply B.route_exterior A upper topR bands
    refine disjoint_left.2 ?_
    intro v hR hK
    have hRwide := R.width
    have he := hR.2.1
    have hh := hK.1
    omega
  have hOutB : Disjoint (S.drawnWalk D B.circuit).U A.disc := by
    apply A.route_exterior B upper topK bands.symm
    refine disjoint_left.2 ?_
    intro v hK hR
    have he := hK.1
    have hh := hR.2.1
    omega
  have hFront : Disjoint A.disc (frontier B.disc) := B.frontier_eq.symm ▸ hOutB.symm
  refine (GM11.subset_or_disjoint_of_frontier B.isClosedDisc.isClosed
    A.isClosedDisc.isPathConnected.isConnected.isPreconnected hFront).elim ?_ id
  intro hSub
  have hz := S.drawnWalk_mem_of_mem_support D A.circuit A.circuit.start_mem_support
  exact (disjoint_left.1 hOutA hz (hSub
    (A.isClosedDisc.isClosed.frontier_subset (A.frontier_eq.symm ▸ hz)))).elim

/-- The discs of two nested working rectangles remain strictly nested.
The top row of the inner rectangle locates its disc on the inner side. -/
theorem RetainedWallEnclosure.nested
    (A : RetainedWallEnclosure R low S D) (B : RetainedWallEnclosure K low S D)
    (upper : {v : WallVertex n | low ≤ v.2} ⊆ keep) (topK : low ≤ K.top)
    (inside : R.contains K) : B.disc ⊆ interior A.disc := by
  have hBands : K.band ⊆ R.interior := by
    intro v hv
    exact ⟨inside.1.trans_le hv.1, hv.2.1.trans_lt inside.2.1, inside.2.2.1.trans_le hv.2.2.1,
      hv.2.2.2.1.trans_lt inside.2.2.2⟩
  have hOut : Disjoint (S.drawnWalk D A.circuit).U B.disc := by
    apply B.route_exterior A upper (topK.trans inside.2.2.2.le)
    · refine disjoint_left.2 ?_
      intro v hvR hvK
      have hv := hBands hvK
      rcases hvR.2.2.2.2 with he | he | he | he
      · exact hv.2.2.1.ne' he
      · exact hv.2.2.2.ne he
      · exact hv.1.not_ge he
      · exact hv.2.1.not_ge he
    · exact disjoint_left.2 fun _ hvR hvK =>
        (inside.2.2.2.trans_le hvR.2.2).not_ge hvK.2.2.2.1
  have hFront : Disjoint B.disc (frontier A.disc) := A.frontier_eq.symm ▸ hOut.symm
  refine (GM11.subset_or_disjoint_of_frontier A.isClosedDisc.isClosed
    B.isClosedDisc.isPathConnected.isConnected.isPreconnected hFront).elim ?_ ?_
  · intro hSub z hz
    by_contra hn
    exact disjoint_left.1 hFront hz ⟨subset_closure (hSub hz), hn⟩
  · intro hDis
    obtain ⟨x, _, _, hx, hxt, _, _⟩ := retained_to_top_row K low upper topK
    have hxK : x ∈ B.circuit.support := B.rows x (Or.inr hxt) hx.ge (by have := K.width; omega)
    have hxA : x ∈ R.retainedUpperBox keep low := by
      have hwide := K.width
      have hl := inside.1
      have hr := inside.2.1
      exact ⟨by omega, by omega, hxt.symm ▸ topK, hxt.symm ▸ inside.2.2.2⟩
    let P : ((sphereWallSimpleGraph n).induce keep).Walk x x := .nil
    have pBox : walkVertices P ⊆ R.retainedUpperBox keep low :=
      fun _ h => (List.mem_singleton.1 h).symm ▸ hxA
    have hzA := A.inside P pBox (S.drawnWalk_mem_of_mem_support D P P.start_mem_support)
    have hzB := B.isClosedDisc.isClosed.frontier_subset
      (B.frontier_eq.symm ▸ S.drawnWalk_mem_of_mem_support D B.circuit hxK)
    exact (disjoint_left.1 hDis hzB (interior_subset hzA)).elim

/-- Among `b+1` disjoint exterior working discs, some copy avoids all
`b` designated open faces of the host drawing. -/
theorem some_clean_retained_wall_copy {b : ℕ} (rect : Fin (b + 1) → WallRectangle n)
    (low : Fin n) (below : ∀ i, (rect i).bottom < low)
    (space : ∀ i, low.val + 1 < (rect i).top.val) (band : ∀ i, (rect i).band ⊆ keep)
    (upper : {v : WallVertex n | low ≤ v.2} ⊆ keep)
    (apart : Pairwise fun i j => (rect i).right + 1 < (rect j).left ∨ (rect j).right + 1 < (rect i).left)
    (S : TemplateSubdivision ((sphereWallSimpleGraph n).induce keep) G)
    (D : SurfaceGraphDrawing SphereSpace G) (F : Set (Set SphereSpace))
    (hF : F ⊆ D.drawing.R) (hsize : F.ncard ≤ b) :
    ∃ i, ∃ A : RetainedWallEnclosure (rect i) low S D, ∀ f ∈ F, Disjoint A.disc f := by
  classical
  let : ConnectedSpace SphereSpace := sphereSpace_isSphere.some.connectedSpace_iff.2 inferInstance
  let A (i : Fin (b + 1)) := (retained_wall_enclosure (rect i) low (below i) (space i)
    (band i) upper S D).some
  have top (i : Fin (b + 1)) : low ≤ (rect i).top := by
    have := space i
    change low.val ≤ (rect i).top.val
    omega
  have disj : Pairwise fun i j => Disjoint (A i).disc (A j).disc := by
    intro i j h
    rcases apart h with h | h
    · exact (A i).disjoint (A j) upper (top i) (top j) h
    · exact ((A j).disjoint (A i) upper (top j) (top i) h).symm
  let F' := ((GM11.finite_R sphereSpace_isClosedSurface D.drawing).subset hF).toFinset
  have hF' : (F' : Set (Set SphereSpace)) = F := Set.Finite.coe_toFinset _
  have hFsubset : (F' : Set (Set SphereSpace)) ⊆ D.drawing.R := hF'.symm ▸ hF
  have hcard : F'.card < b + 1 := by
    rw [← Set.ncard_coe_finset, hF']
    omega
  have hFront (i : Fin (b + 1)) : frontier (A i).disc ⊆ D.drawing.U := by
    rw [(A i).frontier_eq]
    exact (GM11.walkDrawing_isSubdrawing _ _).U_subset
  obtain ⟨i, hi⟩ := some_disc_avoids_designated_faces F' hFsubset hcard (fun i => (A i).disc)
    (fun i => (A i).isClosedDisc.isClosed) hFront disj
  exact ⟨i, A i, fun f hf => hi f (Finset.mem_coe.1 (hF'.symm ▸ hf))⟩

end Paper2.HighTangle
