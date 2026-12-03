module

public import Paper2.HighTangle.CleanDiscWallPlanting
import GraphMinor.GM11.CircuitRegions
import GraphMinor.GM11.PerimeterPull

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 Surface Set SimpleGraph

private theorem draw_disjoint_walks {U V X : Type} [LinearOrder U] [TopologicalSpace X] [T2Space X]
    {H : SimpleGraph U} {G : SimpleGraph V} (S : TemplateSubdivision H G)
    (D : SurfaceGraphDrawing X G) {a b c d : U} (P : H.Walk a b) (Q : H.Walk c d)
    (h : Disjoint (walkVertices P) (walkVertices Q)) :
    Disjoint (S.drawnWalk D P).U (S.drawnWalk D Q).U := by
  have hE : Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges} := by
    refine Set.disjoint_left.2 ?_
    intro e hep heq
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact Set.disjoint_left.1 h
        (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, hep, Sym2.mem_mk_left _ _⟩))
        (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, heq, Sym2.mem_mk_left _ _⟩))
  rw [Set.disjoint_iff_inter_eq_empty]
  change (GM11.walkDrawing D.drawing (D.walk (S.liftWalk P))).U ∩
    (GM11.walkDrawing D.drawing (D.walk (S.liftWalk Q))).U = ∅
  rw [S.drawn_liftWalks_inter D P Q hE, Set.disjoint_iff_inter_eq_empty.1 h, image_empty]

attribute [local instance] wallVertexOrder

variable {n : ℕ} {V : Type} {G : SimpleGraph V} {R K : WallRectangle n}
  {S : TemplateSubdivision (sphereWallSimpleGraph n) G} {D : SurfaceGraphDrawing SphereSpace G}

private theorem WallRectangle.Enclosure.route_exterior (A : R.Enclosure S D) (B : K.Enclosure S D)
    (hB : Disjoint K.band R.band)
    (hRoute : Disjoint {v : WallVertex n |
      K.left + 1 ≤ v.1.val ∧ v.1.val ≤ K.left + 2 ∧ K.top ≤ v.2} R.band) :
    Disjoint (S.drawnWalk D B.circuit).U A.disc := by
  let : ConnectedSpace SphereSpace := (GM11.IsSphere.isClosedSurface sphereSpace_isSphere).2
  obtain ⟨x, y, P, hx, hxt, hy, _, hP⟩ := K.to_top_row
  have hPR : Disjoint (walkVertices P) (walkVertices A.circuit) :=
    hRoute.mono (fun _ h => hP _ h) A.in_band
  have hxB : x ∈ B.circuit.support := B.rows (show x ∈ _ from
    ⟨Or.inr hxt, hx.ge, by have := K.width; omega⟩)
  have hyR : R.top < y.2 := by
    have := R.above
    change R.top.val < y.2.val
    omega
  let Q : (sphereWallSimpleGraph n).Walk y y := .nil
  have hyQ : walkVertices Q ⊆ {v | R.top < v.2} := by
    intro v hv
    change v ∈ [y] at hv
    exact (List.mem_singleton.1 hv).symm ▸ hyR
  have hyO : D.vertexPoint (S.vertex y) ∈ A.exterior := A.above Q hyQ
    (S.drawnWalk_mem_of_mem_support D Q Q.start_mem_support)
  apply disjoint_from_disc_of_exterior_connection A.isClosedDisc.isClosed A.exterior_connected
    (S.drawnWalk_connected D P).isPreconnected (S.drawnWalk_connected D B.circuit).isPreconnected
  · exact ⟨_, hyO, S.drawnWalk_mem_of_mem_support D P P.end_mem_support⟩
  · exact ⟨_, S.drawnWalk_mem_of_mem_support D P P.start_mem_support,
      S.drawnWalk_mem_of_mem_support D B.circuit hxB⟩
  · exact A.exterior_disjoint.symm
  · rw [A.frontier_eq]
    exact draw_disjoint_walks S D P A.circuit hPR
  · rw [A.frontier_eq]
    exact draw_disjoint_walks S D B.circuit A.circuit (hB.mono B.in_band A.in_band)

/-- A nested coordinate rectangle occupies a strictly nested closed disc
in the sphere, for every embedding of the wall subdivision. -/
theorem WallRectangle.Enclosure.nested (A : R.Enclosure S D) (B : K.Enclosure S D)
    (h : R.contains K) : B.disc ⊆ _root_.interior A.disc := by
  have hBands : K.band ⊆ R.interior := by
    intro v hv
    exact ⟨h.1.trans_le hv.1, hv.2.1.trans_lt h.2.1, h.2.2.1.trans_le hv.2.2.1,
      hv.2.2.2.1.trans_lt h.2.2.2⟩
  have hIn := A.inside B.circuit (B.in_band.trans hBands)
  have hOut : Disjoint (S.drawnWalk D A.circuit).U B.disc := by
    apply B.route_exterior A
    · refine Set.disjoint_left.2 ?_
      intro v hvR hvK
      have hv := hBands hvK
      rcases hvR.2.2.2.2 with he | he | he | he
      · exact hv.2.2.1.ne' he
      · exact hv.2.2.2.ne he
      · exact hv.1.not_ge he
      · exact hv.2.1.not_ge he
    · exact Set.disjoint_left.2 fun _ hvR hvK =>
        (h.2.2.2.trans_le hvR.2.2).not_ge hvK.2.2.2.1
  have hFront : Disjoint B.disc (frontier A.disc) := by
    rw [A.frontier_eq]
    exact hOut.symm
  refine (GM11.subset_or_disjoint_of_frontier A.isClosedDisc.isClosed
    B.isClosedDisc.isPathConnected.isConnected.isPreconnected hFront).elim ?_ ?_
  · intro hSub z hz
    by_contra hn
    exact Set.disjoint_left.1 hFront hz ⟨subset_closure (hSub hz), hn⟩
  · intro hDis
    have hz := S.drawnWalk_mem_of_mem_support D B.circuit B.circuit.start_mem_support
    have hzB := B.isClosedDisc.isClosed.frontier_subset (B.frontier_eq.symm ▸ hz)
    exact (Set.disjoint_left.1 hDis hzB (interior_subset (hIn hz))).elim

/-- Horizontally separated rectangles occupy disjoint closed discs in the
sphere, for every embedding of the wall subdivision. -/
theorem WallRectangle.Enclosure.disjoint (A : R.Enclosure S D) (B : K.Enclosure S D)
    (h : R.right + 1 < K.left) : Disjoint A.disc B.disc := by
  have hBands : Disjoint R.band K.band :=
    Set.disjoint_left.2 fun _ hR hK => (h.trans_le hK.1).not_ge hR.2.1
  have hOutA : Disjoint (S.drawnWalk D A.circuit).U B.disc := by
    apply B.route_exterior A hBands
    refine Set.disjoint_left.2 ?_
    intro v hvR hvK
    have hR := R.width
    have hv := hvR.2.1
    have hh := hvK.1
    omega
  have hOutB : Disjoint (S.drawnWalk D B.circuit).U A.disc := by
    apply A.route_exterior B hBands.symm
    refine Set.disjoint_left.2 ?_
    intro v hvK hvR
    have hv := hvK.1
    have hh := hvR.2.1
    omega
  have hFront : Disjoint A.disc (frontier B.disc) := by
    rw [B.frontier_eq]
    exact hOutB.symm
  refine (GM11.subset_or_disjoint_of_frontier B.isClosedDisc.isClosed
    A.isClosedDisc.isPathConnected.isConnected.isPreconnected hFront).elim ?_ id
  intro hSub
  have hz := S.drawnWalk_mem_of_mem_support D A.circuit A.circuit.start_mem_support
  have hzA := A.isClosedDisc.isClosed.frontier_subset (A.frontier_eq.symm ▸ hz)
  exact (Set.disjoint_left.1 hOutA hz (hSub hzA)).elim

end Paper2.HighTangle
