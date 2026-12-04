module

public import Paper2.HighTangle.RetainedWallNesting
public import Paper2.HighTangle.RetainedWallSubdivision
public import Paper2.HighTangle.ReceiverEnclosure
import Paper2.HighTangle.CleanDiscWallNest

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.Surface

variable {n : ℕ} {V U R : Type} [LinearOrder U] {keep : Set (WallVertex n)} [LinearOrder ↥keep]
variable {G : SimpleGraph V} {K : SimpleGraph U} {H : SimpleGraph R}

/-- In the planted collar, a spoke from an inner wall vertex reaches a
marked slot without crossing the enclosure. The receiver graph connected
to that slot, including all its bag walks, lies in the same disc. -/
theorem retained_wall_confines_planted_receiver
    (J : TemplateSubdivision K G) (D : SurfaceGraphDrawing SphereSpace G)
    (f : (sphereWallSimpleGraph n).induce keep →g K)
    (hf : @StrictMono ↥keep U (‹LinearOrder ↥keep›.toPartialOrder.toPreorder)
      (‹LinearOrder U›.toPartialOrder.toPreorder) f)
    {rect : WallRectangle n} {low : Fin n}
    (A : RetainedWallEnclosure rect low (J.restrict f hf.injective) D)
    {gateway : keep} (hgate : gateway ∈ rect.retainedUpperBox keep low)
    {leaf : U} (outsideWall : leaf ∉ range f) (spoke : K.Adj (f gateway) leaf)
    (M : MinorModel H G) (W : Set R) (connected : (H.induce W).Connected)
    (apart : ∀ r ∈ W, Disjoint J.support (M.bag r))
    {slot : R} (hslot : slot ∈ W)
    (contact : ∃ y ∈ M.bag slot, G.Adj (J.vertex leaf) y) :
    (∀ x ∈ M.liftSet W, D.vertexPoint x ∈ interior A.disc) ∧
    ∀ {x y : V} (P : G.Walk x y), walkVertices P ⊆ M.liftSet W →
      D.walkTrace P ⊆ interior A.disc := by
  let S := J.restrict f hf.injective
  let pointWalk : ((sphereWallSimpleGraph n).induce keep).Walk gateway gateway := .nil
  have point : D.vertexPoint (S.vertex gateway) ∈ interior A.disc :=
    A.inside pointWalk (fun _ h => (List.mem_singleton.1 h).symm ▸ hgate)
      (S.drawnWalk_mem_of_mem_support D pointWalk pointWalk.start_mem_support)
  have gateOutsideRing : gateway ∉ walkVertices A.circuit := by
    intro hg
    have hf' := A.frontier_eq.symm ▸ S.drawnWalk_mem_of_mem_support D A.circuit hg
    exact (show D.vertexPoint (S.vertex gateway) ∈ frontier A.disc from hf').2 point
  let rim := A.circuit.map f
  have frontier : frontier A.disc = D.walkTrace (J.liftWalk rim) := by
    rw [A.frontier_eq]
    change D.walkTrace (S.liftWalk A.circuit) = _
    rw [J.restrict_liftWalk_of_strictMono f hf]
    rfl
  have templateApart : Disjoint (walkVertices spoke.toWalk) (walkVertices rim) := by
    refine Set.disjoint_left.2 ?_
    intro x hx hr
    change x ∈ [f gateway, leaf] at hx
    change x ∈ (A.circuit.map f).support at hr
    rw [Walk.support_map, List.mem_map] at hr
    obtain ⟨w, hw, eq⟩ := hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact gateOutsideRing (hf.injective eq ▸ hw)
    · exact outsideWall ⟨w, eq.trans (List.mem_singleton.1 hx)⟩
  have traceApart := draw_disjoint_walks J D spoke.toWalk rim templateApart
  have liftApart : Disjoint (walkVertices (J.liftWalk spoke.toWalk)) (walkVertices (J.liftWalk rim)) :=
    Set.disjoint_left.2 fun _ hx hy => Set.disjoint_left.1 traceApart
      (D.vertex_mem_walkTrace _ hx) (D.vertex_mem_walkTrace _ hy)
  have leafInside : D.vertexPoint (J.vertex leaf) ∈ interior A.disc := by
    have trace := trace_inside_guard D (J.liftWalk spoke.toWalk) (J.liftWalk rim)
      A.isClosedDisc.isClosed frontier liftApart point
    exact trace (D.vertex_mem_walkTrace _ (J.liftWalk spoke.toWalk).end_mem_support)
  exact receiver_bags_inside_guard D M W connected (J.liftWalk rim) A.isClosedDisc.isClosed frontier
    (fun r hr => (apart r hr).mono_left (J.liftWalk_support_subset rim)) leafInside hslot contact

end Paper2.HighTangle
