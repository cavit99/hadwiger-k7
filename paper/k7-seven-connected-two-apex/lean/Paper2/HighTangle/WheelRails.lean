module

public import Paper2.HighTangle.WheelEnclosure
public import Paper2.HighTangle.WheelDiscChart
import GraphMinor.GM11.CircuitRegions
import GraphMinor.GM11.NiceStatements

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.Surface

attribute [local instance] wheelCopyOrder

theorem wheelGadget_port_adj (j : Fin 8) (i : Fin 4) :
    wheelGadget.Adj (wheelRingIn j i) (wheelRingOut j i) := by
  let k : Fin 8 := ⟨2 * i.val, by omega⟩
  have hk : k + 1 = (⟨2 * i.val + 1, by omega⟩ : Fin 8) := by
    apply Fin.ext
    change (2 * i.val + 1) % 8 = 2 * i.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  unfold wheelRingIn wheelRingOut
  exact hk ▸ wheelGadget_ring_adj j k

/-- The radial continuation of one inner-ring arc, starting at its last
vertex on the inner ring. -/
def wheelRailTail (i : Fin 4) : wheelGadget.Walk (wheelRingOut 1 i) (wheelRingIn 6 i) :=
  .cons (wheelGadget_spoke_adj 1 i)
    (.cons (wheelGadget_port_adj 2 i) (.cons (wheelGadget_spoke_adj 2 i)
    (.cons (wheelGadget_port_adj 3 i) (.cons (wheelGadget_spoke_adj 3 i)
    (.cons (wheelGadget_port_adj 4 i) (.cons (wheelGadget_spoke_adj 4 i)
    (.cons (wheelGadget_port_adj 5 i) (.cons (wheelGadget_spoke_adj 5 i) .nil))))))))

def wheelRail (i : Fin 4) : wheelGadget.Walk (wheelRingIn 1 i) (wheelRingIn 6 i) :=
  .cons (wheelGadget_port_adj 1 i) (wheelRailTail i)

theorem wheelRail_isPath (i : Fin 4) : (wheelRail i).IsPath := by
  rw [Walk.isPath_def]
  fin_cases i <;> decide

theorem wheelRailTail_isPath (i : Fin 4) : (wheelRailTail i).IsPath := by
  rw [Walk.isPath_def]
  fin_cases i <;> decide

theorem wheelRails_disjoint : Pairwise (fun i j : Fin 4 =>
    Disjoint (walkVertices (wheelRail i)) (walkVertices (wheelRail j))) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  change ∀ x, x ∈ (wheelRail i).support → x ∈ (wheelRail j).support → False
  revert hij
  fin_cases i <;> fin_cases j <;> decide

theorem wheelRailTail_ring_inter (i : Fin 4) : walkVertices (wheelRailTail i) ∩
    walkVertices (wheelGadgetRing 1) ⊆ {wheelRingOut 1 i} := by
  change ∀ x, x ∈ (wheelRailTail i).support ∧ x ∈ (wheelGadgetRing 1).support → x = wheelRingOut 1 i
  fin_cases i <;> decide

theorem wheelRail_first_edge (i : Fin 4) :
    s(wheelRingIn 1 i, wheelRingOut 1 i) ∈ (wheelGadgetRing 1).edges := by
  fin_cases i <;> decide

theorem wheelCentre_layer_or_foot (u : Fin 40) : wheelLayer (wheelCentreInclusion u) = 0 ∨
    ∃ i : Fin 4, u = wheelForkFoot i := by
  fin_cases u <;> decide

theorem wheelForkFeet_nonadjacent (i j : Fin 4) : ¬ wheelForkTemplate.Adj (wheelForkFoot i) (wheelForkFoot j) := by
  fin_cases i <;> fin_cases j <;> decide

variable {V : Type} {G : SimpleGraph V}

/-- If two walks have at most one common vertex then they share no edge. -/
theorem walk_edges_disjoint_of_one_vertex {V' : Type} {G' : SimpleGraph V'} {a b c d : V'}
    (P : G'.Walk a b) (Q : G'.Walk c d) {x : V'} (h : walkVertices P ∩ walkVertices Q ⊆ {x}) :
    Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges} := by
  refine Set.disjoint_left.2 ?_
  intro e heP heQ
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hv (w : V') (hw : w ∈ s(u, v)) : w = x := h ⟨
      Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, heP, hw⟩),
      Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, heQ, hw⟩)⟩
    exact (G'.mem_edgeSet.1 (P.edges_subset_edgeSet heP)).ne
      ((hv u (Sym2.mem_mk_left _ _)).trans (hv v (Sym2.mem_mk_right _ _)).symm)

/-- Removing the last vertex of a path which otherwise misses the boundary
keeps its vertices on the side containing its first vertex. -/
theorem SurfaceGraphDrawing.walk_same_side_before_last (D : SurfaceGraphDrawing SphereSpace G)
    {a b c d : V} (P : G.Walk a b) (hP : P.IsPath) (C : G.Walk c d)
    {Δ : Set SphereSpace} (hΔ : IsClosed Δ) (hFront : frontier Δ = D.walkTrace C)
    (hMeet : walkVertices P ∩ walkVertices C ⊆ {b}) :
    ∀ x ∈ P.support, x ≠ b →
      (D.vertexPoint a ∈ interior Δ → D.vertexPoint x ∈ interior Δ) ∧
      (D.vertexPoint a ∉ Δ → D.vertexPoint x ∉ Δ) := by
  let : ConnectedSpace SphereSpace := (GM11.IsSphere.isClosedSurface sphereSpace_isSphere).2
  intro x hx hn
  have hnn : ¬ P.Nil := by
    intro hl
    cases hl
    exact hn (List.mem_singleton.1 hx)
  let W := P.dropLast
  have hWcons : W.support ++ [b] = P.support := Walk.support_dropLast_concat hnn
  have hxW : x ∈ W.support := by
    rw [← hWcons, List.mem_append] at hx
    exact hx.resolve_right (fun h => hn (List.mem_singleton.1 h))
  have hWb : b ∉ W.support := by
    have hnd := hP.support_nodup
    rw [← hWcons, List.nodup_append'] at hnd
    exact fun hb => hnd.2.2 hb (List.mem_singleton.2 rfl)
  have hDis : Disjoint (walkVertices W) (walkVertices C) := by
    refine Set.disjoint_left.2 ?_
    intro v hvC hvW
    have hv : v ∈ P.support := hWcons ▸ List.mem_append.2 (Or.inl hvC)
    have he : v = b := hMeet ⟨hv, hvW⟩
    exact hWb (he ▸ hvC)
  have hEdges := walk_edges_disjoint_of_one_vertex (x := b) W C fun _ hv =>
    (Set.disjoint_left.1 hDis hv.1 hv.2).elim
  have hTrace : Disjoint (D.walkTrace W) (frontier Δ) := by
    rw [hFront, Set.disjoint_iff_inter_eq_empty]
    change (GM11.walkDrawing D.drawing (D.walk W)).U ∩ (GM11.walkDrawing D.drawing (D.walk C)).U = ∅
    rw [D.walk_trace_inter W C hEdges, Set.disjoint_iff_inter_eq_empty.1 hDis, image_empty]
  have hConn : IsPreconnected (D.walkTrace W) := by
    have hEq : D.walkTrace W = {x | x ∈ (D.walk W).support ∨
        ∃ e ∈ (D.walk W).edges, x ∈ closure e} := Set.ext fun _ => GM11.mem_walkDrawing_U _ _
    rw [hEq]
    exact (GM11.isPathConnected_walk_U _).isConnected.isPreconnected
  have ha := D.vertex_mem_walkTrace W W.start_mem_support
  have hx' := D.vertex_mem_walkTrace W hxW
  rcases GM11.subset_or_disjoint_of_frontier hΔ hConn hTrace with hi | ho
  · refine ⟨fun _ => ?_, fun h => (h (hi ha)).elim⟩
    by_contra hx
    exact Set.disjoint_left.1 hTrace hx' ⟨subset_closure (hi hx'), hx⟩
  · exact ⟨fun h => (Set.disjoint_left.1 ho ha (interior_subset h)).elim,
      fun _ h => Set.disjoint_left.1 ho hx' h⟩

end Paper2.HighTangle
