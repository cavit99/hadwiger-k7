module

public import Paper2.HighTangle.CleanDiscLayout
public import Paper2.HighTangle.CleanDiscSubdivisionIncidence
public import Paper2.HighTangle.CleanDiscSubdivisionOrder
import GraphMinor.GM11.NiceStatements

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 Surface Set SimpleGraph

/-- The wall induced by a rectangle with at least two columns is connected. -/
theorem wall_box_connected {n l r : ℕ} (hlr : l < r) (hr : r < 2 * n + 1)
    (b t : Fin n) (hbt : b ≤ t) :
    ((sphereWallSimpleGraph n).induce {v | l ≤ v.1.val ∧ v.1.val ≤ r ∧ b ≤ v.2 ∧ v.2 ≤ t}).Connected := by
  let P : Set (WallVertex n) := {v | l ≤ v.1.val ∧ v.1.val ≤ r ∧ b ≤ v.2 ∧ v.2 ≤ t}
  let root : P := ⟨(⟨l, hlr.trans hr⟩, b), le_rfl, hlr.le, le_rfl, hbt⟩
  have hreach (v : P) : (SimpleGraph.induce P (sphereWallSimpleGraph n)).Reachable root v := by
    obtain ⟨L, _, hL⟩ := wall_strip_path (col := l) (by omega) b v.val.2 v.property.2.2.1 0
    obtain ⟨R, _, hR⟩ := wall_row_path v.property.1 v.val.1.isLt v.val.2
    let W := L.append R
    have hW (x : WallVertex n) (hx : x ∈ W.support) : x ∈ P := by
      rcases (Walk.mem_support_append_iff _ _).1 hx with hxL | hxR
      · obtain ⟨hlo, hhi, hbot, htop⟩ := hL x hxL
        exact ⟨hlo, hhi.trans hlr, hbot, htop.trans v.property.2.2.2⟩
      · have hx' : x ∈ walkVertices R := hxR
        rw [hR] at hx'
        exact ⟨hx'.2.1, hx'.2.2.trans v.property.2.1, hx'.1.symm ▸ v.property.2.2.1,
          hx'.1.symm ▸ v.property.2.2.2⟩
    exact ⟨W.induce P hW⟩
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨root, hreach⟩

/-- The strict rectangle interior of a working or guard cycle is connected
in the wall. -/
theorem WallRectangle.interior_connected {n : ℕ} (R : WallRectangle n) :
    ((sphereWallSimpleGraph n).induce R.interior).Connected := by
  have hw := R.width
  have hh := R.inside_height
  have hr := R.right_bound
  have hn := R.top.isLt
  let b : Fin n := ⟨R.bottom.val + 1, by omega⟩
  let t : Fin n := ⟨R.top.val - 1, by omega⟩
  have hEq : R.interior = {v | R.left + 2 ≤ v.1.val ∧ v.1.val ≤ R.right - 1 ∧ b ≤ v.2 ∧ v.2 ≤ t} := by
    ext v
    change R.left + 1 < v.1.val ∧ v.1.val < R.right ∧ R.bottom.val < v.2.val ∧ v.2.val < R.top.val ↔
      R.left + 2 ≤ v.1.val ∧ v.1.val ≤ R.right - 1 ∧ R.bottom.val + 1 ≤ v.2.val ∧ v.2.val ≤ R.top.val - 1
    omega
  rw [hEq]
  exact wall_box_connected (by omega) (by omega) b t (by change R.bottom.val + 1 ≤ R.top.val - 1; omega)

variable {U V X : Type} [LinearOrder U] [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  {H : SimpleGraph U} {G : SimpleGraph V}

omit [T2Space X] [ConnectedSpace X] in
theorem SurfaceGraphDrawing.walk_append (D : SurfaceGraphDrawing X G) {a b c : V}
    (P : G.Walk a b) (Q : G.Walk b c) : D.walk (P.append Q) = (D.walk P).append (D.walk Q) := by
  induction P with
  | nil => rfl
  | cons _ _ ih => simp only [Walk.cons_append, SurfaceGraphDrawing.walk, GraphWalk.append, ih]

/-- The full trace of an induced connected template subgraph that avoids a
specified walk in the template is preconnected and avoids that walk after
planting. All replacement paths of the induced subgraph are retained. -/
theorem TemplateSubdivision.connected_trace_avoiding (S : TemplateSubdivision H G)
    (D : SurfaceGraphDrawing X G) (Y : Set U) (hY : (H.induce Y).Connected)
    {a b : U} (R : H.Walk a b) (hR : Disjoint Y (walkVertices R)) :
    ∃ A : Set X, IsPreconnected A ∧ Disjoint A (GM11.walkDrawing D.drawing (D.walk (S.liftWalk R))).U ∧
      ∀ {a' b' : U} (P : H.Walk a' b'), walkVertices P ⊆ Y →
        (GM11.walkDrawing D.drawing (D.walk (S.liftWalk P))).U ⊆ A := by
  classical
  obtain ⟨root⟩ := hY.nonempty
  let Route := Σ y : Y, {W : H.Walk root.val y.val // walkVertices W ⊆ Y}
  let P (i : Route) := GM11.walkDrawing D.drawing (D.walk (S.liftWalk i.2.val))
  let A := ⋃ i, (P i).U
  have hroot (i : Route) : D.vertexPoint (S.vertex root.val) ∈ (P i).U := by
    exact (GM11.mem_walkDrawing_U _ _).2 (Or.inl (D.walk (S.liftWalk i.2.val)).start_mem_support)
  refine ⟨A, isPreconnected_iUnion ⟨_, mem_iInter.2 hroot⟩ ?_, ?_, ?_⟩
  · intro i
    have h := GM11.isPathConnected_walk_U (D.walk (S.liftWalk i.2.val))
    have hEq : (P i).U = {x | x ∈ (D.walk (S.liftWalk i.2.val)).support ∨
        ∃ e ∈ (D.walk (S.liftWalk i.2.val)).edges, x ∈ closure e} :=
      Set.ext fun _ => GM11.mem_walkDrawing_U _ _
    exact hEq.symm ▸ h.isConnected.isPreconnected
  · refine Set.disjoint_left.2 ?_
    intro x hx hxR
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hdis := hR.mono_left i.2.property
    have hedge : Disjoint {e | e ∈ i.2.val.edges} {e | e ∈ R.edges} := by
      refine Set.disjoint_left.2 ?_
      intro e heP heR
      induction e using Sym2.inductionOn with
      | _ u v =>
        exact Set.disjoint_left.1 hdis
          (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, heP, Sym2.mem_mk_left _ _⟩))
          (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, heR, Sym2.mem_mk_left _ _⟩))
    have he := S.drawn_liftWalks_inter D i.2.val R hedge
    have hm : x ∈ (D.vertexPoint ∘ S.vertex) '' (walkVertices i.2.val ∩ walkVertices R) :=
      he ▸ (show x ∈ (P i).U ∩ _ from ⟨hi, hxR⟩)
    obtain ⟨z, hz, _⟩ := hm
    exact Set.disjoint_left.1 hdis hz.1 hz.2
  · intro a' b' Q hQ
    let u : Y := ⟨a', hQ Q.start_mem_support⟩
    let v : Y := ⟨b', hQ Q.end_mem_support⟩
    obtain ⟨W⟩ := hY.preconnected root u
    let W' : H.Walk root.val a' := W.map (SimpleGraph.Embedding.induce Y).toHom
    have hW : walkVertices W' ⊆ Y := by
      intro x hx
      change x ∈ W'.support at hx
      have he : W'.support = W.support.map (SimpleGraph.Embedding.induce Y).toHom := Walk.support_map _ _
      rw [he] at hx
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
      exact z.property
    let i : Route := ⟨v, W'.append Q, fun _ hx =>
      ((Walk.mem_support_append_iff _ _).1 hx).elim (fun h => hW h) (fun h => hQ h)⟩
    intro x hx
    refine mem_iUnion.2 ⟨i, ?_⟩
    change x ∈ (GM11.walkDrawing D.drawing (D.walk (S.liftWalk (W'.append Q)))).U
    rw [S.liftWalk_append, D.walk_append]
    rcases (GM11.mem_walkDrawing_U _ _).1 hx with hs | ⟨e, he, hxe⟩
    · exact (GM11.mem_walkDrawing_U _ _).2 (Or.inl ((GraphWalk.mem_support_append _ _).2 (Or.inr hs)))
    · refine (GM11.mem_walkDrawing_U _ _).2 (Or.inr ⟨e, ?_, hxe⟩)
      rw [GraphWalk.edges_append]
      exact List.mem_append.2 (Or.inr he)

end Paper2.HighTangle
