module

public import Paper2.HighTangle.ReceiverManyShells
public import Paper2.HighTangle.RetainedWallNesting
import Paper2.HighTangle.CleanDiscWall
import Paper2.HighTangle.CleanDiscSubdivisionIncidence
import Paper2.HighTangle.CleanDiscWallAlternation
import Paper2.HighTangle.WheelRails
import GraphMinor.Surface.Fan
import GraphMinor.Surface.SurfaceGraph

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.Surface

variable {I : Type} {n q : ℕ}

private theorem receiver_wall_walk_meets_row {a b : WallVertex n}
    (P : (sphereWallSimpleGraph n).Walk a b) (row : Fin n)
    (ha : a.2 ≤ row) (hb : row ≤ b.2) : ∃ v ∈ P.support, v.2 = row := by
  induction P with
  | nil =>
    exact ⟨_, List.mem_singleton_self _, le_antisymm ha hb⟩
  | @cons a c b e P ih =>
    by_cases eq : a.2 = row
    · exact ⟨a, List.mem_cons_self, eq⟩
    have lt : a.2.val < row.val := lt_of_le_of_ne ha (fun h => eq (Fin.ext h))
    have step : c.2 ≤ row := by
      rcases e with ⟨h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
      · exact h ▸ ha
      · change c.2.val ≤ row.val
        omega
      · change c.2.val ≤ row.val
        omega
    obtain ⟨v, hv, eq⟩ := ih step hb
    exact ⟨v, List.mem_cons_of_mem _ hv, eq⟩

private theorem receiver_wall_step_above {a b : WallVertex n} (E : (sphereWallSimpleGraph n).Adj a b)
    {row : ℕ} (aBelow : a.2.val ≤ row) (bAbove : row < b.2.val) :
    a.2.val = row ∧ b.2.val = row + 1 ∧ a.1 = b.1 ∧ Even (a.1.val + row) := by
  rcases E with ⟨h, _⟩ | ⟨col, ⟨rise, parity⟩ | ⟨fall, _⟩⟩
  · exact False.elim ((Nat.not_lt_of_ge (h ▸ aBelow)) bAbove)
  · have atRow : a.2.val = row := by omega
    exact ⟨atRow, by omega, col, atRow ▸ parity⟩
  · omega

private theorem receiver_wall_upward_edge {a b : WallVertex n}
    (P : (sphereWallSimpleGraph n).Walk a b) {r : ℕ} (aBelow : a.2.val ≤ r) (bAbove : r < b.2.val) :
    ∃ u v, s(u, v) ∈ P.edges ∧ u.2.val = r ∧ v.2.val = r + 1 ∧ u.1 = v.1 ∧ Even (u.1.val + r) := by
  induction P with
  | nil => omega
  | @cons a c b e P ih =>
    by_cases hc : c.2.val ≤ r
    · obtain ⟨u, v, em, rest⟩ := ih hc bAbove
      exact ⟨u, v, List.mem_cons_of_mem _ em, rest⟩
    · have := receiver_wall_step_above e aBelow (Nat.lt_of_not_ge hc)
      exact ⟨a, c, List.mem_cons_self, this⟩

/-- In a two-column brick strip the walk from its lowest row has
nondecreasing height. Each pair of consecutive rows has just one
vertical edge within the strip. -/
theorem receiver_wall_strip_nondecreasing {a b : WallVertex n}
    {col : ℕ} (P : (sphereWallSimpleGraph n).Walk a b) (simple : P.IsPath)
    (band : ∀ v ∈ P.support, col ≤ v.1.val ∧ v.1.val ≤ col + 1 ∧ a.2.val ≤ v.2.val) :
    MonotoneOn (fun k => (P.getVert k).2.val) (Iic P.length) := by
  have steps (i : ℕ) (hi : i < P.length) :
      (P.getVert i).2.val ≤ (P.getVert (i + 1)).2.val := by
    by_contra! down
    let x := P.getVert i
    let y := P.getVert (i + 1)
    let r := y.2.val
    have e := P.adj_getVert_succ (i := i) hi
    have edge := receiver_wall_step_above e.symm (aBelow := (le_rfl : y.2.val ≤ r)) down
    have aBelow : a.2.val ≤ r := (band _ (P.getVert_mem_support (i + 1))).2.2
    have xAbove : r < (P.getVert i).2.val := down
    obtain ⟨u, v, em, hu, hv, huv, huEven⟩ := receiver_wall_upward_edge (P.take i) aBelow xAbove
    have pSplit := P.append_take_drop_eq i
    have pEdges := congrArg Walk.edges pSplit
    rw [Walk.edges_append] at pEdges
    have edgeBefore := List.mem_append_left (P.drop i).edges em
    have inP : s(u, v) ∈ P.edges := pEdges ▸ edgeBefore
    have uIn : u ∈ P.support := P.mem_support_of_mem_edges inP (Sym2.mem_mk_left _ _)
    have yIn : y ∈ P.support := P.getVert_mem_support _
    have sameCol : u.1 = y.1 := by
      apply Fin.ext
      have ub := band u uIn
      have yb := band y yIn
      obtain ⟨uParity, eqU⟩ := huEven
      obtain ⟨yParity, eqY⟩ := edge.2.2.2
      have eqA : u.1.val + r = uParity + uParity := eqU
      have eqB : y.1.val + r = yParity + yParity := eqY
      have uL : col ≤ u.1.val := ub.1
      have uR : u.1.val ≤ col + 1 := ub.2.1
      have yL : col ≤ y.1.val := yb.1
      have yR : y.1.val ≤ col + 1 := yb.2.1
      omega
    have uy : u = y := Prod.ext sameCol (Fin.ext hu)
    have vx : v = x := Prod.ext (huv.symm.trans (sameCol.trans edge.2.2.1)) (Fin.ext (hv.trans edge.2.1.symm))
    have em' : s(y, x) ∈ (P.take i).edges := by rwa [uy, vx] at em
    have l : 0 < (P.drop i).length := by rw [P.drop_length i]; omega
    have rest := (P.drop i).toSubgraph_adj_getVert (i := 0) l
    have inDrop : s(y, x) ∈ (P.drop i).edges := by
      apply Walk.adj_toSubgraph_iff_mem_edges.1
      simpa only [Walk.getVert_zero, Nat.zero_add, Walk.drop_getVert, x, y] using rest.symm
    have nodup := simple.isTrail.edges_nodup
    rw [← pEdges] at nodup
    exact List.disjoint_of_nodup_append nodup em' inDrop
  intro i _ j hj order
  change j ≤ P.length at hj
  induction j, order using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans (steps j (by omega))

/-- At a prescribed level of a monotone strip, cut at the first vertex
encountered from above. The remainder never rises past that level. -/
theorem receiver_split_strip_at_row {V' : Type} [Finite V'] {G : SimpleGraph V'}
    (height : V' → ℕ) {a b : V'} (P : G.Walk a b) (simple : P.IsPath)
    (ascending : MonotoneOn (height ∘ P.getVert) (Iic P.length)) {r : ℕ}
    (existsRow : ∃ v ∈ P.support, height v = r) :
    ∃ v, ∃ (Q : G.Walk b v) (T : G.Walk v a),
      P.reverse = Q.append T ∧ Q.IsPath ∧ T.IsPath ∧ height v = r ∧
      (∀ w ∈ Q.support, r ≤ height w ∧ (height w = r → w = v)) ∧
      ∀ w ∈ T.support, height w ≤ r := by
  classical
  let B := (Set.toFinite {v | height v = r}).toFinset
  have nonempty : (B.filter fun v => v ∈ P.reverse.support).Nonempty := by
    obtain ⟨v, hv, eq⟩ := existsRow
    exact ⟨v, Finset.mem_filter.2 ⟨(Set.toFinite _).mem_toFinset.2 eq, by simpa only
      [Walk.support_reverse, List.mem_reverse] using hv⟩⟩
  obtain ⟨v, hv, hP, first⟩ := P.reverse.exists_mem_support_forall_mem_support_imp_eq B nonempty
  let Q := P.reverse.takeUntil v hP
  let T := P.reverse.dropUntil v hP
  have split : P.reverse = Q.append T := (P.reverse.take_spec hP).symm
  have atRow : height v = r :=
    (Set.toFinite ({x : V' | height x = r} : Set V')).mem_toFinset.1 hv
  have decreasing : AntitoneOn (height ∘ P.reverse.getVert) (Iic P.reverse.length) := by
    intro i hi j hj ij
    rw [Walk.length_reverse] at hi hj
    simp only [Function.comp_apply, Walk.getVert_reverse]
    exact ascending (show P.length - j ≤ P.length by omega) (show P.length - i ≤ P.length by omega)
      (Nat.sub_le_sub_left ij _)
  have qLen : Q.length ≤ P.reverse.length := P.reverse.length_takeUntil_le_length hP
  have past : P.reverse.getVert Q.length = v := P.reverse.getVert_length_takeUntil hP
  refine ⟨v, Q, T, split, simple.reverse.takeUntil hP, simple.reverse.dropUntil hP, atRow, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, eq, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hw
    have atVert := P.reverse.getVert_takeUntil hP hi
    have h := decreasing (hi.trans qLen) qLen hi
    rw [Function.comp_apply, Function.comp_apply, past, ← atVert, eq, atRow] at h
    exact ⟨h, fun he => first w ((Set.toFinite _).mem_toFinset.2 he) hw⟩
  · intro w hw
    obtain ⟨i, eq, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hw
    have len := congrArg Walk.length split
    rw [Walk.length_append] at len
    have atVert : P.reverse.getVert (Q.length + i) = w := by
      by_cases zero : i = 0
      · subst i
        rw [Nat.add_zero, past]
        simpa only [Walk.getVert_zero] using eq
      · rw [split, Walk.getVert_append', ite_eq_right (by omega), Nat.add_sub_cancel_left, eq]
    have h := decreasing qLen (show Q.length + i ≤ P.reverse.length by omega) (Nat.le_add_right _ _)
    rw [Function.comp_apply, Function.comp_apply, past, atVert, atRow] at h
    exact h

/-- The vertical strips in the common retained wall join the actual
gateway labels to the top row of a chosen guard. Every strip meets every
intermediate working cycle at its own top row. -/
theorem receiver_planted_wall_strips (hole : I → WallRectangle n) (column : I → Fin q ↪ ℕ)
    (left : ∀ i j, (hole i).left + 1 < column i j) (right : ∀ i j, column i j + 1 < (hole i).right)
    (apart : ∀ c i j, i < j → column c i + 1 < column c j)
    (sep : Pairwise fun i j => (hole i).right < (hole j).left ∨ (hole j).right < (hole i).left)
    (low : Fin n) (rows : ∀ c, (hole c).top = low) (c : I)
    (top : Fin n) (hTop : low ≤ top) :
    let keep := receiverMultiOutside hole
    let H := receiverMultiShell hole
    let gateway := receiverMultiGateway hole column left (fun i j => (Nat.lt_succ_self _).trans (right i j)) sep
    ∃ (z : Fin q → ↥keep) (P : ∀ i, H.Walk (gateway (c, i)) (z i)),
      (∀ i, (P i).IsPath ∧ (z i).val.2 = top) ∧
      (Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
      (∀ i v, v ∈ (P i).support →
        column c i ≤ v.val.1.val ∧ v.val.1.val ≤ column c i + 1 ∧ low ≤ v.val.2 ∧ v.val.2 ≤ top) ∧
      (∀ i (row : Fin n), low ≤ row → row ≤ top →
        ∃ u ∈ (P i).support, u.val.2 = row) ∧
      (∀ i, MonotoneOn (fun j => ((P i).getVert j).val.2.val) (Iic (P i).length)) := by
  intro keep H gateway
  classical
  have kept (v : WallVertex n) (hv : low ≤ v.2) : v ∈ keep := by
    intro j h
    exact h.2.2.2.not_ge ((rows j).symm ▸ hv)
  have cols (i : Fin q) : column c i + 1 < 2 * n + 1 :=
    (right c i).trans ((Nat.lt_succ_self _).trans (hole c).right_bound)
  choose Q qp qBand using fun i => wall_strip_path (cols i) low top hTop (0 : Fin 2)
  have stays (i : Fin q) (v : WallVertex n) (hv : v ∈ (Q i).support) : v ∈ keep :=
    kept v (qBand i v hv).2.2.1
  let z (i : Fin q) : ↥keep := ⟨(⟨column c i, by have := cols i; omega⟩, top), kept _ hTop⟩
  have hStart (i : Fin q) :
      (⟨(⟨column c i + (0 : Fin 2).val, by have := cols i; omega⟩, low), stays i _ (Q i).start_mem_support⟩ :
        ↥keep) = gateway (c, i) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change column c i + 0 = column c i
      exact Nat.add_zero _
    · exact (rows c).symm
  have hEnd (i : Fin q) :
      (⟨(⟨column c i + (0 : Fin 2).val, by have := cols i; omega⟩, top), stays i _ (Q i).end_mem_support⟩ :
        ↥keep) = z i := by
    apply Subtype.ext
    exact Prod.ext (Fin.ext (Nat.add_zero _)) rfl
  let P (i : Fin q) : H.Walk (gateway (c, i)) (z i) := ((Q i).induce keep (stays i)).copy (hStart i) (hEnd i)
  let f := (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) keep).toHom
  have fInj : Function.Injective f := Subtype.val_injective
  have original (i : Fin q) : ((Q i).induce keep (stays i)).map f = Q i := Walk.map_induce ..
  have support (i : Fin q) : (P i).support.map f = (Q i).support := calc
    (P i).support.map f = ((Q i).induce keep (stays i)).support.map f :=
      congrArg (List.map f) (Walk.support_copy _ _ _)
    _ = (((Q i).induce keep (stays i)).map f).support := (Walk.support_map ..).symm
    _ = (Q i).support := congrArg Walk.support (original i)
  have band (i : Fin q) (v : ↥keep) (hv : v ∈ (P i).support) :=
    qBand i v.val (support i ▸ List.mem_map.2 ⟨v, hv, rfl⟩)
  refine ⟨z, P, ?_, ?_, band, ?_, ?_⟩
  · intro i
    refine ⟨(Walk.isPath_copy ..).2 ?_, rfl⟩
    exact (Walk.isPath_map_iff_of_injective (f := f) fInj).1 ((original i).symm ▸ qp i)
  · intro i j ne
    refine disjoint_left.2 fun v hi hj => ?_
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact (apart c i j lt).not_ge ((band j v hj).1.trans (band i v hi).2.1)
    · exact (apart c j i lt).not_ge ((band i v hi).1.trans (band j v hj).2.1)
  · intro i row hlo hhi
    obtain ⟨v, hv, hr⟩ := receiver_wall_walk_meets_row (Q i) row hlo hhi
    obtain ⟨u, hu, eq⟩ := List.mem_map.1 (support i |>.symm ▸ hv)
    exact ⟨u, hu, congrArg Prod.snd eq |>.trans hr⟩

  · intro i
    have length : (P i).length = (Q i).length := by
      have h := congrArg List.length (support i)
      simp only [List.length_map, Walk.length_support] at h
      omega
    have position (j : ℕ) (hj : j ≤ (P i).length) :
        ((P i).getVert j).val = (Q i).getVert j := by
      have pBound : j < (P i).support.length := by rw [Walk.length_support]; omega
      have qBound : j < (Q i).support.length := by rw [Walk.length_support]; omega
      have h := congrArg (fun l : List (WallVertex n) => l[j]?) (support i)
      simp only [List.getElem?_map, List.getElem?_eq_getElem pBound, List.getElem?_eq_getElem qBound,
        Option.map_some, Option.some.injEq, Walk.support_getElem_eq_getVert] at h
      exact h
    intro x hx y hy order
    change x ≤ (P i).length at hx
    change y ≤ (P i).length at hy
    change ((P i).getVert x).val.2.val ≤ ((P i).getVert y).val.2.val
    rw [position x hx, position y hy]
    rw [length] at hx hy
    exact receiver_wall_strip_nondecreasing (Q i) (qp i)
      (fun v h => ⟨(qBand i v h).1, (qBand i v h).2.1, (qBand i v h).2.2.1⟩) hx hy order

/-- The first meeting of a strip with the inner guard is an annular
entrance. Its outer prefix stays on the outside of that guard, while
its inward continuation is confined strictly inside the next guard. -/
theorem receiver_split_planted_strip {V : Type} {G : SimpleGraph V}
    {keep : Set (WallVertex n)} [LinearOrder ↥keep] (F : SurfaceGraphDrawing SphereSpace G)
    (J : TemplateSubdivision ((sphereWallSimpleGraph n).induce keep) G)
    {R B : WallRectangle n} {low : Fin n}
    (inner : RetainedWallEnclosure R low J F) (outer : RetainedWallEnclosure B low J F)
    (nest : B.contains R) {a b : keep} (W : ((sphereWallSimpleGraph n).induce keep).Walk a b)
    (simple : W.IsPath) (ascending : MonotoneOn (fun k => (W.getVert k).val.2.val) (Iic W.length))
    (strip : ∀ v ∈ W.support, R.left + 1 < v.val.1.val ∧ v.val.1.val < R.right ∧ low ≤ v.val.2)
    (crosses : ∃ v ∈ W.support, v.val.2 = R.top) (above : R.top < b.val.2) :
    ∃ v, ∃ (P : ((sphereWallSimpleGraph n).induce keep).Walk b v)
        (Q : ((sphereWallSimpleGraph n).induce keep).Walk v a),
      W.reverse = P.append Q ∧ P.IsPath ∧ Q.IsPath ∧
      v.val.2 = R.top ∧ (J.drawnWalk F P).U ⊆ (interior inner.disc)ᶜ ∧
      (J.drawnWalk F P).U ∩ frontier inner.disc = {F.vertexPoint (J.vertex v)} ∧
      (J.drawnWalk F Q).U ⊆ interior outer.disc ∧
      ∀ w ∈ W.support, R.top < w.val.2 → w ∈ P.support := by
  classical
  have points : ∃ v ∈ W.support, v.val.2.val = R.top.val := by
    obtain ⟨v, hv, h⟩ := crosses
    exact ⟨v, hv, congrArg Fin.val h⟩
  obtain ⟨v, P, Q, split, hP, hQ, atRow, hpBand, hqBand⟩ :=
    receiver_split_strip_at_row (fun u : keep => u.val.2.val) W simple ascending points
  have vAt : v.val.2 = R.top := Fin.ext atRow
  have pSub (u : keep) (hu : u ∈ P.support) : u ∈ W.support := by
    have mem := Walk.support_subset_support_append_left P Q hu
    rwa [← split, Walk.support_reverse, List.mem_reverse] at mem
  have qSub (u : keep) (hu : u ∈ Q.support) : u ∈ W.support := by
    have mem := Walk.support_subset_support_append_right P Q hu
    rwa [← split, Walk.support_reverse, List.mem_reverse] at mem
  have one : walkVertices P ∩ walkVertices inner.circuit = {v} := by
    refine subset_antisymm (fun u hu => ?_) (singleton_subset_iff.2 ⟨P.end_mem_support, ?_⟩)
    · have col := strip u (pSub u hu.1)
      have hb := inner.inBand hu.2
      rcases hb.2.2.2.2 with bot | top | left | right
      · have hr := (hpBand u hu.1).1
        have ht : R.bottom.val < R.top.val := by have := R.inside_height; omega
        have hb₀ := congrArg Fin.val bot
        omega
      · exact (hpBand u hu.1).2 (congrArg Fin.val top)
      · exact (col.1.not_ge left).elim
      · exact (col.2.1.not_ge right).elim
    · have col := strip v (pSub v P.end_mem_support)
      exact inner.rows v (Or.inr vAt) col.1.le col.2.1.le
  have meet : (J.drawnWalk F P).U ∩ frontier inner.disc = {F.vertexPoint (J.vertex v)} := by
    rw [inner.frontier_eq, J.drawn_liftWalks_inter F P inner.circuit
      (walk_edges_disjoint_of_one_vertex _ _ one.subset), one, image_singleton]
    rfl
  have ptOutside : F.vertexPoint (J.vertex b) ∉ inner.disc := by
    let N : ((sphereWallSimpleGraph n).induce keep).Walk b b := .nil
    have pos := inner.above N (fun z hz => (List.mem_singleton.1 hz).symm ▸ above)
      (J.drawnWalk_mem_of_mem_support F N N.start_mem_support)
    exact fun h => disjoint_left.1 inner.apart h pos
  have uv : b ≠ v := fun h => above.ne ((congrArg (fun u : keep => u.val.2) h).trans vAt).symm
  have footFront : F.vertexPoint (J.vertex v) ∈ frontier inner.disc := by
    have hv : v ∈ walkVertices P ∩ walkVertices inner.circuit := one.symm ▸ mem_singleton v
    exact inner.frontier_eq.symm ▸ J.drawnWalk_mem_of_mem_support F inner.circuit hv.2
  have line : IsLineWithEnds (J.drawnWalk F P).U
      (F.vertexPoint (J.vertex b)) (F.vertexPoint (J.vertex v)) := by
    apply GM14.isLine_of_isPathBetween
    · apply GM11.walkDrawing_isPathBetween
      rw [GraphWalk.IsSimple, F.walk_support]
      exact (J.liftWalk_isPath hP).support_nodup.map F.vertexPoint_injective
    · exact F.vertexPoint_injective.ne (J.vertex.injective.ne uv)
  have avoidFront : Disjoint ((J.drawnWalk F P).U \ {F.vertexPoint (J.vertex v)})
      (frontier inner.disc) := disjoint_left.2 fun p hp hr => hp.2 (meet ▸ ⟨hp.1, hr⟩)
  have outside : (J.drawnWalk F P).U ⊆ (interior inner.disc)ᶜ := by
    rcases GM14.subset_or_disjoint_of_frontier inner.isClosedDisc.isClosed line.isPreconnected_diff_right avoidFront with h | h
    · exact False.elim (ptOutside (h ⟨line.left_mem, F.vertexPoint_injective.ne (J.vertex.injective.ne uv)⟩))
    · intro p hp hin
      by_cases eq : p = F.vertexPoint (J.vertex v)
      · exact (eq.symm ▸ footFront : p ∈ frontier inner.disc).2 hin
      · exact disjoint_left.1 h ⟨hp, eq⟩ (interior_subset hin)
  have small : (J.drawnWalk F Q).U ⊆ interior outer.disc := by
    apply outer.inside
    intro w hw
    have col := strip w (qSub w hw)
    have below := hqBand w hw
    exact ⟨nest.1.trans (Nat.lt_of_succ_lt col.1), col.2.1.trans (Nat.lt_of_succ_lt nest.2.1), col.2.2,
      (show w.val.2 ≤ R.top from below).trans_lt nest.2.2.2⟩
  refine ⟨v, P, Q, split, hP, hQ, vAt, outside, meet, small, ?_⟩
  intro w hw higher
  rw [← List.mem_reverse, ← Walk.support_reverse, split, Walk.support_append, List.mem_append] at hw
  exact hw.resolve_right (fun ht => (not_le_of_gt higher) (hqBand w (List.mem_of_mem_tail ht)))

end Paper2.HighTangle
