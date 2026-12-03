module

public import Paper2.HighTangle.ReceiverBelt

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

set_option maxHeartbeats 600000 in
/-- A rail crosses a separating rim through a contiguous subpath. Its
last rim vertex and the next inner vertex give the unique inward edge. -/
theorem unique_inward_edge_of_rail {a b c d : V} (P : G.Walk a b) (simple : P.IsPath)
    (Q : G.Walk c d) (subpath : Q.toSubgraph ≤ P.toSubgraph) (rim inside : Set V)
    (contact : ∀ v, v ∈ Q.support ↔ v ∈ P.support ∧ v ∈ rim)
    (start : a ∉ inside ∪ rim) (finish : b ∈ inside \ rim)
    (separated : ∀ ⦃u v⦄, P.toSubgraph.Adj u v → u ∉ rim → v ∉ rim →
      (u ∈ inside ↔ v ∈ inside)) :
    ∃ x ∈ rim, ∃ y ∈ inside \ rim, P.toSubgraph.Adj x y ∧
      ∀ u ∈ rim, ∀ v ∈ inside \ rim, P.toSubgraph.Adj u v → u = x ∧ v = y := by
  classical
  let f := P.getVert
  let rank := P.support.idxOf
  have rank_at (i : ℕ) (hi : i ≤ P.length) : rank (f i) = i := by
    change P.support.idxOf (P.getVert i) = i
    rw [P.getVert_eq_support_getElem hi]
    exact simple.support_nodup.idxOf_getElem _ _
  have consecutive {u v : V} (e : P.toSubgraph.Adj u v) :
      rank u + 1 = rank v ∨ rank v + 1 = rank u := by
    obtain ⟨i, he, hi⟩ := (P.toSubgraph_adj_iff).1 e
    rcases Sym2.eq_iff.1 he with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · left
      rw [← hu, ← hv, rank_at i hi.le, rank_at (i + 1) (by omega)]
    · right
      rw [← hu, ← hv, rank_at i hi.le, rank_at (i + 1) (by omega)]
  have convex (i j k : ℕ) (hi : i ≤ k) (hk : k ≤ j) (hj : j ≤ P.length)
      (hfirst : f i ∈ rim) (hlast : f j ∈ rim) : f k ∈ rim := by
    by_contra hmiss
    have hik : i < k := lt_of_le_of_ne hi (fun h => hmiss (h ▸ hfirst))
    have hkj : k < j := lt_of_le_of_ne hk (fun h => hmiss (h.symm ▸ hlast))
    have avoidsRank (v : V) (hv : v ∈ Q.support) : rank v ≠ k := by
      obtain ⟨t, he, ht⟩ := Walk.mem_support_iff_exists_getVert.1 ((contact v).1 hv).1
      intro eq
      have hr : rank v = t := he ▸ rank_at t ht
      have same : t = k := hr.symm.trans eq
      have he' : f k = v := (congrArg f same).symm.trans he
      exact hmiss (he'.symm ▸ ((contact v).1 hv).2)
    have propagate {u v : V} (W : G.Walk u v) (hW : W.toSubgraph ≤ P.toSubgraph)
        (havoid : ∀ z ∈ W.support, rank z ≠ k) : rank u < k ↔ rank v < k := by
      induction W with
      | nil => rfl
      | @cons x y z e W ih =>
        have edge : P.toSubgraph.Adj x y :=
          hW.2 (Subgraph.sup_adj.2 (Or.inl (by simp)))
        have hx := havoid x (List.mem_cons_self)
        have hy := havoid y (List.mem_cons_of_mem _ W.start_mem_support)
        have hxy : rank x < k ↔ rank y < k := by
          rcases consecutive edge with h | h <;> omega
        exact hxy.trans (ih (le_sup_right.trans hW) (fun w hw =>
          havoid w (List.mem_cons_of_mem _ hw)))
    have hfi : f i ∈ Q.support := (contact _).2 ⟨P.getVert_mem_support i, hfirst⟩
    have hfj : f j ∈ Q.support := (contact _).2 ⟨P.getVert_mem_support j, hlast⟩
    let W := (Q.takeUntil (f i) hfi).reverse.append (Q.takeUntil (f j) hfj)
    have prefix_le (v : V) (h : v ∈ Q.support) : (Q.takeUntil v h).toSubgraph ≤ Q.toSubgraph := by
      have split := congrArg Walk.toSubgraph (Q.take_spec h)
      rw [Walk.toSubgraph_append] at split
      exact split ▸ le_sup_left
    have hW : W.toSubgraph ≤ P.toSubgraph := by
      rw [Walk.toSubgraph_append, Walk.toSubgraph_reverse]
      exact sup_le ((prefix_le _ hfi).trans subpath) ((prefix_le _ hfj).trans subpath)
    have Wavoid : ∀ z ∈ W.support, rank z ≠ k := by
      intro z hz
      rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse] at hz
      exact avoidsRank z (hz.elim (fun h => Q.support_takeUntil_subset_support hfi h)
        (fun h => Q.support_takeUntil_subset_support hfj (List.mem_of_mem_tail h)))
    have contra := (propagate W hW Wavoid).1 (show rank (f i) < k by
      rw [rank_at i (hi.trans (hk.trans hj))]
      exact hik)
    rw [rank_at j hj] at contra
    omega
  have sameSide (i j : ℕ) (hij : i ≤ j) (hj : j ≤ P.length)
      (clear : ∀ k, i ≤ k → k ≤ j → f k ∉ rim) : f i ∈ inside ↔ f j ∈ inside := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      have hstep := separated (P.toSubgraph_adj_getVert (i := j) (by omega))
        (clear j hij (Nat.le_succ _)) (clear (j + 1) (by omega) le_rfl)
      exact (ih (by omega) (fun k hik hkj => clear k hik (hkj.trans (Nat.le_succ _)))).trans hstep
  let hits := (Finset.range (P.length + 1)).filter (fun i => f i ∈ rim)
  have hits_mem (i : ℕ) : i ∈ hits ↔ i ≤ P.length ∧ f i ∈ rim := by
    simp [hits]
  have nonempty : hits.Nonempty := by
    obtain ⟨i, he, hi⟩ := Walk.mem_support_iff_exists_getVert.1
      ((contact c).1 Q.start_mem_support).1
    refine ⟨i, (hits_mem i).2 ⟨hi, ?_⟩⟩
    change P.getVert i ∈ rim
    exact he.symm ▸ ((contact c).1 Q.start_mem_support).2
  let m := hits.max' nonempty
  have at_m := (hits_mem m).1 (Finset.max'_mem _ _)
  have mlt : m < P.length := by
    refine lt_of_le_of_ne at_m.1 fun he => finish.2 ?_
    simpa only [he, f, P.getVert_length] using at_m.2
  have beyond (i : ℕ) (hi : m < i) (hlen : i ≤ P.length) : f i ∉ rim :=
    fun hr => (not_le_of_gt hi) (Finset.le_max' _ _ ((hits_mem i).2 ⟨hlen, hr⟩))
  have after : f (m + 1) ∈ inside \ rim := by
    refine ⟨(sameSide (m + 1) P.length (by omega) le_rfl
      (fun i hi hlen => beyond i (by omega) hlen)).2 ?_, beyond _ (by omega) (by omega)⟩
    simpa only [f, P.getVert_length] using finish.1
  refine ⟨f m, at_m.2, f (m + 1), after, P.toSubgraph_adj_getVert mlt, ?_⟩
  intro x hx y hy e
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 (Walk.mem_support_of_adj_toSubgraph e)
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 (Walk.mem_support_of_adj_toSubgraph e.symm)
  have him : i ≤ m := Finset.le_max' _ _ ((hits_mem i).2 ⟨hi, hx⟩)
  have step := consecutive e
  rw [rank_at i hi, rank_at j hj] at step
  rcases step with h | h
  · have eq : i = m := by
      by_contra neq
      apply hy.2
      exact convex i m j (by omega) (by omega) at_m.1 hx at_m.2
    exact ⟨congrArg f eq, congrArg f (by omega)⟩
  · have avoidUpTo : ∀ k, 0 ≤ k → k ≤ j → f k ∉ rim := by
      intro k _ hkj hkr
      exact hy.2 (convex k i j hkj (by omega) hi hkr hx)
    have hstart : f 0 ∉ inside := by simpa only [f, P.getVert_zero] using mt Or.inl start
    exact (hstart ((sameSide 0 j (Nat.zero_le _) hj avoidUpTo).2 hy.1)).elim

/-- A rail has exactly one rim vertex adjacent along the rail to the
strict inner side. -/
theorem unique_inward_foot_of_rail {a b c d : V} (P : G.Walk a b) (simple : P.IsPath)
    (Q : G.Walk c d) (subpath : Q.toSubgraph ≤ P.toSubgraph) (rim inside : Set V)
    (contact : ∀ v, v ∈ Q.support ↔ v ∈ P.support ∧ v ∈ rim)
    (start : a ∉ inside ∪ rim) (finish : b ∈ inside \ rim)
    (separated : ∀ ⦃u v⦄, P.toSubgraph.Adj u v → u ∉ rim → v ∉ rim →
      (u ∈ inside ↔ v ∈ inside)) :
    ∃! x, x ∈ rim ∧ ∃ y ∈ inside \ rim, P.toSubgraph.Adj x y := by
  obtain ⟨x, hx, y, hy, e, unique⟩ := unique_inward_edge_of_rail P simple Q subpath rim inside
    contact start finish (fun _ _ h hu hv => separated h hu hv)
  exact ⟨x, ⟨hx, y, hy, e⟩, fun v ⟨hv, w, hw, edge⟩ => (unique v hv w hw edge).1⟩

/-- After combing, assign each inward port to the distinct rail carrying
its exit edge towards the receiver. -/
theorem RailedAnnulus.combed_inward_port_rails {p q : ℕ}
    (A : RailedAnnulus G p q) (hp : 5 ≤ p) (r : Fin p) (inside : Set V)
    {B : G.Subgraph}
    (combed : A.image B ∩ A.middleFive hp ⊆ ⋃ i, A.image (A.rail i).toSubgraph)
    (start : ∀ i, A.start i ∉ inside ∪ (A.ring r).toSubgraph.verts)
    (finish : ∀ i, A.finish i ∈ inside \ (A.ring r).toSubgraph.verts)
    (separated : ∀ i ⦃u v⦄, (A.rail i).toSubgraph.Adj u v →
      u ∉ (A.ring r).toSubgraph.verts → v ∉ (A.ring r).toSubgraph.verts →
      (u ∈ inside ↔ v ∈ inside))
    (ports : Set V)
    (exits : ∀ x ∈ ports, x ∈ (A.ring r).toSubgraph.verts ∧
      ∃ y ∈ inside \ (A.ring r).toSubgraph.verts, B.Adj x y ∧ A.compass.Adj x y ∧
      ((A.drawing.line x y \ {A.drawing.pt x, A.drawing.pt y}) ∩ A.middleFive hp).Nonempty) :
    ∃ rail : ports ↪ Fin q, ∀ x : ports,
      ∃ y ∈ inside \ (A.ring r).toSubgraph.verts, (A.rail (rail x)).toSubgraph.Adj x.val y := by
  classical
  let rim := (A.ring r).toSubgraph.verts
  have unique (i : Fin q) : ∃! x, x ∈ rim ∧
      ∃ y ∈ inside \ rim, (A.rail i).toSubgraph.Adj x y := by
    obtain ⟨u, v, Q, _, meet⟩ := A.segment r i
    apply unique_inward_foot_of_rail (A.rail i) (A.rail_path i) Q
      (meet ▸ inf_le_right) rim inside _ (start i) (finish i) (separated i)
    intro x
    rw [← Walk.mem_verts_toSubgraph, meet, Subgraph.verts_inf, mem_inter_iff,
      ← Walk.mem_verts_toSubgraph, and_comm]
  have existsRail (x : ports) : ∃ i, x.val ∈ rim ∧
      ∃ y ∈ inside \ rim, (A.rail i).toSubgraph.Adj x.val y := by
    obtain ⟨hx, y, hy, e, he, trace⟩ := exits x.val x.property
    obtain ⟨i, h⟩ := A.combed_edge_on_rail hp combed e he trace
    exact ⟨i, hx, y, hy, h⟩
  choose rail onRail using existsRail
  have inj : Function.Injective rail := by
    intro u v he
    obtain ⟨x, _, hx⟩ := unique (rail u)
    exact Subtype.ext ((hx u.val (onRail u)).trans (hx v.val (he.symm ▸ onRail v)).symm)
  exact ⟨⟨rail, inj⟩, fun x => (onRail x).2⟩

/-- The inward ports of a combed subgraph are bounded by the rail count. -/
theorem RailedAnnulus.combed_inward_port_bound [Finite V] {p q : ℕ}
    (A : RailedAnnulus G p q) (hp : 5 ≤ p) (r : Fin p) (inside : Set V)
    {B : G.Subgraph}
    (combed : A.image B ∩ A.middleFive hp ⊆ ⋃ i, A.image (A.rail i).toSubgraph)
    (start : ∀ i, A.start i ∉ inside ∪ (A.ring r).toSubgraph.verts)
    (finish : ∀ i, A.finish i ∈ inside \ (A.ring r).toSubgraph.verts)
    (separated : ∀ i ⦃u v⦄, (A.rail i).toSubgraph.Adj u v →
      u ∉ (A.ring r).toSubgraph.verts → v ∉ (A.ring r).toSubgraph.verts →
      (u ∈ inside ↔ v ∈ inside))
    (ports : Set V)
    (exits : ∀ x ∈ ports, x ∈ (A.ring r).toSubgraph.verts ∧
      ∃ y ∈ inside \ (A.ring r).toSubgraph.verts, B.Adj x y ∧ A.compass.Adj x y ∧
      ((A.drawing.line x y \ {A.drawing.pt x, A.drawing.pt y}) ∩ A.middleFive hp).Nonempty) :
    ports.ncard ≤ q := by
  obtain ⟨rail, _⟩ := A.combed_inward_port_rails hp r inside combed start finish separated ports exits
  simpa only [Nat.card_coe_set_eq, Nat.card_fin] using Nat.card_le_card_of_injective rail rail.injective

end Paper2.HighTangle
