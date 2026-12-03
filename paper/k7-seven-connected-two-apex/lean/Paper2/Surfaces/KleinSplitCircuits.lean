module

public import Paper2.Surfaces.KleinSplitEdges

/-! Walks away from the split vertex retain all of their vertices and
edge labels. This also identifies the lifted circuits off the split. -/

public section

namespace Paper2.Surfaces.HegdeThomas.Split

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {v : V} (S : Split G v)

/-- A walk missing the split vertex lifts by keeping its old labels. -/
noncomputable def walkAway (P : Split G v) : ∀ {x y : V} (p : G.Walk x y),
    v ∉ p.support → P.graph.Walk (some x) (some y)
  | _, _, .nil, _ => .nil
  | x, _, .cons h p, hOff =>
    have hx : x ≠ v := fun he => hOff (by simp [Walk.support_cons,he])
    have hRest : v ∉ p.support := fun hv => hOff (by simp [Walk.support_cons,hv])
    have hy : _ ≠ v := fun he => hRest (he ▸ p.start_mem_support)
    .cons (by
      simpa only [P.endpoint_of_ne hx,P.endpoint_of_ne hy] using P.adj_endpoint h)
      (walkAway P p hRest)

theorem walkAway_support {x y : V} (p : G.Walk x y) (hOff : v ∉ p.support) :
    (S.walkAway p hOff).support = p.support.map some := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [walkAway,Walk.support_cons,List.map_cons,ih]

theorem walkAway_edges {x y : V} (p : G.Walk x y) (hOff : v ∉ p.support) :
    (S.walkAway p hOff).edges = p.edges.map S.liftEnds := by
  induction p with
  | nil => rfl
  | @cons x y z h p ih =>
    have hx : x ≠ v := fun he => hOff (by simp [Walk.support_cons,he])
    have hRest : v ∉ p.support := fun hv => hOff (by simp [Walk.support_cons,hv])
    have hy : y ≠ v := fun he => hRest (he ▸ p.start_mem_support)
    simp only [walkAway,Walk.edges_cons,List.map_cons,ih,S.liftEnds_mk,
      S.endpoint_of_ne hx,S.endpoint_of_ne hy]

theorem walkAway_isPath {x y : V} {p : G.Walk x y} (hOff : v ∉ p.support) (hp : p.IsPath) :
    (S.walkAway p hOff).IsPath := by
  apply Walk.IsPath.mk'
  rw [S.walkAway_support]
  exact hp.support_nodup.map (Option.some_injective V)

private theorem liftEnds_injective : Function.Injective S.liftEnds := by
  intro e f h
  simpa only [S.liftEnds_map] using congrArg (Sym2.map (fun x : Option V => x.getD v)) h

theorem walkAway_isCycle {x : V} {p : G.Walk x x} (hOff : v ∉ p.support) (hp : p.IsCycle) :
    (S.walkAway p hOff).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩,?_,?_⟩
  · rw [S.walkAway_edges]
    exact hp.isTrail.edges_nodup.map S.liftEnds_injective
  · intro hn
    have hw := S.walkAway_edges p hOff
    rw [hn,Walk.edges_nil] at hw
    exact hp.not_nil (Walk.edges_eq_nil.mp (List.map_eq_nil_iff.mp hw.symm))
  · rw [S.walkAway_support,← List.map_tail]
    exact hp.support_nodup.map (Option.some_injective V)

/-- The lifted edge set consists of the images of the original
edges, plus the split edge precisely at a crossed face. -/
theorem lift_edgeSet (C : G.Subgraph) :
    (S.lift C).edgeSet =
      S.liftEnds '' C.edgeSet ∪ {e | S.Crosses C ∧ e = S.newEdge.val} := by
  ext e
  obtain ⟨x,y⟩ := e
  constructor
  · change (S.lift C).Adj x y → _
    rintro (⟨a,b,hab,rfl,rfl⟩ | ⟨hCross,h⟩)
    · exact Or.inl ⟨s(a,b),hab,rfl⟩
    · rcases h with hf | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact hf.elim
      · exact Or.inr ⟨hCross,rfl⟩
      · exact Or.inr ⟨hCross,Sym2.eq_swap ..⟩
  · rintro (⟨⟨a,b⟩,hab,he⟩ | ⟨hCross,he⟩)
    · rw [S.liftEnds_mk, Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact S.lift_adj_of_adj C hab
      · exact (S.lift_adj_of_adj C hab).symm
    · have h' : (S.labelledEdge none).val ∈ (S.lift C).edgeSet :=
        (S.labelledEdge_none_mem_lift C).mpr hCross
      exact he.symm ▸ h'

private theorem toSubgraph_eq_lift_of_edges {a b : Option V} {q : S.graph.Walk a b}
    {C : G.Subgraph} (hQ : ¬ q.Nil) (hEdges : q.toSubgraph.edgeSet = (S.lift C).edgeSet) :
    q.toSubgraph = S.lift C := by
  have hLeft : q.toSubgraph ≤ S.lift C :=
    (Walk.toSubgraph_le_iff hQ).mpr fun _ he => hEdges.subset (q.mem_edges_toSubgraph.mpr he)
  have hRight : S.lift C ≤ q.toSubgraph := by
    constructor
    · rintro _ ⟨⟨a,b⟩,hab,rfl⟩
      have he := S.lift_adj_of_adj C hab
      have hqEdge : s(S.endpoint a b,S.endpoint b a) ∈ q.toSubgraph.edgeSet := hEdges.symm ▸
        (show s(S.endpoint a b,S.endpoint b a) ∈ (S.lift C).edgeSet from he)
      exact q.toSubgraph.edge_vert hqEdge
    · intro a b hab
      change s(a,b) ∈ q.toSubgraph.edgeSet
      rw [hEdges]
      exact hab
  exact le_antisymm hLeft hRight

/-- A circuit whose vertices avoid the split vertex is lifted as the
same circuit with the old labels. -/
theorem lift_isCircuit_of_off_vertex {C : G.Subgraph} (hC : IsCircuit C) (hOff : v ∉ C.verts) :
    IsCircuit (S.lift C) := by
  obtain ⟨x,p,hp,rfl⟩ := hC
  have hv : v ∉ p.support := fun h => hOff ((Walk.mem_verts_toSubgraph p).mpr h)
  let q := S.walkAway p hv
  have hq := S.walkAway_isCycle hv hp
  have hNoCross : ¬ S.Crosses p.toSubgraph := fun ⟨a,_,_,_,ha,_⟩ => hOff ha.fst_mem
  have hEdges : q.toSubgraph.edgeSet = (S.lift p.toSubgraph).edgeSet := by
    ext e
    rw [q.mem_edges_toSubgraph,S.lift_edgeSet]
    change e ∈ (S.walkAway p hv).edges ↔ _
    rw [S.walkAway_edges]
    simp only [List.mem_map,mem_union,mem_image,mem_ofPred_eq,hNoCross,false_and,or_false,
      p.mem_edges_toSubgraph]
  exact ⟨some x,q,hq,S.toSubgraph_eq_lift_of_edges hq.not_nil hEdges⟩

/-- A circuit through the split vertex lifts its interior path and
inserts the split edge when the two end assignments differ. -/
private theorem lift_circuit_through_vertex {a b : V}
    (P : G.Walk a b) (hP : P.IsPath) (hOff : v ∉ P.support)
    (ha : G.Adj v a) (hb : G.Adj b v) (hp : (Walk.cons ha (P.concat hb)).IsCycle) :
    IsCircuit (S.lift (Walk.cons ha (P.concat hb)).toSubgraph) := by
  classical
  let p : G.Walk v v := .cons ha (P.concat hb)
  let Q := S.walkAway P hOff
  let ua := S.endpoint v a
  let ub := S.endpoint v b
  have hA : a ≠ v := fun he => hOff (he ▸ P.start_mem_support)
  have hB : b ≠ v := fun he => hOff (he ▸ P.end_mem_support)
  have ha' : S.graph.Adj ua (some a) := by
    simpa only [ua,S.endpoint_of_ne hA] using S.adj_endpoint ha
  have hb' : S.graph.Adj (some b) ub := by
    simpa only [ub,S.endpoint_of_ne hB] using S.adj_endpoint hb
  have hAvoid (z : V) : S.endpoint v z ∉ Q.support := by
    change _ ∉ (S.walkAway P hOff).support
    rw [S.walkAway_support]
    intro h
    obtain ⟨u,hu,he⟩ := List.mem_map.mp h
    have he' : u = v := by
      simpa only [Option.getD_some,project_endpoint] using
        congrArg (fun w : Option V => w.getD v) he
    exact hOff (he' ▸ hu)
  let T := Q.concat hb'
  have hT : T.IsPath := (S.walkAway_isPath hOff hP).concat (hAvoid b) hb'
  have hMap : p.edges.map S.liftEnds = s(ua,some a) :: T.edges := by
    simp only [p,T,Q,Walk.edges_cons,Walk.edges_concat,List.map_cons,List.map_concat,
      S.liftEnds_mk,S.walkAway_edges,S.endpoint_of_ne hA,S.endpoint_of_ne hB,ua,ub]
  have hLength : p.length = T.length + 1 := by
    have h := congrArg List.length hMap
    simpa only [List.length_map,List.length_cons,Walk.length_edges] using h
  have hThree : 3 ≤ p.length := hp.three_le_length
  have hTail : ¬ (P.concat hb).Nil := by
    rw [Walk.not_nil_iff_lt_length,Walk.length_concat]
    omega
  have hNbr : ∀ x : V, p.toSubgraph.Adj v x ↔ x = a ∨ x = b := by
    intro x
    have h := hp.neighborSet_toSubgraph_endpoint
    change p.toSubgraph.neighborSet v = {p.snd,p.penultimate} at h
    have haEnd : p.snd = a := Walk.snd_cons _ _
    have hbEnd : p.penultimate = b := by
      unfold p
      rw [Walk.penultimate_cons_of_not_nil _ _ hTail,Walk.penultimate_concat]
    change x ∈ p.toSubgraph.neighborSet v ↔ _
    rw [h,haEnd,hbEnd,mem_insert_iff,mem_singleton_iff]
  have hCross : S.Crosses p.toSubgraph ↔ ub ≠ ua := by
    rw [S.crosses_iff_of_sector hNbr]
    by_cases hA' : a ∈ S.first <;> by_cases hB' : b ∈ S.first <;>
      simp [ua,ub,Split.endpoint,hA',hB']
  by_cases he : ub = ua
  · let T' := T.copy rfl he
    let q : S.graph.Walk ua ua := .cons ha' T'
    have hq : q.IsCycle := by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      constructor
      · apply Walk.IsPath.mk'
        change (Walk.cons ha' (T.copy rfl he)).tail.support.Nodup
        rw [Walk.support_tail_of_not_nil _ Walk.not_nil_cons, Walk.support_cons,
          List.tail_cons, Walk.support_copy]
        exact hT.support_nodup
      · change 3 ≤ (Walk.cons ha' (T.copy rfl he)).length
        rw [Walk.length_cons,Walk.length_copy]
        omega
    have hEq : q.edges = p.edges.map S.liftEnds := by
      rw [hMap]
      simp only [q,T',Walk.edges_cons,Walk.edges_copy]
    have hEqSub : q.toSubgraph.edgeSet = (S.lift p.toSubgraph).edgeSet := by
      have hNot : ¬ S.Crosses p.toSubgraph := fun h => ((hCross.mp h) he).elim
      ext e
      rw [q.mem_edges_toSubgraph,hEq,S.lift_edgeSet]
      simp only [List.mem_map,mem_union,mem_image,mem_ofPred_eq,hNot,false_and,or_false,
        p.mem_edges_toSubgraph]
    exact ⟨ua,q,hq,S.toSubgraph_eq_lift_of_edges hq.not_nil hEqSub⟩
  · have hNew : s(ub,ua) = S.newEdge.val := by
      by_cases hA' : a ∈ S.first <;> by_cases hB' : b ∈ S.first <;>
        simp [ua,ub,Split.endpoint,hA',hB',Split.newEdge] at he ⊢
    have hLink : S.graph.Adj ub ua := by
      change s(ub,ua) ∈ S.graph.edgeSet
      rw [hNew]
      exact S.newEdge.property
    have hTOff : ua ∉ T.support := by
      change ua ∉ (Q.concat hb').support
      rw [Walk.support_concat,List.mem_append,List.mem_singleton]
      exact fun h => h.elim (hAvoid a) (fun h => he h.symm)
    let q : S.graph.Walk ua ua := .cons ha' (T.concat hLink)
    have hq : q.IsCycle := by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      constructor
      · apply Walk.IsPath.mk'
        change (Walk.cons ha' (T.concat hLink)).tail.support.Nodup
        rw [Walk.support_tail_of_not_nil _ Walk.not_nil_cons, Walk.support_cons, List.tail_cons]
        exact (hT.concat hTOff hLink).support_nodup
      · change 3 ≤ (Walk.cons ha' (T.concat hLink)).length
        rw [Walk.length_cons,Walk.length_concat]
        omega
    have hEq : q.edges = p.edges.map S.liftEnds ++ [S.newEdge.val] := by
      rw [hMap]
      simp only [q,Walk.edges_cons,Walk.edges_concat,hNew,List.concat_eq_append,List.cons_append]
    have hEqSub : q.toSubgraph.edgeSet = (S.lift p.toSubgraph).edgeSet := by
      have hCross' := hCross.mpr he
      ext e
      rw [q.mem_edges_toSubgraph,hEq,S.lift_edgeSet]
      simp only [List.mem_append,List.mem_map,List.mem_singleton,mem_union,mem_image,mem_ofPred_eq,
        hCross',true_and,p.mem_edges_toSubgraph]
    exact ⟨ua,q,hq,S.toSubgraph_eq_lift_of_edges hq.not_nil hEqSub⟩

/-- Splitting a vertex preserves each circuit in the disk system. -/
theorem lift_isCircuit {C : G.Subgraph} (hC : IsCircuit C) : IsCircuit (S.lift C) := by
  classical
  by_cases hv : v ∈ C.verts
  · obtain ⟨x,p,hp,rfl⟩ := hC
    have hv' := (Walk.mem_verts_toSubgraph p).mp hv
    obtain ⟨r,hr,hSub⟩ : ∃ r : G.Walk v v, r.IsCycle ∧ r.toSubgraph = p.toSubgraph :=
      ⟨p.rotate v hv',hp.rotate hv',Walk.toSubgraph_rotate p hv'⟩
    rw [← hSub]
    cases r with
    | nil => simp at hr
    | cons ha tail =>
      have hTail : ¬ tail.Nil := Walk.not_nil_of_isCycle_cons hr
      let P := tail.dropLast
      have hPathTail : tail.IsPath := (Walk.cons_isCycle_iff tail ha).mp hr |>.1
      have hP : P.IsPath := hPathTail.dropLast
      have hb : G.Adj tail.penultimate v := tail.adj_penultimate hTail
      have hEq : P.concat hb = tail := Walk.concat_dropLast hb
      have hOff : v ∉ P.support := by
        have hn := hPathTail.support_nodup
        rw [← tail.support_dropLast_concat hTail, List.nodup_append'] at hn
        exact fun h => List.disjoint_left.mp hn.2.2 h (List.mem_singleton_self _)
      rw [← hEq] at hr ⊢
      exact S.lift_circuit_through_vertex P hP hOff ha hb hr
  · exact S.lift_isCircuit_of_off_vertex hC hv

end Paper2.Surfaces.HegdeThomas.Split
