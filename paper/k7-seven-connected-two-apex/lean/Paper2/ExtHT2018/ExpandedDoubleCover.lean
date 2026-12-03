module

public import Paper2.ExtHT2018.ExpandedCircuits
public import Paper2.ExtHT2018.TreeCut

/-! Every edge of a conforming expansion remains covered by exactly
two lifted circuits. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U}

theorem IsCircuit.incident {C : F.Subgraph} (hC : IsCircuit C) {x : U}
    (hx : x ∈ C.verts) : ∃ y, C.Adj x y := by
  obtain ⟨a,p,hp,rfl⟩ := hC
  have h := hp.ncard_neighborSet_toSubgraph_eq_two ((Walk.mem_verts_toSubgraph p).mp hx)
  exact Set.nonempty_of_ncard_ne_zero (s := p.toSubgraph.neighborSet x) (by omega)

/-- A circuit using an edge across a vertex cut uses a second edge
across that cut. -/
theorem IsCircuit.exists_second_cut_edge {C : F.Subgraph} (hC : IsCircuit C)
    {L : Set U} {x y : U} (hx : x ∈ L) (hy : y ∉ L) (hxy : C.Adj x y) :
    ∃ u ∈ L, ∃ v ∉ L, C.Adj u v ∧ s(u,v) ≠ s(x,y) := by
  obtain ⟨a,p,hp,rfl⟩ := hC
  have hle : ∀ ⦃e⦄, e ∈ p.edges → e ∈ p.toSubgraph.spanningCoe.edgeSet := by
    intro e he
    rw [Subgraph.edgeSet_spanningCoe,Walk.edgeSet_toSubgraph]
    exact he
  let q := p.transfer p.toSubgraph.spanningCoe hle
  have hq : q.IsCycle := hp.transfer _
  have hmem : s(x,y) ∈ q.edges := by
    rw [Walk.edges_transfer]
    exact (Walk.mem_edges_toSubgraph p).mp hxy
  have hEdge : p.toSubgraph.spanningCoe.Adj x y := hxy
  have hn : ¬ p.toSubgraph.spanningCoe.IsBridge s(x,y) :=
    fun h => h.notMem_edges_of_isCycle hq hmem
  have hr := (Reachable.reachable_deleteEdges_of_not_isBridge hn hEdge.reachable).symm
  obtain ⟨r⟩ := hr
  obtain ⟨v,hv,u,hu,h, _⟩ := crossing_edge_of_walk r hy hx
  have h' := SimpleGraph.deleteEdges_adj.mp h
  exact ⟨u,hu,v,hv,h'.1.symm,fun he => h'.2 (Sym2.eq_swap.trans he)⟩

namespace Split

variable {v : U} (S : Split F v)

theorem lift_injOn_circuits : Set.InjOn S.lift {C | IsCircuit C} := by
  intro C hC D hD he
  let P := ExpansionProjection.ofSplit S
  have hc := S.tracks_lift C (fun _ => hC.incident)
  have hd := S.tracks_lift D (fun _ => hD.incident)
  have hAdj (a b : U) : C.Adj a b ↔ D.Adj a b := by
    by_cases hab : F.Adj a b
    · have he₁ : P.project (S.endpoint a b) = a := ExpansionProjection.projected_endpoint S _ _
      have he₂ : P.project (S.endpoint b a) = b := ExpansionProjection.projected_endpoint S _ _
      have hn : P.project (S.endpoint a b) ≠ P.project (S.endpoint b a) := by
        rw [he₁,he₂]
        exact hab.ne
      have hb := hd.adj_project_iff (S.adj_endpoint hab) hn
      rw [he₁,he₂,← he] at hb
      have ha := hc.adj_project_iff (S.adj_endpoint hab) hn
      rw [he₁,he₂] at ha
      exact ha.symm.trans hb
    · exact ⟨fun h => (hab (C.adj_sub h)).elim,fun h => (hab (D.adj_sub h)).elim⟩
  apply Subgraph.ext
  · ext a
    constructor
    · intro ha
      obtain ⟨b,hb⟩ := hC.incident ha
      exact ((hAdj a b).mp hb).fst_mem
    · intro ha
      obtain ⟨b,hb⟩ := hD.incident ha
      exact ((hAdj a b).mpr hb).fst_mem
  · funext a b
    exact propext (hAdj a b)

theorem lift_doubly_covered [Finite U] {D : Disks F} (hD : ∀ C ∈ D, IsCircuit C)
    (hcount : ∀ e ∈ F.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2) (hconf : S.Conforming D)
    (e : Sym2 (Option U)) (he : e ∈ S.graph.edgeSet) :
    {C ∈ S.disks D | e ∈ C.edgeSet}.ncard = 2 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    let P := ExpansionProjection.ofSplit S
    have h : S.graph.Adj x y := he
    by_cases hn : P.project x = P.project y
    · have hxy : (x = some v ∧ y = none) ∨ (x = none ∧ y = some v) := by
        cases x with
        | none =>
          cases y with
          | none => exact (h.ne rfl).elim
          | some b => exact Or.inr ⟨rfl,congrArg some hn.symm⟩
        | some a =>
          cases y with
          | none => exact Or.inl ⟨congrArg some hn,rfl⟩
          | some b => exact (h.ne (congrArg some hn)).elim
      have hLift (C : F.Subgraph) : (S.lift C).Adj x y ↔ S.Crosses C := by
        rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact S.lift_first_mate C
        · exact ⟨fun h => (S.lift_first_mate C).mp h.symm,fun h => ((S.lift_first_mate C).mpr h).symm⟩
      have hset : {C ∈ S.disks D | s(x,y) ∈ C.edgeSet} = S.lift '' {C ∈ D | S.Crosses C} := by
        ext C
        constructor
        · rintro ⟨⟨A,hA,rfl⟩,he⟩
          exact ⟨A,⟨hA,(hLift A).mp he⟩,rfl⟩
        · rintro ⟨A,hA,rfl⟩
          exact ⟨⟨A,hA.1,rfl⟩,(hLift A).mpr hA.2⟩
      have hi : Set.InjOn S.lift {C ∈ D | S.Crosses C} :=
        S.lift_injOn_circuits.mono (fun C hC => hD C hC.1)
      obtain ⟨A,hA,B,hB,hAB,hcrossA,hcrossB,honly,_⟩ := hconf
      rw [hset,hi.ncard_image]
      refine Set.ncard_eq_two.mpr ⟨A,B,hAB,?_⟩
      ext C
      constructor
      · exact fun h => honly C h.1 h.2
      · rintro (rfl | rfl)
        · exact ⟨hA,hcrossA⟩
        · exact ⟨hB,hcrossB⟩
    · let a := P.project x
      let b := P.project y
      have hab := P.adj_of_ne h hn
      have hset : {C ∈ S.disks D | s(x,y) ∈ C.edgeSet} = S.lift '' {C ∈ D | s(a,b) ∈ C.edgeSet} := by
        ext C
        constructor
        · rintro ⟨⟨A,hA,rfl⟩,he⟩
          have hA' := S.tracks_lift A (fun _ => (hD A hA).incident)
          exact ⟨A,⟨hA,(hA'.adj_project_iff h hn).mp he⟩,rfl⟩
        · rintro ⟨A,hA,rfl⟩
          have hA' := S.tracks_lift A (fun _ => (hD A hA.1).incident)
          exact ⟨⟨A,hA.1,rfl⟩,(hA'.adj_project_iff h hn).mpr hA.2⟩
      have hi : Set.InjOn S.lift {C ∈ D | s(a,b) ∈ C.edgeSet} :=
        S.lift_injOn_circuits.mono (fun C hC => hD C hC.1)
      rw [hset,hi.ncard_image]
      exact hcount s(a,b) hab

end Split

/-- A conforming expansion of a finite graph with a circuit double
cover again has a circuit double cover. -/
theorem circuit_double_cover_of_expansion {A B : GraphWithDisks} [Finite A.Vertex]
    (h : Relation.ReflTransGen ConformingStep A B) (hc : ∀ C ∈ A.disks, IsCircuit C)
    (hcover : ∀ e ∈ A.graph.edgeSet, {C ∈ A.disks | e ∈ C.edgeSet}.ncard = 2) :
    (∀ C ∈ B.disks, IsCircuit C) ∧
      ∀ e ∈ B.graph.edgeSet, {C ∈ B.disks | e ∈ C.edgeSet}.ncard = 2 := by
  have result : Finite B.Vertex ∧ (∀ C ∈ B.disks, IsCircuit C) ∧
      ∀ e ∈ B.graph.edgeSet, {C ∈ B.disks | e ∈ C.edgeSet}.ncard = 2 := by
    induction h with
    | refl => exact ⟨inferInstance,hc,hcover⟩
    | tail _ step ih =>
      obtain ⟨v,S,hS,rfl⟩ := step
      have := ih.1
      refine ⟨inferInstance,?_,S.lift_doubly_covered ih.2.1 ih.2.2 hS⟩
      rintro _ ⟨C,hC,rfl⟩
      exact S.lift_isCircuit (ih.2.1 C hC)
  exact result.2

end Paper2.Surfaces.HegdeThomas
