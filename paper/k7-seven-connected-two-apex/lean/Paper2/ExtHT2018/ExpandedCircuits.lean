module

public import Paper2.ExtHT2018.DiskProjection

/-! A conforming expansion retains the facial circuits. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

theorem ExpansionProjection.connected_graph (P : ExpansionProjection F H) (hF : F.Connected) :
    H.Connected := by
  have fibre {x y : V} (he : P.project x = P.project y) : H.Reachable x y := by
    have h := (P.connected (P.project y)).preconnected ⟨x,he⟩ ⟨y,rfl⟩
    exact h.map (Embedding.induce _).toHom
  have lift {a b : U} (p : F.Walk a b) {x y : V} (hx : P.project x = a) (hy : P.project y = b) :
      H.Reachable x y := by
    induction p generalizing x with
    | nil => exact fibre (hx.trans hy.symm)
    | cons he _ ih =>
      obtain ⟨s,t,hs,ht,hst⟩ := P.contact he
      exact (fibre (hx.trans hs.symm)).trans (hst.reachable.trans (ih ht hy))
  rw [connected_iff]
  refine ⟨?_,?_⟩
  · intro x y
    obtain ⟨p⟩ := hF.preconnected (P.project x) (P.project y)
    exact lift p rfl rfl
  · obtain ⟨a⟩ := hF.nonempty
    exact (P.connected a).nonempty.map Subtype.val

private theorem exists_two_disk_neighbours [Finite U] {C : F.Subgraph}
    (hC : IsCircuit C) (x : U) (hx : x ∈ C.verts) :
    ∃ y z, y ≠ z ∧ ∀ t, C.Adj x t ↔ t = y ∨ t = z := by
  obtain ⟨a,p,hp,rfl⟩ := hC
  obtain ⟨y,z,hyz,he⟩ := Set.ncard_eq_two.mp
    (hp.ncard_neighborSet_toSubgraph_eq_two ((Walk.mem_verts_toSubgraph p).mp hx))
  exact ⟨y,z,hyz,fun t => show t ∈ p.toSubgraph.neighborSet x ↔ t ∈ ({y,z} : Set U) by rw [he]⟩

namespace Split

variable {v : U} (S : Split F v) (C : F.Subgraph)

private theorem lift_has_two_neighbours_first
    (hC : ∀ x ∈ C.verts, ∃ y z, y ≠ z ∧ ∀ t, C.Adj x t ↔ t = y ∨ t = z)
    (hx : some v ∈ (S.lift C).verts) :
    ∃ y z, y ≠ z ∧ ∀ t, (S.lift C).Adj (some v) t ↔ t = y ∨ t = z := by
  classical
  obtain ⟨a,b,hab,h⟩ := hC v (S.lift_project_mem C hx)
  have hcross := S.crosses_iff_of_sector h
  have hone : a ∈ S.first ∨ b ∈ S.first := by
    obtain ⟨t,ht⟩ := S.lift_incident C hx
    cases t with
    | none =>
      rcases hcross.mp ((S.lift_first_mate C).mp ht) with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    | some t =>
      obtain ⟨ha,ht⟩ := (S.lift_first_adj C t).mp ht
      rcases (h t).mp ha with rfl | rfl
      · exact Or.inl ht
      · exact Or.inr ht
  by_cases ha : a ∈ S.first <;> by_cases hb : b ∈ S.first
  · refine ⟨some a,some b,fun e => hab (Option.some.inj e),fun t => ?_⟩
    cases t with
    | none => simp [S.lift_first_mate C,hcross,ha,hb]
    | some t =>
      rw [S.lift_first_adj C t,h t]
      simp only [Option.some.injEq]
      exact ⟨And.left,fun ht => ⟨ht,ht.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)⟩⟩
  · refine ⟨some a,none,Option.some_ne_none _,fun t => ?_⟩
    cases t with
    | none => simp [S.lift_first_mate C,hcross,ha,hb]
    | some t =>
      rw [S.lift_first_adj C t,h t]
      simp only [Option.some.injEq,Option.some_ne_none,or_false]
      exact ⟨fun ht => ht.1.resolve_right (fun e => hb (e ▸ ht.2)),fun e => ⟨Or.inl e,e.symm ▸ ha⟩⟩
  · refine ⟨some b,none,Option.some_ne_none _,fun t => ?_⟩
    cases t with
    | none => simp [S.lift_first_mate C,hcross,ha,hb]
    | some t =>
      rw [S.lift_first_adj C t,h t]
      simp only [Option.some.injEq,Option.some_ne_none,or_false]
      exact ⟨fun ht => ht.1.resolve_left (fun e => ha (e ▸ ht.2)),fun e => ⟨Or.inr e,e.symm ▸ hb⟩⟩
  · exact (hone.elim ha hb).elim

private theorem lift_has_two_neighbours
    [Finite U]
    (hC : ∀ x ∈ C.verts, ∃ y z, y ≠ z ∧ ∀ t, C.Adj x t ↔ t = y ∨ t = z)
    (x : Option U) (hx : x ∈ (S.lift C).verts) :
    ∃ y z, y ≠ z ∧ ∀ t, (S.lift C).Adj x t ↔ t = y ∨ t = z := by
  classical
  cases x with
  | none =>
    let e := Equiv.swap (none : Option U) (some v)
    have he : e (some v) = none := Equiv.swap_apply_right _ _
    have hm : some v ∈ (S.flip.lift C).verts :=
      (S.flip_lift_vert_iff C).mpr (he.symm ▸ hx)
    obtain ⟨a,b,hab,hadj⟩ := S.flip.lift_has_two_neighbours_first C hC hm
    refine ⟨e a,e b,e.injective.ne hab,fun t => ?_⟩
    have hi (x : Option U) : e (e x) = x := Equiv.swap_apply_self _ _ _
    have ht := S.flip_lift_adj_iff C (a := some v) (b := e t)
    rw [show Equiv.swap none (some v) (some v) = none from he,
      show Equiv.swap none (some v) (e t) = t from hi t] at ht
    exact ht.symm.trans ((hadj (e t)).trans
      ⟨fun h => h.imp (fun h => (hi t).symm.trans (congrArg e h)) (fun h => (hi t).symm.trans (congrArg e h)),
        fun h => h.imp (fun h => (congrArg e h).trans (hi a)) (fun h => (congrArg e h).trans (hi b))⟩)
  | some x =>
    by_cases he : x = v
    · subst x
      exact S.lift_has_two_neighbours_first C hC hx
    · obtain ⟨a,b,hab,hadj⟩ := hC x (S.lift_project_mem C hx)
      have hne : S.endpoint a x ≠ S.endpoint b x := fun h => hab
        ((ExpansionProjection.projected_endpoint S a x).symm.trans
          ((congrArg (fun z : Option U => z.getD v) h).trans
            (ExpansionProjection.projected_endpoint S b x)))
      refine ⟨_,_,hne,fun t => (S.lift_adj_at_unchanged C he t).trans ?_⟩
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ((hadj w).mp hw).imp (congrArg (fun r => S.endpoint r x))
          (congrArg (fun r => S.endpoint r x))
      · rintro (rfl | rfl)
        · exact ⟨a,(hadj a).mpr (Or.inl rfl),rfl⟩
        · exact ⟨b,(hadj b).mpr (Or.inr rfl),rfl⟩

end Split

private theorem isCircuit_of_two_neighbours [Finite U] {C : F.Subgraph} (hc : C.coe.Connected)
    (hC : ∀ x ∈ C.verts, ∃ y z, y ≠ z ∧ ∀ t, C.Adj x t ↔ t = y ∨ t = z) : IsCircuit C := by
  classical
  let inst : C.coe.LocallyFinite := fun _ => Fintype.ofFinite _
  have hdeg (x : C.verts) : (C.coe.neighborSet x).ncard = 2 := by
    obtain ⟨y,z,hyz,h⟩ := hC x.val x.property
    let y' : C.verts := ⟨y,((h y).mpr (Or.inl rfl)).snd_mem⟩
    let z' : C.verts := ⟨z,((h z).mpr (Or.inr rfl)).snd_mem⟩
    have he : C.coe.neighborSet x = {y',z'} := by
      ext t
      exact (h t.val).trans
        ⟨fun h => h.imp Subtype.ext Subtype.ext,fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    rw [he,Set.ncard_pair (fun h => hyz (congrArg Subtype.val h))]
  have hnt : Nontrivial C.verts := by
    obtain ⟨x⟩ := hc.nonempty
    obtain ⟨y,_,_,hy⟩ := hC x.val x.property
    have hxy : C.Adj x.val y := (hy y).mpr (Or.inl rfl)
    exact ⟨⟨x,⟨y,hxy.snd_mem⟩,fun h => (C.adj_sub hxy).ne (congrArg Subtype.val h)⟩⟩
  have hcyc : ¬ C.coe.IsAcyclic := by
    intro h
    have htree : C.coe.IsTree := ⟨hc,h⟩
    obtain ⟨x,_,_,hd,_⟩ := htree.exists_ne_and_degree_eq_one
    have he := hdeg x
    rw [SimpleGraph.ncard_neighborSet,hd] at he
    omega
  unfold SimpleGraph.IsAcyclic at hcyc
  push Not at hcyc
  obtain ⟨x,p,hp⟩ := hcyc
  have hclosed {a : C.verts} (ha : a ∈ p.toSubgraph.verts) :
      p.toSubgraph.neighborSet a = C.coe.neighborSet a := by
    exact Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset a) (by
      rw [hdeg a,hp.ncard_neighborSet_toSubgraph_eq_two ((Walk.mem_verts_toSubgraph p).mp ha)])
  have hwalk {a b : C.verts} (q : C.coe.Walk a b) (ha : a ∈ p.toSubgraph.verts) :
      b ∈ p.toSubgraph.verts := by
    induction q with
    | nil => exact ha
    | @cons a c b h q ih =>
      have h' : c ∈ C.coe.neighborSet a := h
      have hm : c ∈ p.toSubgraph.neighborSet a := (hclosed ha).symm ▸ h'
      exact ih (show p.toSubgraph.Adj a c from hm).snd_mem
  have hall (t : C.verts) : t ∈ p.toSubgraph.verts := by
    obtain ⟨q⟩ := hc.preconnected x t
    exact hwalk q p.start_mem_verts_toSubgraph
  let f : C.coe →g F := ⟨Subtype.val,fun {_ _} h => C.adj_sub h⟩
  refine ⟨x.val,p.map f,hp.map Subtype.val_injective,?_⟩
  rw [Walk.toSubgraph_map]
  apply Subgraph.ext
  · ext t
    constructor
    · rintro ⟨s,_,rfl⟩
      exact s.property
    · intro ht
      exact ⟨⟨t,ht⟩,hall ⟨t,ht⟩,rfl⟩
  · funext s t
    apply propext
    constructor
    · rintro ⟨a,b,hab,rfl,rfl⟩
      exact p.toSubgraph.adj_sub hab
    · intro he
      let a : C.verts := ⟨s,he.fst_mem⟩
      let b : C.verts := ⟨t,he.snd_mem⟩
      have h' : b ∈ C.coe.neighborSet a := he
      have hm : b ∈ p.toSubgraph.neighborSet a := (hclosed (hall a)).symm ▸ h'
      exact ⟨a,b,hm,rfl,rfl⟩

/-- The lift of a facial circuit through one split is again a circuit. -/
theorem Split.lift_isCircuit [Finite U] {v : U} (S : Split F v) {C : F.Subgraph}
    (hC : IsCircuit C) : IsCircuit (S.lift C) := by
  have h := exists_two_disk_neighbours hC
  have hc : C.coe.Connected := by
    obtain ⟨_,p,_,rfl⟩ := hC
    exact SimpleGraph.Subgraph.connected_iff'.mp p.toSubgraph_connected
  have hi : ∀ a ∈ C.verts, ∃ b, C.Adj a b := by
    intro a ha
    obtain ⟨b,_,_,hadj⟩ := h a ha
    exact ⟨b,(hadj b).mpr (Or.inl rfl)⟩
  obtain ⟨P,_⟩ := S.tracks_lift C hi
  exact isCircuit_of_two_neighbours (P.connected_graph hc) (S.lift_has_two_neighbours C h)

/-- Every lifted facial circuit of a conforming expansion is a circuit. -/
theorem circuits_of_conforming_expansion {A B : GraphWithDisks} [Finite A.Vertex]
    (h : Relation.ReflTransGen ConformingStep A B) (hA : ∀ C ∈ A.disks, IsCircuit C) :
    Finite B.Vertex ∧ ∀ C ∈ B.disks, IsCircuit C := by
  induction h with
  | refl => exact ⟨inferInstance,hA⟩
  | tail _ h ih =>
    obtain ⟨v,S,_,rfl⟩ := h
    have := ih.1
    refine ⟨inferInstance,?_⟩
    rintro _ ⟨C,hC,rfl⟩
    exact S.lift_isCircuit (ih.2 C hC)

end Paper2.Surfaces.HegdeThomas
