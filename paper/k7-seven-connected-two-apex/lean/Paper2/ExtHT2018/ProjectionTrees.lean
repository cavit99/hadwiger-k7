module

public import Paper2.ExtHT2018.ExpansionProjection

/-! Fibres of conforming expansions are induced trees. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.ExpansionProjection

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

/-- A projection with unique contacts over the edges of an acyclic graph
cannot create a cycle that visits distinct fibres. -/
theorem acyclic_of_unique_contacts (f : V → U)
    (hmap : ∀ ⦃x y⦄, H.Adj x y → f x ≠ f y → F.Adj (f x) (f y))
    (hunique : ∀ ⦃x y x' y'⦄, H.Adj x y → H.Adj x' y' →
      f x = f x' → f y = f y' → f x ≠ f y → x = x' ∧ y = y')
    (hF : F.IsAcyclic) (hFib : ∀ a, (H.induce {x | f x = a}).IsAcyclic) : H.IsAcyclic := by
  have hedge {x y : V} (h : H.Adj x y) (hne : f x ≠ f y) : H.IsBridge s(x,y) := by
    apply isBridge_iff.mpr
    intro hReach
    have bridge := isAcyclic_iff_forall_adj_isBridge.mp hF (hmap h hne)
    apply isBridge_iff.mp bridge
    have lift {u v : V} (p : (H.deleteEdges {s(x,y)}).Walk u v) :
        (F.deleteEdges {s(f x,f y)}).Reachable (f u) (f v) := by
      induction p with
      | nil => exact Reachable.rfl
      | @cons u w v hw p ih =>
        by_cases he : f u = f w
        · exact he.symm ▸ ih
        · have hw' := SimpleGraph.deleteEdges_adj.mp hw
          have hd : (F.deleteEdges {s(f x,f y)}).Adj (f u) (f w) := by
            refine SimpleGraph.deleteEdges_adj.mpr ⟨hmap hw'.1 he,?_⟩
            intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨ha,hb⟩ | ⟨ha,hb⟩
            · obtain ⟨rfl,rfl⟩ := hunique hw'.1 h ha hb he
              exact hw'.2 rfl
            · obtain ⟨rfl,rfl⟩ := hunique hw'.1 h.symm ha hb he
              exact hw'.2 Sym2.eq_swap
          exact hd.reachable.trans ih
    obtain ⟨p⟩ := hReach
    exact lift p
  have support_fibre {x y : V} (p : H.Walk x y)
      (h : ∀ ⦃u v⦄, s(u,v) ∈ p.edges → f u = f v) :
      ∀ z ∈ p.support, f z = f x := by
    induction p with
    | nil =>
      simp
    | @cons u w v hw p ih =>
      intro z hz
      rw [Walk.support_cons,List.mem_cons] at hz
      rcases hz with rfl | hz
      · rfl
      · exact (ih (fun {_ _} he => h (List.mem_cons_of_mem _ he)) z hz).trans
          (h (List.Mem.head _)).symm
  intro v p hp
  have hs := support_fibre p (fun {u w} he => by
    by_contra hn
    exact (hedge (p.adj_of_mem_edges he) hn).notMem_edges_of_isCycle hp he)
  let q := p.induce {x | f x = f v} hs
  apply hFib (f v) q
  apply (Walk.isCycle_map_iff_of_injective (f := (Embedding.induce {x | f x = f v}).toHom)
    Subtype.val_injective).mp
  exact (Walk.map_induce p hs).symm ▸ hp

private theorem acyclic_of_card_le_two {X : Type} [Fintype X] (G : SimpleGraph X)
    (hcard : Fintype.card X ≤ 2) : G.IsAcyclic := by
  intro _ p hp
  have h := hp.isPath_tail.length_lt
  have hl := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  have ht := Walk.length_tail p
  omega

private theorem acyclic_split_fibre {v : U} (S : Split F v) (a : U) :
    (S.graph.induce {x : Option U | x.getD v = a}).IsAcyclic := by
  classical
  let X := {x : Option U // x.getD v = a}
  let e : X ↪ Bool := ⟨(fun x => x.val.isSome),by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ hxy
    cases x <;> cases y
    · rfl
    · cases hxy
    · cases hxy
    · exact Subtype.ext (congrArg some (hx.trans hy.symm))⟩
  let inst : Fintype {x : Option U // x.getD v = a} := Fintype.ofInjective e e.injective
  have hcard : Fintype.card X ≤ 2 := by
    simpa using Fintype.card_le_of_injective e e.injective
  exact @acyclic_of_card_le_two X inst _ hcard

/-- Refining a tree fibre by one vertex split still gives a tree fibre. -/
theorem acyclic_comp_split {B : Type} {G : SimpleGraph B} (P : ExpansionProjection F G)
    (hP : ∀ a, (G.induce {z | P.project z = a}).IsAcyclic)
    {v : B} (S : Split G v) (a : U) :
    (S.graph.induce {z | P.project (z.getD v) = a}).IsAcyclic := by
  let X := {z : Option B | P.project (z.getD v) = a}
  let f (x : X) : {z // P.project z = a} := ⟨x.val.getD v,x.property⟩
  let Q := ExpansionProjection.ofSplit S
  refine acyclic_of_unique_contacts f ?_ ?_ (hP a) ?_
  · exact fun {_ _} h hn => Q.adj_of_ne h (fun he => hn (Subtype.ext he))
  · intro x y x' y' h h' hx hy hn
    obtain ⟨he,he'⟩ := Q.unique_contact h h' (congrArg Subtype.val hx)
      (congrArg Subtype.val hy) (fun he => hn (Subtype.ext he))
    exact ⟨Subtype.ext he,Subtype.ext he'⟩
  · intro b
    let i (x : {z : X // f z = b}) : {z : Option B // z.getD v = b.val} :=
      ⟨x.val.val,congrArg Subtype.val x.property⟩
    let g : (S.graph.induce X).induce {x | f x = b} →g
        S.graph.induce {z | z.getD v = b.val} := ⟨i,fun {_ _} h => h⟩
    apply (acyclic_split_fibre S b.val).comap g
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    have h : (i x).val = (i y).val := congrArg Subtype.val he
    exact h

end Paper2.Surfaces.HegdeThomas.ExpansionProjection

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph

/-- Each original vertex expands to an induced tree. The projection also
identifies the unique surviving edge over each original edge. -/
theorem exists_expansionProjection_trees {A B : GraphWithDisks}
    (h : Relation.ReflTransGen ConformingStep A B) :
    ∃ P : ExpansionProjection A.graph B.graph,
      ∀ a, (B.graph.induce {x | P.project x = a}).IsTree := by
  induction h with
  | refl =>
    let P := ExpansionProjection.refl A.graph
    refine ⟨P,fun a => ⟨P.connected a,?_⟩⟩
    apply isAcyclic_iff_forall_adj_isBridge.mpr
    intro x y h
    exact (h.ne (Subtype.ext (x.property.trans y.property.symm))).elim
  | tail _ h ih =>
    obtain ⟨v,S,_,rfl⟩ := h
    obtain ⟨P,hP⟩ := ih
    let Q := P.comp (ExpansionProjection.ofSplit S)
    exact ⟨Q,fun a => ⟨Q.connected a,P.acyclic_comp_split (fun z => (hP z).2) S a⟩⟩

end Paper2.Surfaces.HegdeThomas
