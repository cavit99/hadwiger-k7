module

public import Paper2.ExtHT2018.ProjectionTrees

/-! Separate a vertex from a connected subset of a tree by one edge. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V : Type} {T : SimpleGraph V}

private theorem crossing_edge_of_walk {C : Set V} {a b : V} (p : T.Walk a b)
    (ha : a ∉ C) (hb : b ∈ C) :
    ∃ u ∉ C, ∃ v ∈ C, T.Adj u v ∧ s(u,v) ∈ p.edges := by
  induction p with
  | nil => exact (ha hb).elim
  | @cons a c b h p ih =>
    by_cases hc : c ∈ C
    · exact ⟨a,ha,c,hc,h,List.Mem.head _⟩
    · obtain ⟨u,hu,v,hv,he,hm⟩ := ih hc hb
      exact ⟨u,hu,v,hv,he,List.mem_cons_of_mem _ hm⟩

/-- Every connected vertex set of a tree lies on one side of
an edge cut separating it from any specified outside vertex. -/
theorem exists_tree_cut (hT : T.IsTree) {C : Set V} (hC : (T.induce C).Connected)
    {x : V} (hx : x ∉ C) :
    ∃ L : Set V, C ⊆ L ∧ x ∉ L ∧ (T.induce L).Connected ∧
      (T.induce Lᶜ).Connected ∧
      ∃ u ∈ L, ∃ v ∈ Lᶜ, T.Adj u v ∧
        ∀ ⦃a b⦄, a ∈ L → b ∈ Lᶜ → T.Adj a b → a = u ∧ b = v := by
  classical
  obtain ⟨⟨w,hw⟩⟩ := hC.nonempty
  obtain ⟨p,hp⟩ := hT.connected.exists_isPath x w
  obtain ⟨v,hv,u,hu,hed,hep⟩ := crossing_edge_of_walk p hx hw
  let D := T.deleteEdges {s(u,v)}
  let A := D.connectedComponentMk u
  let B := D.connectedComponentMk v
  have hbridge := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.2 hed.symm)
  have huA : u ∈ A.supp := rfl
  have hvB : v ∈ B.supp := rfl
  have hvA : v ∉ A.supp := fun h => hbridge (A.reachable_of_mem_supp huA h)
  have hsub : C ⊆ A.supp := by
    let f : T.induce C →g D := ⟨Subtype.val, fun {a b} h => by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨h,fun he => ?_⟩
      rcases Sym2.eq_iff.mp he with ⟨_,he⟩ | ⟨he,_⟩
      · exact hv (he ▸ b.property)
      · exact hv (he ▸ a.property)⟩
    intro a ha
    have h := (hC.preconnected ⟨u,hu⟩ ⟨a,ha⟩).map f
    exact ConnectedComponent.sound h.symm
  have hout : x ∉ A.supp := by
    intro h
    obtain ⟨q,hq⟩ := reachable_deleteEdges_iff_exists_walk.mp (A.reachable_of_mem_supp h (hsub hw))
    let r := q.toPath
    have hi := hT.2.subsingleton_path x w
    have he : (⟨p,hp⟩ : T.Path x w) = r := Subsingleton.elim _ _
    have he' : p = r.val := congrArg Subtype.val he
    have hes : s(u,v) ∈ p.edges := Sym2.eq_swap ▸ hep
    exact hq (q.edges_toPath_subset_edges (he' ▸ hes))
  have hcover : ∀ z, z ∈ A.supp ∨ z ∈ B.supp := by
    have aux {w z : V} (q : T.Walk w z) (hw : w ∈ A.supp ∨ w ∈ B.supp) :
        z ∈ A.supp ∨ z ∈ B.supp := by
      induction q with
      | nil => exact hw
      | @cons a b c h q ih =>
        apply ih
        by_cases he : s(a,b) = s(u,v)
        · rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩ | ⟨_,rfl⟩
          · exact Or.inr hvB
          · exact Or.inl huA
        · have h' : D.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨h,he⟩
          exact hw.imp (fun ha => A.mem_supp_of_adj_mem_supp ha h') (fun hb => B.mem_supp_of_adj_mem_supp hb h')
    intro z
    obtain ⟨q⟩ := hT.connected.preconnected u z
    exact aux q (Or.inl huA)
  have hcomp : A.suppᶜ = B.supp := by
    ext z
    refine ⟨fun h => (hcover z).resolve_left h,fun hz h => ?_⟩
    exact hbridge ((A.reachable_of_mem_supp huA h).trans (B.reachable_of_mem_supp hz hvB))
  have hconn (E : D.ConnectedComponent) : (T.induce E.supp).Connected := by
    refine E.connected_toSimpleGraph.mono (fun a b h => ?_)
    have h' : D.Adj a.val b.val := h
    exact (SimpleGraph.deleteEdges_adj.mp h').1
  refine ⟨A.supp,hsub,hout,hconn A,hcomp.symm ▸ hconn B,u,huA,v,hvA,hed.symm,?_⟩
  intro a b ha hb h
  have he : s(a,b) = s(u,v) := by
    by_contra hn
    exact hb (A.mem_supp_of_adj_mem_supp ha (SimpleGraph.deleteEdges_adj.mpr ⟨h,hn⟩))
  rcases Sym2.eq_iff.mp he with h | ⟨rfl,_⟩
  · exact h
  · exact (hvA ha).elim

end Paper2.Surfaces.HegdeThomas
