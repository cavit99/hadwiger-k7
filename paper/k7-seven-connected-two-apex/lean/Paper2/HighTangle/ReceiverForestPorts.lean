module

public import Paper2.HighTangle.ReceiverForest
import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V}

private theorem reachable_after_deleting_outside_edge {W : Set V} (conn : (G.induce W).Connected)
    {p x y : V} (hp : p ∉ W) (hx : x ∈ W) (hy : y ∈ W) :
    (G.deleteEdges {s(p, x)}).Reachable x y := by
  let j : G.induce W →g G.deleteEdges {s(p, x)} := ⟨Subtype.val, by
    intro u v edge
    apply deleteEdges_adj.2
    refine ⟨edge, ?_⟩
    rw [mem_singleton_iff]
    intro same
    rcases Sym2.eq_iff.1 same with ⟨eq, _⟩ | ⟨_, eq⟩
    · exact hp (eq ▸ u.2)
    · exact hp (eq ▸ v.2)⟩
  exact (conn.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map j

/-- Each external contact of a connected subtree sees a different
original leaf beyond that contact. In particular, cutting a witness
tree with at most five leaves gives at most five ports on the
component retained on the obstruction side. -/
theorem boundary_count_le_reachable_leaves [Finite V] (forest : G.IsAcyclic)
    {W : Set V} (conn : (G.induce W).Connected) :
    (boundary G W).ncard ≤ {y | Paper2.degree G y = 1 ∧ ∃ x ∈ W, G.Reachable x y}.ncard := by
  classical
  have contact (p : boundary G W) : ∃ x ∈ W, G.Adj p.val x := by
    obtain ⟨_, x, hx, edge⟩ := p.2
    exact ⟨x, hx, edge⟩
  choose anchor hx adj using contact
  let H (p : boundary G W) := G.deleteEdges {s(p.val, anchor p)}
  let comp (p : boundary G W) := (H p).connectedComponentMk p.val
  have root (p : boundary G W) : p.val ∈ (comp p).supp := rfl
  have off (p : boundary G W) (y : V) (hy : y ∈ (comp p).supp) : y ∉ W := by
    intro hw
    have fromP : (H p).Reachable p.val y := (ConnectedComponent.exact hy).symm
    have back := (reachable_after_deleting_outside_edge conn p.2.1 (hx p) hw).symm
    have bridge := isAcyclic_iff_forall_adj_isBridge.1 forest (adj p)
    exact isBridge_iff.1 bridge (fromP.trans back)
  have leaf (p : boundary G W) : ∃ y ∈ (comp p).supp, Paper2.degree G y = 1 := by
    let C := (comp p).supp
    let p' : C := ⟨p.val, root p⟩
    by_cases more : ∃ y : C, y ≠ p'
    · obtain ⟨y, hy⟩ := more
      let _ : Nontrivial C := ⟨y, p', hy⟩
      let _ : ((H p).induce C).LocallyFinite := fun _ => Fintype.ofFinite _
      have tree : ((H p).induce C).IsTree :=
        (forest.anti (deleteEdges_le _)).isTree_connectedComponent (comp p)
      obtain ⟨a, b, hab, ha, hb⟩ := tree.exists_ne_and_degree_eq_one
      have other : ∃ y : C, y ≠ p' ∧ ((H p).induce C).degree y = 1 := by
        by_cases h : a = p'
        · exact ⟨b, fun e => hab (h.trans e.symm), hb⟩
        · exact ⟨a, h, ha⟩
      obtain ⟨z, hz, hdeg⟩ := other
      have label : z.val ≠ p.val := fun h => hz (Subtype.ext h)
      have keep (v : V) (e : G.Adj z.val v) : (H p).Adj z.val v := by
        apply deleteEdges_adj.2
        refine ⟨e, fun h => ?_⟩
        rcases Sym2.eq_iff.1 (mem_singleton_iff.1 h) with ⟨left, _⟩ | ⟨right, _⟩
        · exact label left
        · exact off p z.val z.2 (right.symm ▸ hx p)
      have exactNbr : G.neighborSet z.val = Subtype.val '' ((H p).induce C).neighborSet z := by
        refine subset_antisymm ?_ ?_
        · intro v e
          have newEdge := keep v e
          have vC : v ∈ C := (ConnectedComponent.sound newEdge.reachable).symm.trans z.2
          exact ⟨⟨v, vC⟩, newEdge, rfl⟩
        · rintro _ ⟨v, hv, rfl⟩
          exact deleteEdges_le _ (show (H p).Adj z.val v.val from hv)
      refine ⟨z.val, z.2, ?_⟩
      rw [Paper2.degree, exactNbr, ncard_image_of_injective _ Subtype.val_injective]
      rw [SimpleGraph.ncard_neighborSet]
      exact hdeg
    · have only : G.neighborSet p.val = {anchor p} := by
        refine subset_antisymm ?_ ?_
        · intro z hz
          by_contra absent
          have e : (H p).Adj p.val z := deleteEdges_adj.2 ⟨hz, fun eq =>
            absent (by rcases Sym2.eq_iff.1 (mem_singleton_iff.1 eq) with ⟨_, h⟩ | ⟨h, _⟩
                       · exact h
                       · exact (p.2.1 (h.symm ▸ hx p)).elim)⟩
          have hC : z ∈ C := (ConnectedComponent.sound e.reachable).symm.trans (root p)
          exact more ⟨⟨z, hC⟩, fun eq => hz.ne (congrArg Subtype.val eq).symm⟩
        · rw [singleton_subset_iff]
          exact adj p
      exact ⟨p.val, root p, by rw [Paper2.degree, only, ncard_singleton]⟩
  choose tip reachTip tipDegree using leaf
  have route (p : boundary G W) : (G.induce Wᶜ).Reachable ⟨p.val, p.2.1⟩
      ⟨tip p, off p (tip p) (reachTip p)⟩ := by
    have fromP := (ConnectedComponent.exact (reachTip p)).symm
    obtain ⟨P⟩ := fromP
    let Q := P.map (SimpleGraph.Hom.ofLE (deleteEdges_le _))
    have avoids (v : V) (hv : v ∈ Q.support) : v ∈ Wᶜ := by
      rw [Walk.support_map] at hv
      obtain ⟨u, hu, eq⟩ := List.mem_map.1 hv
      have rootTo := ConnectedComponent.sound (show (H p).Reachable p.val u from ⟨P.takeUntil u hu⟩)
      exact eq ▸ off p u rootTo.symm
    exact ⟨Q.induce Wᶜ avoids⟩
  have inj : Function.Injective tip := by
    intro p q eq
    by_contra hne
    let into : G.induce Wᶜ →g H p := ⟨Subtype.val, by
      intro a b e
      apply deleteEdges_adj.2
      refine ⟨e, fun h => ?_⟩
      rcases Sym2.eq_iff.1 (mem_singleton_iff.1 h) with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact b.2 (hb.symm ▸ hx p)
      · exact a.2 (ha.symm ▸ hx p)⟩
    have pTo : (H p).Reachable p.val (tip p) := (route p).map into
    have qTo : (H p).Reachable q.val (tip q) := (route q).map into
    have e : (H p).Adj q.val (anchor q) := deleteEdges_adj.2 ⟨adj q, fun he => by
      rcases Sym2.eq_iff.1 (mem_singleton_iff.1 he) with ⟨left, _⟩ | ⟨right, _⟩
      · exact hne (Subtype.ext left.symm)
      · exact q.2.1 (right.symm ▸ hx p)⟩
    have via := pTo.trans ((eq.symm ▸ qTo).symm.trans e.reachable)
    exact off p (anchor q) (ConnectedComponent.sound via).symm (hx q)
  have into (p : boundary G W) :
      tip p ∈ {y | Paper2.degree G y = 1 ∧ ∃ x ∈ W, G.Reachable x y} :=
    ⟨tipDegree p, anchor p, hx p, (adj p).symm.reachable.trans
      ((ConnectedComponent.exact (reachTip p)).symm.mono (deleteEdges_le _))⟩
  let f : boundary G W ↪ {y | Paper2.degree G y = 1 ∧ ∃ x ∈ W, G.Reachable x y} :=
    ⟨fun p => ⟨tip p, into p⟩, fun _ _ he => inj (congrArg Subtype.val he)⟩
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f f.injective

end Paper2.HighTangle
