module

public import Paper2.TreeContraction

/-! Partitioning a branch tree by its marked edge contacts. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V I : Type} {T : SimpleGraph V}

/-- The shore containing `v` after deleting the edge `uv`. -/
def treeShore (T : SimpleGraph V) (u v : V) : Set V :=
  {x | (T.deleteEdges {s(u, v)}).Reachable v x}

theorem treeShore_connected (T : SimpleGraph V) (u v : V) :
    (T.induce (treeShore T u v)).Connected := by
  let H := T.deleteEdges {s(u, v)}
  let C := H.connectedComponentMk v
  have he : C.supp = treeShore T u v := by
    ext x
    exact ⟨fun h => (ConnectedComponent.exact h).symm,
      fun h => ConnectedComponent.sound h.symm⟩
  rw [← he]
  exact C.connected_toSimpleGraph.mono (fun _ _ h => (deleteEdges_le _ : H ≤ T) h)

theorem treeShore_cover (hT : T.Connected) (u v : V) :
    treeShore T v u ∪ treeShore T u v = univ := by
  let H := T.deleteEdges {s(u, v)}
  let covered (x : V) := H.Reachable u x ∨ H.Reachable v x
  have extend {a b : V} (hab : T.Adj a b) (ha : covered a) : covered b := by
    classical
    by_cases h : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr Reachable.rfl
      · exact Or.inl Reachable.rfl
    · have ab : H.Adj a b := deleteEdges_adj.mpr ⟨hab, h⟩
      exact ha.imp (fun h => h.trans ab.reachable) (fun h => h.trans ab.reachable)
  have follows {a b : V} (p : T.Walk a b) (ha : covered a) : covered b := by
    induction p with
    | nil => exact ha
    | cons hab _ ih => exact ih (extend hab ha)
  apply eq_univ_of_forall
  intro x
  obtain ⟨p⟩ := hT u x
  have hs : s(v, u) = s(u, v) := Sym2.eq_swap
  rcases follows p (Or.inl Reachable.rfl) with h | h
  · exact Or.inl (show (T.deleteEdges {s(v, u)}).Reachable u x by rwa [hs])
  · exact Or.inr h

private theorem edge_disconnects (hT : T.IsTree) {u v : V} (h : T.Adj u v) :
    ¬ (T.deleteEdges {s(u, v)}).Reachable u v :=
  SimpleGraph.isBridge_iff.mp
    (isAcyclic_iff_forall_isBridge.mp hT.isAcyclic (T.mem_edgeSet.mpr h))

theorem treeShore_disjoint (hT : T.IsTree) {u v : V} (h : T.Adj u v) :
    Disjoint (treeShore T v u) (treeShore T u v) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hx' : (T.deleteEdges {s(u, v)}).Reachable u x := by
    simpa only [treeShore, mem_ofPred_eq, show s(v, u) = s(u, v) from Sym2.eq_swap] using hx
  exact edge_disconnects hT h (hx'.trans hy.symm)

private theorem dist_of_mem_treeShore (hT : T.IsTree) {u v x : V} (h : T.Adj u v)
    (hx : x ∈ treeShore T u v) : T.dist x u = T.dist x v + 1 := by
  have hxu : ¬ (T.deleteEdges {s(u, v)}).Reachable x u :=
    fun hr => edge_disconnects hT h (hr.symm.trans hx.symm)
  obtain ⟨p, hp, hlenp⟩ := hT.connected.exists_path_of_dist x v
  obtain ⟨q, hq, hlenq⟩ := hT.connected.exists_path_of_dist x u
  have hqv := q.snd_mem_support_of_mem_edges (q.mem_edges_of_not_reachable_deleteEdges hxu)
  rw [← hlenp, ← hlenq, hT.isAcyclic.path_concat hp hq h.symm hqv, Walk.length_concat]

private theorem mem_treeShore_of_mem_path_edges (hT : T.IsTree)
    {u v x : V} {p : T.Walk u x} (hp : p.IsPath) (he : s(u, v) ∈ p.edges) :
    x ∈ treeShore T u v := by
  classical
  have hx : x ∈ treeShore T v u ∪ treeShore T u v := by
    rw [treeShore_cover hT.connected]
    exact mem_univ _
  apply hx.resolve_left
  intro hx'
  have hreach : (T.deleteEdges {s(u, v)}).Reachable u x := by
    simpa only [treeShore, mem_ofPred_eq, show s(v, u) = s(u, v) from Sym2.eq_swap] using hx'
  obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hreach
  have heq := (hT.existsUnique_path u x).unique hp q.bypass_isPath
  exact hq (q.edges_bypass_subset_edges (heq ▸ he))

/-- Either an edge separates two marked contacts from two others, or
all contacts can be reached by paths meeting only at a common centre.
Different marks are allowed to name the same vertex. -/
theorem tree_contact_split_or_arms [Finite I] (hT : T.IsTree) (port : I → V) :
    (∃ u v, T.Adj u v ∧ 2 ≤ {i | port i ∈ treeShore T v u}.ncard ∧
      2 ≤ {i | port i ∈ treeShore T u v}.ncard) ∨
    ∃ c : V, ∃ arm : ∀ i, T.Walk c (port i),
      (∀ i, (arm i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (arm i).support, x ∈ (arm j).support → x = c := by
  classical
  by_cases hsplit : ∃ u v, T.Adj u v ∧ 2 ≤ {i | port i ∈ treeShore T v u}.ncard ∧
      2 ≤ {i | port i ∈ treeShore T u v}.ncard
  · exact Or.inl hsplit
  · apply Or.inr
    let _ := Fintype.ofFinite I
    let cost (c : V) := ∑ i, T.dist (port i) c
    have hex : ∃ n : ℕ, ∃ c, cost c = n := by
      obtain ⟨c⟩ := hT.connected.nonempty
      exact ⟨cost c, c, rfl⟩
    obtain ⟨c, hc⟩ := Nat.find_spec hex
    have hmin (v : V) : cost c ≤ cost v := hc.symm ▸ Nat.find_min' hex ⟨v, rfl⟩
    have hsmall {v : V} (hcv : T.Adj c v) : {i | port i ∈ treeShore T c v}.ncard ≤ 1 := by
      by_contra! hn
      have hsmall' : {i | port i ∈ treeShore T v c}.ncard ≤ 1 := by
        by_contra! h
        exact hsplit ⟨c, v, hcv, h, hn⟩
      have hterm (i : I) :
          T.dist (port i) c + (if port i ∈ treeShore T v c then 1 else 0) =
            T.dist (port i) v + (if port i ∈ treeShore T c v then 1 else 0) := by
        have h : port i ∈ treeShore T v c ∪ treeShore T c v :=
          treeShore_cover hT.connected c v ▸ mem_univ _
        rcases h with hl | hr
        · have hr' : port i ∉ treeShore T c v :=
            fun h => Set.disjoint_left.mp (treeShore_disjoint hT hcv) hl h
          simp [hl, hr', dist_of_mem_treeShore hT hcv.symm hl]
        · have hl' : port i ∉ treeShore T v c :=
            fun h => Set.disjoint_left.mp (treeShore_disjoint hT hcv) h hr
          simp [hr, hl', dist_of_mem_treeShore hT hcv hr]
      have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl (fun i _ => hterm i)
      have hcount (A : Set V) :
          (∑ i : I, if port i ∈ A then 1 else 0) = {i | port i ∈ A}.ncard := by
        rw [Finset.sum_boole, Set.ncard_eq_toFinset_card]
        have he : Finset.univ.filter (fun i : I => port i ∈ A) = {i | port i ∈ A}.toFinite.toFinset := by
          ext i
          simp
        exact congrArg Finset.card he
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcount, hcount] at hsum
      have hm := hmin v
      change cost c + _ = cost v + _ at hsum
      omega
    have exArm (i : I) : ∃ p : T.Walk c (port i), p.IsPath := by
      obtain ⟨p, hp, _⟩ := hT.existsUnique_path c (port i)
      exact ⟨p, hp⟩
    choose arm hp using exArm
    refine ⟨c, arm, hp, ?_⟩
    intro i j hij x hxi hxj
    by_contra hxc
    let p := (arm i).takeUntil x hxi
    let q := (arm j).takeUntil x hxj
    have he : p = q := (hT.existsUnique_path c x).unique ((hp i).takeUntil hxi) ((hp j).takeUntil hxj)
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hxc)
    have adj : T.Adj c p.snd := p.adj_snd hnil
    have heP : s(c, p.snd) ∈ p.edges := p.mk_start_snd_mem_edges hnil
    have hi := mem_treeShore_of_mem_path_edges hT (hp i)
      ((arm i).edges_takeUntil_subset_edges hxi heP)
    have heQ : s(c, p.snd) ∈ q.edges := by rwa [← he]
    have hj := mem_treeShore_of_mem_path_edges hT (hp j)
      ((arm j).edges_takeUntil_subset_edges hxj heQ)
    exact hij ((Set.ncard_le_one_iff_subsingleton.mp (hsmall adj)) hi hj)

end Paper2.Surfaces.HegdeThomas
