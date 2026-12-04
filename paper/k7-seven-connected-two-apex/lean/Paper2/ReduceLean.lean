module

public import Paper2.TreeContraction
public import Paper2.TreeSeparators

@[expose] public section

namespace Paper2

open SimpleGraph GraphMinor TreeContraction

variable {ι V : Type} [Fintype ι] [DecidableEq ι] {G : SimpleGraph V}
variable {a b : ι}

private def collapseVertex (hne : a ≠ b) (x : ι) : {t // t ≠ a} :=
  if h : x = a then ⟨b, hne.symm⟩ else ⟨x, h⟩

omit [Fintype ι] in
private theorem collapse_retained (hne : a ≠ b) (x : {t // t ≠ a}) :
    collapseVertex hne x = x := by simp [collapseVertex, x.2]

omit [Fintype ι] in
private theorem collapse_fibre (hne : a ≠ b) : EdgeFibre (collapseVertex hne) a b := by
  intro u v huv
  have hval := congrArg Subtype.val huv
  by_cases hu : u = a <;> by_cases hv : v = a
  · exact Or.inl (hu.trans hv.symm)
  · exact Or.inr (Or.inl ⟨hu, by simpa [collapseVertex, hu, hv] using hval.symm⟩)
  · exact Or.inr (Or.inr ⟨by simpa [collapseVertex, hu, hv] using hval, hv⟩)
  · exact Or.inl (by simpa [collapseVertex, hu, hv] using hval)

omit [Fintype ι] in
private theorem collapse_merge (hne : a ≠ b) : collapseVertex hne a = collapseVertex hne b := by
  simp [collapseVertex, hne.symm]

private theorem bag_subset_collapse (D : Thomas.TreeDecomp G Set.univ ι) (hne : a ≠ b)
    (hsub : D.bag a ⊆ D.bag b) (x : ι) : D.bag x ⊆ D.bag (collapseVertex hne x).val := by
  by_cases hx : x = a
  · simpa [collapseVertex, hx] using hsub
  · simp [collapseVertex, hx]

omit [DecidableEq ι] in
private theorem bag_inter_at_redirect (D : Thomas.TreeDecomp G Set.univ ι)
    (hab : D.T.Adj a b) (hsub : D.bag a ⊆ D.bag b)
    {x : ι} (hax : D.T.Adj a x) (hx : x ≠ b) :
    D.bag b ∩ D.bag x = D.bag a ∩ D.bag x := by
  have hp : (Walk.cons hab.symm hax.toWalk).IsPath :=
    (Walk.cons_isPath_iff _ _).2 ⟨hax.isPath_toWalk, by simp [hab.ne.symm, Ne.symm hx]⟩
  have ha : Thomas.OnTreePath D.T b x a :=
    (Thomas.onTreePath_iff_mem_treePath D.isTree).2 (by
      rw [← Thomas.eq_treePath D.isTree _ hp]
      simp)
  exact Set.Subset.antisymm
    (fun _ hz => ⟨D.inter_subset_bag ha hz, hz.2⟩)
    (fun _ hz => ⟨hsub hz.1, hz.2⟩)

private theorem adhesion_of_retained_edge (D : Thomas.TreeDecomp G Set.univ ι)
    (hab : D.T.Adj a b) (hsub : D.bag a ⊆ D.bag b)
    {x y : ι} (hxy : D.T.Adj x y) (hkeep : collapseVertex hab.ne x ≠ collapseVertex hab.ne y) :
    D.bag (collapseVertex hab.ne x).val ∩ D.bag (collapseVertex hab.ne y).val =
      D.bag x ∩ D.bag y := by
  by_cases hx : x = a
  · subst x
    have hya := hxy.ne.symm
    have hyb : y ≠ b := fun he => hkeep (he ▸ collapse_merge hab.ne)
    simpa [collapseVertex, hya] using bag_inter_at_redirect D hab hsub hxy hyb
  · by_cases hy : y = a
    · subst y
      have hxb : x ≠ b := fun he => hkeep (he ▸ (collapse_merge hab.ne).symm)
      simpa [collapseVertex, hx, Set.inter_comm] using
        bag_inter_at_redirect D hab hsub hxy.symm hxb
    · simp [collapseVertex, hx, hy]

omit [Fintype ι] in
private theorem retainedEdge_path {T : SimpleGraph ι} (hab : T.Adj a b)
    {x y u v : ι} (he : Thomas.OnTreePathEdge T x y u v)
    (hkeep : collapseVertex hab.ne u ≠ collapseVertex hab.ne v) :
    Thomas.OnTreePathEdge (quotientGraph T (collapseVertex hab.ne))
      (collapseVertex hab.ne x) (collapseVertex hab.ne y)
      (collapseVertex hab.ne u) (collapseVertex hab.ne v) := by
  let f := collapseVertex hab.ne
  let R := T.deleteEdges {s(u, v)}
  let Q := (quotientGraph T f).deleteEdges {s(f u, f v)}
  have hm : f a = f b := collapse_merge hab.ne
  have within {p q : ι} (h : f p = f q) : R.Reachable p q := by
    have hadj : R.Adj a b := by
      refine SimpleGraph.deleteEdges_adj.2 ⟨hab, ?_⟩
      intro hm'
      have he' : s(a, b) = s(u, v) := hm'
      have hf := congrArg (Sym2.map f) he'
      change s(f a, f b) = s(f u, f v) at hf
      rw [hm] at hf
      rcases Sym2.eq_iff.1 hf with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact hkeep (hl.symm.trans hr)
      · exact hkeep (hr.symm.trans hl)
    rcases collapse_fibre hab.ne h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Reachable.rfl
    · exact hadj.reachable
    · exact hadj.symm.reachable
  have lift {p q : ι} (hq : Q.Reachable (f p) (f q)) : R.Reachable p q := by
    obtain ⟨walk⟩ := hq
    have aux {i j : {t // t ≠ a}} (r : Q.Walk i j) (p q : ι)
        (hp : f p = i) (hq : f q = j) : R.Reachable p q := by
      induction r generalizing p q with
      | nil => exact within (hp.trans hq.symm)
      | @cons i j k e r ih =>
        obtain ⟨⟨_, u', v', hu', hv', adj⟩, havoid⟩ := SimpleGraph.deleteEdges_adj.1 e
        have hadj : R.Adj u' v' := by
          refine SimpleGraph.deleteEdges_adj.2 ⟨adj, ?_⟩
          intro he'
          have hf := congrArg (Sym2.map f) (show s(u', v') = s(u, v) from he')
          apply havoid
          change s(i, j) = s(f u, f v)
          simpa only [Sym2.map_mk, hu', hv'] using hf
        exact (within (hp.trans hu'.symm)).trans (hadj.reachable.trans (ih v' q hv' hq))
    exact aux walk p q rfl rfl
  rw [Thomas.onTreePathEdge_iff_not_reachable_deleteEdges] at he ⊢
  exact ⟨quotientGraph_adj he.1 hkeep, fun h => he.2 (lift h)⟩

omit [Fintype ι] in
private theorem incident_retained_edge_on_path {T : SimpleGraph ι} (hT : T.IsTree)
    {x y : ι} (hxa : x ≠ a) (hya : y ≠ a)
    (ha : Thomas.OnTreePath T x y a) :
    ∃ z, z ≠ b ∧ Thomas.OnTreePathEdge T x y a z := by
  obtain ⟨p, q, hp, hq, hpq⟩ := (Thomas.onTreePath_iff_exists_append hT).1 ha
  have hleft : ∃ z, z ≠ a ∧ z ∈ p.support ∧ s(a, z) ∈ p.edges := by
    have hpr : ∃ z, z ≠ a ∧ z ∈ p.reverse.support ∧ s(a, z) ∈ p.reverse.edges := by
      generalize he : p.reverse = pr
      cases pr with
      | nil => exact (hxa rfl).elim
      | @cons a z x e tail => exact ⟨z, e.ne.symm, by simp, by simp⟩
    obtain ⟨z, hza, hz, he⟩ := hpr
    exact ⟨z, hza, by simpa using hz, by simpa using he⟩
  have hright : ∃ z, z ≠ a ∧ z ∈ q.support ∧ s(a, z) ∈ q.edges := by
    cases q with
    | nil => exact (hya rfl).elim
    | @cons a z y e tail => exact ⟨z, e.ne.symm, by simp, by simp⟩
  obtain ⟨u, hua, hu, heu⟩ := hleft
  obtain ⟨v, hva, hv, hev⟩ := hright
  have huv := hpq.ne_of_mem_support_of_append hva hu hv
  have hon (z : ι) (hz : s(a, z) ∈ (p.append q).edges) : Thomas.OnTreePathEdge T x y a z :=
    (Thomas.onTreePathEdge_iff_mem_treePath hT).2
      ⟨(p.append q).adj_of_mem_edges hz, (Thomas.eq_treePath hT _ hpq) ▸ hz⟩
  by_cases hub : u = b
  · exact ⟨v, by simpa [hub, ne_comm] using huv, hon v (by simp [Walk.edges_append, hev])⟩
  · exact ⟨u, hub, hon u (by simp [Walk.edges_append, heu])⟩

private noncomputable def collapseDecomposition (D : Thomas.TreeDecomp G Set.univ ι)
    (hab : D.T.Adj a b) (hsub : D.bag a ⊆ D.bag b)
    [Fintype {t // t ≠ a}]
    (htree : (quotientGraph D.T (collapseVertex hab.ne)).IsTree) :
    Thomas.TreeDecomp G Set.univ {t // t ≠ a} where
  T := quotientGraph D.T (collapseVertex hab.ne)
  isTree := htree
  bag t := D.bag t.val
  iUnion_bag := by
    refine Set.eq_univ_of_forall ?_
    intro v
    obtain ⟨t, ht⟩ := D.exists_mem_bag (Set.mem_univ v)
    exact Set.mem_iUnion.2 ⟨collapseVertex hab.ne t, bag_subset_collapse D hab.ne hsub t ht⟩
  adj_mem_bag := by
    intro u v _ _ hadj
    obtain ⟨t, hu, hv⟩ := D.adj_mem_bag trivial trivial hadj
    exact ⟨collapseVertex hab.ne t, bag_subset_collapse D hab.ne hsub t hu,
      bag_subset_collapse D hab.ne hsub t hv⟩
  inter_subset_bag := by
    intro x y z hz v ⟨hvx, hvz⟩
    let p := Thomas.treePath D.isTree x.val z.val
    let f := collapseVertex hab.ne
    have hmem := Thomas.onTreePath_iff_forall_walk.1 hz
      ((projectWalk D.T f p).copy (collapse_retained hab.ne x) (collapse_retained hab.ne z))
    rw [Walk.support_copy] at hmem
    obtain ⟨s, hs, he⟩ := projectWalk_support D.T f p hmem
    have h := D.inter_subset_bag ((Thomas.onTreePath_iff_mem_treePath D.isTree).2 hs) ⟨hvx, hvz⟩
    exact he ▸ bag_subset_collapse D hab.ne hsub s h

private theorem collapseDecomposition_isLean [Finite V] (D : Thomas.TreeDecomp G Set.univ ι)
    (hab : D.T.Adj a b) (hsub : D.bag a ⊆ D.bag b) (hl : D.IsLean)
    [Fintype {t // t ≠ a}]
    (htree : (quotientGraph D.T (collapseVertex hab.ne)).IsTree) :
    (collapseDecomposition D hab hsub htree).IsLean := by
  intro x y X Y k hX hY hXk hYk
  rcases hl x.val y.val X Y k hX hY hXk hYk with h | ⟨u, v, hp, hs⟩
  · exact Or.inl h
  · right
    let f := collapseVertex hab.ne
    have retain {u v : ι} (hp : Thomas.OnTreePathEdge D.T x.val y.val u v)
        (hkeep : f u ≠ f v) (hs : (D.bag u ∩ D.bag v).ncard < k) :
        ∃ i j, Thomas.OnTreePathEdge (quotientGraph D.T f) x y i j ∧
          (D.bag i.val ∩ D.bag j.val).ncard < k := by
      refine ⟨f u, f v, ?_, ?_⟩
      · simpa only [f, collapse_retained] using retainedEdge_path hab hp hkeep
      · simpa only [f, adhesion_of_retained_edge D hab hsub hp.1 hkeep] using hs
    by_cases hkeep : f u = f v
    · have ha : Thomas.OnTreePath D.T x.val y.val a := by
        rcases collapse_fibre hab.ne hkeep with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hp.1.ne rfl).elim
        · exact hp.onTreePath_left
        · exact hp.onTreePath_right
      have hsmall : (D.bag a).ncard < k := by
        rcases collapse_fibre hab.ne hkeep with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hp.1.ne rfl).elim
        · simpa only [Set.inter_eq_left.mpr hsub] using hs
        · simpa only [Set.inter_eq_right.mpr hsub] using hs
      obtain ⟨z, hzb, hz⟩ := incident_retained_edge_on_path D.isTree (b := b) x.2 y.2 ha
      have hf : f a ≠ f z := by
        intro he
        rcases collapse_fibre hab.ne he with rfl | ⟨_, rfl⟩ | ⟨hab', _⟩
        · exact hz.1.ne rfl
        · exact hzb rfl
        · exact hab.ne hab'
      exact retain hz hf ((Set.ncard_le_ncard Set.inter_subset_left).trans_lt hsmall)
    · exact retain hp hkeep hs


omit [DecidableEq ι] in
/-- Suppressing any contained bag preserves leanness and the width bound.
Choosing a lean decomposition with fewest tree nodes therefore yields one
in which adjacent bags are incomparable. -/
theorem reduced_lean_of_treewidth [Finite V] {w : ℕ} (hw : Treewidth G ≤ w) :
    ∃ (ι : Type) (_ : Fintype ι) (D : Thomas.TreeDecomp G Set.univ ι),
      D.IsLean ∧ D.WidthLE w ∧ ReducedDecomposition D := by
  classical
  let P (m : ℕ) := ∃ (ι : Type) (_ : Fintype ι) (D : Thomas.TreeDecomp G Set.univ ι),
    Fintype.card ι = m ∧ D.IsLean ∧ D.WidthLE w
  have he : ∃ m, P m := by
    obtain ⟨m, D, hl, hD⟩ := lean_of_treewidth G hw
    exact ⟨m, Fin m, inferInstance, D, Fintype.card_fin m, hl, hD⟩
  obtain ⟨I, inst, D, hcard, hl, hD⟩ := Nat.find_spec he
  refine ⟨I, inst, D, hl, hD, ?_⟩
  intro a b hab hsub
  let f := collapseVertex hab.ne
  let J := {t : I // t ≠ a}
  let : Fintype J := Fintype.ofFinite J
  have ht : (quotientGraph D.T f).IsTree := isTree_quotientGraph D.isTree hab
    (fun y => ⟨y, collapse_retained hab.ne y⟩) (collapse_merge hab.ne) (collapse_fibre hab.ne)
  let E := collapseDecomposition D hab hsub ht
  have hE : E.IsLean := collapseDecomposition_isLean D hab hsub hl ht
  have hW : E.WidthLE w := fun t => hD t.val
  have hlt : Fintype.card J < Fintype.card I :=
    Fintype.card_subtype_lt (x := a) (not_not_intro rfl)
  have hmin := Nat.find_min' he (show P (Fintype.card J) from ⟨J, inferInstance, E, rfl, hE, hW⟩)
  omega

/-- Every finite graph of vertex connectivity at least `k` has
treewidth at least `k`. -/
theorem connectivity_le_treewidth [Finite V] {w k : ℕ} (hc : IsKConnected k G)
    (hw : Treewidth G ≤ w) : k ≤ w := by
  classical
  obtain ⟨ι, inst, D, _, hD, hr⟩ := reduced_lean_of_treewidth hw
  by_cases he : ∃ a b, D.T.Adj a b
  · obtain ⟨a, b, hab⟩ := he
    have h := adhesion_bounds D hc hr hD hab
    exact h.1.trans h.2
  · push Not at he
    have hbot := SimpleGraph.eq_bot_iff_forall_not_adj.2 he
    have hconnected := D.isTree.connected
    rw [hbot, SimpleGraph.connected_bot_iff] at hconnected
    obtain ⟨hs, ⟨t⟩⟩ := hconnected
    have ht : D.bag t = Set.univ := by
      apply Set.eq_univ_of_forall
      intro v
      obtain ⟨i, hi⟩ := D.exists_mem_bag (Set.mem_univ v)
      exact hs.elim i t ▸ hi
    have h := hD t
    rw [ht, Set.ncard_univ] at h
    have horder := hc.1
    change k < Nat.card V at horder
    omega

end Paper2
