module

public import Paper2.BranchBound
public import Paper2.TreeSeparators

@[expose] public section

namespace Paper2

open SimpleGraph GraphMinor Set

variable {ι V : Type} [Fintype ι] {G : SimpleGraph V}

omit [Fintype ι] in
private theorem neighbour_on_path_unique {T : SimpleGraph ι} (ht : T.IsTree)
    {a b c d : ι} (hab : T.Adj a b) (hac : T.Adj a c)
    (hb : Thomas.OnTreePath T d a b) (hc : Thomas.OnTreePath T d a c) : b = c := by
  by_contra hne
  have internal {s t : ι} (hat : T.Adj a t) (has : T.Adj a s) (hst : s ≠ t) :
      ¬ Thomas.OnTreePath T t a s := by
    intro h
    have hs := h hat.symm.toWalk hat.symm.isPath_toWalk
    rw [Adj.support_toWalk] at hs
    simp [hst, has.ne.symm] at hs
  have hcb := ((Thomas.onTreePath_split_iff ht hb).1 hc).resolve_right
    (internal hab hac (Ne.symm hne))
  have hbc := ((Thomas.onTreePath_split_iff ht hc).1 hb).resolve_right
    (internal hac hab hne)
  exact hne (Thomas.onTreePath_antisymm ht hbc hcb)

private def branchShore (D : Thomas.TreeDecomp G univ ι) (a b : ι) : Set V :=
  treeShore D b a \ D.bag a

private theorem branchShore_disjoint (D : Thomas.TreeDecomp G univ ι) (a : ι)
    {b c : ι} (hab : D.T.Adj a b) (hac : D.T.Adj a c) (hbc : b ≠ c) :
    Disjoint (branchShore D a b) (branchShore D a c) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨i, hi, hxi⟩, hn⟩ ⟨⟨j, hj, hxj⟩, _⟩
  have hj' : Thomas.OnTreePath D.T j b a := by
    rcases Thomas.onTreePath_adj_dichotomy D.isTree hab j with h | h
    · exact h.1
    · exact (hbc (neighbour_on_path_unique D.isTree hab hac h.1 hj)).elim
  have h := Thomas.onTreePath_of_sides D.isTree hab hj' hi
  exact hn (D.inter_subset_bag h.1 ⟨hxj, hxi⟩)

private theorem branchShore_is_strict (D : Thomas.TreeDecomp G univ ι)
    {a b : ι} (hab : D.T.Adj a b) :
    branchShore D a b = treeShore D b a \ treeShore D a b := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun ha => hn ?_⟩
    have h : x ∈ treeShore D a b ∩ treeShore D b a := ⟨ha, hx⟩
    rw [treeShore_inter D hab] at h
    exact h.1
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun ha => hn (bag_subset_treeShore D a b ha)⟩

private theorem branchShore_closed (D : Thomas.TreeDecomp G univ ι)
    {a b : ι} (hab : D.T.Adj a b) {x y : V}
    (hx : x ∈ branchShore D a b) (hy : y ∉ D.bag a) (hxy : G.Adj x y) :
    y ∈ branchShore D a b := by
  by_contra hnot
  rw [branchShore_is_strict D hab] at hx
  have hmem : y ∈ treeShore D a b ∪ treeShore D b a := treeShore_union D hab ▸ trivial
  obtain hy' | hy' := hmem
  · exact no_adj_between_treeShores D hab.symm hx
      ⟨hy', fun hb => hnot ⟨hb, hy⟩⟩ hxy
  · exact hnot ⟨hy', hy⟩

private theorem walk_closed {W : Type} {K : SimpleGraph W} {A : Set W}
    (h : ∀ ⦃x y⦄, x ∈ A → K.Adj x y → y ∈ A) {x y : W} (p : K.Walk x y) :
    x ∈ A → y ∈ A := by
  induction p with
  | nil => exact id
  | cons e _ ih => exact fun hx => ih (h hx e)

/-- For a reduced width-`w` decomposition, every node has at most
`5 * (w + 1).choose 6` incident branches. Components are chosen in the
actual graph off the bag, with edges to a common mark used in the minor model. -/
theorem reduced_tree_degree [Finite V] (D : Thomas.TreeDecomp G univ ι)
    {w : ℕ} (hwge : 7 ≤ w) (hw : D.WidthLE w)
    (hred : ReducedDecomposition D) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (a : ι) : degree D.T a ≤ 5 * (w + 1).choose 6 := by
  classical
  let J := ↥(D.T.neighborSet a)
  let := Fintype.ofFinite J
  let W := D.bag a
  let := Fintype.ofFinite ↥W
  let K := G.induce Wᶜ
  have rep_exists (j : J) : ∃ x, x ∈ D.bag j.1 ∧ x ∉ W :=
    Set.not_subset.1 (hred j.2.symm)
  choose rep hrep using rep_exists
  let root (j : J) : ↥Wᶜ := ⟨rep j, (hrep j).2⟩
  let C (j : J) := K.connectedComponentMk (root j)
  let B (j : J) : Set V := Subtype.val '' (C j).supp
  have hB_sub (j : J) : B j ⊆ branchShore D a j.1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hr : K.Reachable (root j) x := ConnectedComponent.exact hx.symm
    obtain ⟨p⟩ := hr
    exact walk_closed (A := Subtype.val ⁻¹' branchShore D a j.1)
      (fun {x y} hxy ha => branchShore_closed D j.2 hxy y.2 ha) p
      ⟨bag_subset_treeShore D j.1 a (hrep j).1, (hrep j).2⟩
  have hB_connected (j : J) : (G.induce (B j)).Connected := by
    let f : (C j).toSimpleGraph →g G.induce (B j) :=
      ⟨fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩, fun ha => ha⟩
    apply (C j).connected_toSimpleGraph.map f
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun i j hij => (branchShore_disjoint D a i.2 j.2
      (fun he => hij (Subtype.ext he))).mono (hB_sub i) (hB_sub j)
  have hW_disj (j : J) : Disjoint W (B j) :=
    Set.disjoint_left.2 (fun _ hx hy => (hB_sub j hy).2 hx)
  by_cases hsub : Subsingleton J
  · have hJ : Fintype.card J ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
    have hc : 0 < (w + 1).choose 6 := Nat.choose_pos (by omega)
    have hdegree : degree D.T a = Fintype.card J := (Set.fintypeCard_eq_ncard (D.T.neighborSet a)).symm
    omega
  let : Nontrivial J := not_subsingleton_iff_nontrivial.mp hsub
  let N (j : J) : Set V := {x | x ∉ B j ∧ ∃ y ∈ B j, G.Adj y x}
  have hNsub (j : J) : N j ⊆ W := by
    rintro x ⟨hx, y, ⟨z, hz, rfl⟩, ha⟩
    by_contra h
    let x' : ↥Wᶜ := ⟨x, h⟩
    have he : K.connectedComponentMk z = K.connectedComponentMk x' :=
      ConnectedComponent.sound (Adj.reachable (show K.Adj z x' from ha))
    exact hx ⟨x', he.symm.trans hz, rfl⟩
  have hN (j : J) : 7 ≤ (N j).ncard := by
    obtain ⟨j', hj'⟩ := exists_ne j
    have hnon : ((B j ∪ N j)ᶜ).Nonempty := by
      obtain ⟨z, hz⟩ := (C j').nonempty_supp
      refine ⟨z.1, ?_⟩
      rintro (hb | hn)
      · exact Set.disjoint_left.1 (hB_disj hj'.symm) hb ⟨z, hz, rfl⟩
      · exact z.2 (hNsub j hn)
    have hBne : (B j).Nonempty := (C j).nonempty_supp.image _
    have hb := hconn.2 (B j) (B j ∪ N j)ᶜ hBne hnon
      (Set.disjoint_left.2 (fun _ hx hy => hy (Or.inl hx))) (by
        intro x hx y hy hadj
        exact hy (Or.inr ⟨fun h => hy (Or.inl h), x, hx, hadj⟩))
    have he : (B j ∪ (B j ∪ N j)ᶜ)ᶜ = N j := by
      ext x
      by_cases h : x ∈ B j <;> simp [Set.mem_compl_iff, N, h]
    rwa [he] at hb
  have hs (j : J) : ∃ S : Finset V, S ⊆ W.toFinset ∧ S.card = 6 ∧
      ∀ x ∈ S, ∃ y ∈ B j, G.Adj x y := by
    obtain ⟨U, hU, hcard⟩ := Set.exists_subset_card_eq
      (s := N j) (n := 6) ((by decide : 6 ≤ 7).trans (hN j))
    let := Fintype.ofFinite ↥U
    exact ⟨U.toFinset, fun x hx => (Set.mem_toFinset).2 (hNsub j (hU ((Set.mem_toFinset).1 hx))),
      (Set.ncard_eq_toFinset_card' U).symm.trans hcard,
      fun x hx => by
        obtain ⟨y, hy, hadj⟩ := (hU ((Set.mem_toFinset).1 hx)).2
        exact ⟨y, hy, hadj.symm⟩⟩
  choose S hSW hScard hScontact using hs
  have h := branch_bound hfree W.toFinset B hB_connected hB_disj
    (by simpa using hW_disj) S hSW hScard hScontact
  rw [← Set.ncard_eq_toFinset_card'] at h
  have hdegree : degree D.T a = Fintype.card J := (Set.fintypeCard_eq_ncard (D.T.neighborSet a)).symm
  rw [hdegree]
  exact h.trans (Nat.mul_le_mul_left 5 (Nat.choose_le_choose 6 (hw a)))

end Paper2
