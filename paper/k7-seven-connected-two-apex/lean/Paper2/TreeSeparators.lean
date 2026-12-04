module

public import Paper2.LeanChain

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V ι : Type} [Fintype ι] {G : SimpleGraph V}

def ReducedDecomposition (D : Thomas.TreeDecomp G univ ι) : Prop :=
  ∀ ⦃a b⦄, D.T.Adj a b → ¬ D.bag a ⊆ D.bag b

/-- All vertices appearing in bags on the side of `a` of the tree edge
`ab`, including its adhesion. -/
def treeShore (D : Thomas.TreeDecomp G univ ι) (a b : ι) : Set V :=
  {x | ∃ c, Thomas.OnTreePath D.T c b a ∧ x ∈ D.bag c}

theorem bag_subset_treeShore (D : Thomas.TreeDecomp G univ ι) (a b : ι) :
    D.bag a ⊆ treeShore D a b :=
  fun _ hx => ⟨a, Thomas.onTreePath_left _ _ _, hx⟩

theorem treeShore_inter (D : Thomas.TreeDecomp G univ ι)
    {a b : ι} (hab : D.T.Adj a b) :
    treeShore D a b ∩ treeShore D b a = D.bag a ∩ D.bag b := by
  ext x
  constructor
  · rintro ⟨⟨c, hc, hxc⟩, ⟨d, hd, hxd⟩⟩
    obtain ⟨ha, hb⟩ := Thomas.onTreePath_of_sides D.isTree hab hc hd
    exact ⟨D.inter_subset_bag ha ⟨hxc, hxd⟩, D.inter_subset_bag hb ⟨hxc, hxd⟩⟩
  · rintro ⟨ha, hb⟩
    exact ⟨bag_subset_treeShore D a b ha, bag_subset_treeShore D b a hb⟩

theorem treeShore_union (D : Thomas.TreeDecomp G univ ι) {a b : ι} (hab : D.T.Adj a b) :
    treeShore D a b ∪ treeShore D b a = univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨c, hc⟩ := D.exists_mem_bag (Set.mem_univ x)
  rcases Thomas.onTreePath_adj_dichotomy D.isTree hab c with ⟨ha, _⟩ | ⟨hb, _⟩
  · exact Or.inl ⟨c, ha, hc⟩
  · exact Or.inr ⟨c, hb, hc⟩

theorem no_adj_between_treeShores (D : Thomas.TreeDecomp G univ ι) {a b : ι}
    (hab : D.T.Adj a b) {x y : V}
    (hx : x ∈ treeShore D a b \ treeShore D b a)
    (hy : y ∈ treeShore D b a \ treeShore D a b) :
    ¬ G.Adj x y := by
  intro hxy
  obtain ⟨c, hxc, hyc⟩ := D.adj_mem_bag trivial trivial hxy
  rcases Thomas.onTreePath_adj_dichotomy D.isTree hab c with ⟨ha, _⟩ | ⟨hb, _⟩
  · exact hy.2 ⟨c, ha, hyc⟩
  · exact hx.2 ⟨c, hb, hxc⟩

/-- Every edge of a reduced decomposition has adhesion between the
connectivity and the width, inclusive. -/
theorem adhesion_bounds [Finite V] (D : Thomas.TreeDecomp G univ ι)
    {k w : ℕ} (hconn : IsKConnected k G) (hreduced : ReducedDecomposition D)
    (hw : D.WidthLE w) {a b : ι} (hab : D.T.Adj a b) :
    k ≤ (D.bag a ∩ D.bag b).ncard ∧ (D.bag a ∩ D.bag b).ncard ≤ w := by
  have hne (c d : ι) (hcd : D.T.Adj c d) :
      (treeShore D c d \ treeShore D d c).Nonempty := by
    obtain ⟨x, hxc, hxd⟩ := Set.not_subset.1 (hreduced hcd)
    have hx := bag_subset_treeShore D c d hxc
    refine ⟨x, hx, fun hy => ?_⟩
    exact hxd (show x ∈ D.bag d from ((treeShore_inter D hcd) ▸
      (show x ∈ treeShore D c d ∩ treeShore D d c from ⟨hx, hy⟩)).2)
  have hcomp : ((treeShore D a b \ treeShore D b a) ∪
      (treeShore D b a \ treeShore D a b))ᶜ = D.bag a ∩ D.bag b := by
    rw [← treeShore_inter D hab]
    ext x
    have hx : x ∈ treeShore D a b ∪ treeShore D b a := treeShore_union D hab ▸ trivial
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] at *
    tauto
  have hdisj : Disjoint (treeShore D a b \ treeShore D b a)
      (treeShore D b a \ treeShore D a b) :=
    Set.disjoint_left.2 (fun _ hx hy => hx.2 hy.1)
  have hk := hconn.2 _ _ (hne a b hab) (hne b a hab.symm) hdisj
    (fun _ hx _ hy => no_adj_between_treeShores D hab hx hy)
  have hstrict : D.bag a ∩ D.bag b ⊂ D.bag a :=
    lt_of_le_of_ne Set.inter_subset_left (fun he => hreduced hab (he ▸ Set.inter_subset_right))
  have hlt := Set.ncard_lt_ncard hstrict
  have hwa := hw a
  rw [hcomp] at hk
  exact ⟨hk, by omega⟩

end Paper2
