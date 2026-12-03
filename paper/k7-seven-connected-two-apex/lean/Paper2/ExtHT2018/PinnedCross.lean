module

public import Paper2.ExtHT2018.BranchObstructions
public import Paper2.ExtHT2018.SplitRoutes

/-! Two off-subdivision paths add their diagonals to a model whose
bags already contain the corresponding cross feet. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- Add both diagonals while preserving the pinned subdivision bags.
The two paths may meet the subdivision only at their feet. -/
theorem isMinor_add_cross_of_pinned_feet (M : Subdivision F G)
    (N : MinorModel F G) (hN : ∀ i, N.bag i ⊆ (M.image ⊤).verts)
    {a b c d : U} {w x y z : V}
    (hw : w ∈ N.bag a) (hx : x ∈ N.bag b) (hy : y ∈ N.bag c) (hz : z ∈ N.bag d)
    (hwy : w ≠ y) (hxz : x ≠ z)
    (p : G.Walk w y) (q : G.Walk x z) (hp : p.IsPath) (hq : q.IsPath)
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = w ∨ t = y)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = x ∨ t = z)
    (hpq : p.support.Disjoint q.support) :
    IsMinor (addEdge (addEdge F a c) b d) G := by
  have hprefix {a b : V} (r : G.Walk a b) (hr : r.IsPath) (hne : a ≠ b)
      (h : ∀ t ∈ r.support, t ∈ (M.image ⊤).verts → t = a ∨ t = b)
      {i : U} (ha : a ∈ N.bag i) {j : U} (hij : j ≠ i) :
      Disjoint {t | t ∈ r.dropLast.support} (N.bag j) := by
    rw [Set.disjoint_left]
    intro t ht hn
    have he := (h t (support_prefix_mem r hne ht) (hN j hn)).resolve_right
      (support_prefix_ne_end r hr hne ht)
    exact Set.disjoint_left.mp (N.disjoint hij) hn (he.symm ▸ ha)
  obtain ⟨D,ha,hd⟩ := exists_minorModel_addEdgeAlong_exact N hw hy hwy p
    (fun _ hj => hprefix p hp hwy hpS hw hj)
  have hkeep (i : U) : N.bag i ⊆ D.bag i := by
    by_cases he : i = a
    · subst i
      rw [ha]
      exact subset_union_left
    · rw [hd i he]
  have hqD (j : U) (hj : j ≠ b) : Disjoint {t | t ∈ q.dropLast.support} (D.bag j) := by
    by_cases he : j = a
    · subst j
      rw [ha]
      apply (hprefix q hq hxz hqS hx hj).union_right
      rw [Set.disjoint_left]
      exact fun t hq' hp' => (List.disjoint_left.mp hpq)
        (support_prefix_mem p hwy hp') (support_prefix_mem q hxz hq')
    · rw [hd j he]
      exact hprefix q hq hxz hqS hx hj
  obtain ⟨E,_,_⟩ := exists_minorModel_addEdgeAlong_exact D (hkeep _ hx) (hkeep _ hz) hxz q hqD
  exact ⟨E⟩

end Paper2.Surfaces.HegdeThomas.Subdivision
