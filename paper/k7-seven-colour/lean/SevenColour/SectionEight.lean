import SevenColour.PackingCapacity

namespace SevenColour
open C21 C21.Graph Finset Packing
open scoped Classical

variable {G : Graph} {X S : Finset (Fin G.n)} {M : Finset (Pair G)}
  {t : Fin G.n → Fin G.n} {p : ℕ}

/-- Each step averages only over a single cycle. The term for contacts
between N and the processed cycles remains linear in the edges of N. -/
theorem cycle_budget (opt : Optimal G X M S t) (two : TwoTriangles G X)
    (sq : SquareBounds G) (budget : MatchingBudget G p) : Budget G t p S := by
  let P := S.powerset.filter fun U => Closed t U ∧ Budget G t p U
  have init : ∅ ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Closed],?_⟩
    intro N fixed _
    have b := budget N fixed.dis fixed.low
    rw [card_empty]
    omega
  obtain ⟨V,m,maxi⟩ := P.exists_max_image card ⟨_,init⟩
  obtain ⟨sub,cl,partialBudget⟩ := mem_filter.mp m
  have vs := mem_powerset.mp sub
  by_cases eq : V = S
  · rwa [← eq]
  obtain ⟨x,xs,xv⟩ := not_subset.mp (show ¬S ⊆ V from fun s => eq (Subset.antisymm vs s))
  obtain ⟨C,cs,_,o⟩ := (opt.perm.remove vs cl).orbit (mem_sdiff.mpr ⟨xs,xv⟩)
  have inc : C ⊆ S := cs.trans sdiff_subset
  have sep : Disjoint V C := disjoint_left.mpr fun v a b => (mem_sdiff.mp (cs b)).2 a
  obtain ⟨size,pos⟩ := opt.odd inc o
  have cycle : Packing.Cycle G t C (C.card / 2) :=
    ⟨opt.perm.restrict inc o.closed,o,size,pos⟩
  have both := union_subset vs inc
  have next := budget_step partialBudget cl o.closed sep size pos cycle.samples
    (opt.capacity two sq cl o.closed sep both)
  have closed : Closed t (V ∪ C) := fun v a => mem_union.mpr
    ((mem_union.mp a).imp (cl v) (o.closed v))
  have b := maxi (V ∪ C) (mem_filter.mpr ⟨mem_powerset.mpr both,closed,next⟩)
  rw [card_union_of_disjoint sep] at b
  have n := card_pos.mpr o.ne
  omega

theorem packing_bound (G : Graph) (X : Finset (Fin G.n)) (p : ℕ)
    (two : TwoTriangles G X) (sq : SquareBounds G) (budget : MatchingBudget G p)
    (a : Assignment G X) : X.card ≤ 2 * p + excess G / 3 := by
  obtain ⟨M,S,t,opt⟩ := optimize a
  have b := cycle_budget opt two sq budget M opt.fixed opt.away
  have c := fixed_count sq opt.perm opt.fixed opt.away
  have cover := opt.count
  omega

#print axioms packing_bound
end SevenColour
