module

public import Paper2.Surfaces.GraphArguments

/-! The attachment of disjoint prefixes through the cleared disc in
Lemma 3.5. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V}

/-- Extend each model bag along its own lead. The prefixes are mutually
disjoint and reach no other model bag. -/
def attachPrefixes (M : MinorModel H G) {start finish : U → V}
    (lead : ∀ i, G.Walk (start i) (finish i)) (atBag : ∀ i, finish i ∈ M.bag i)
    (disjointPrefixes : Pairwise fun i j =>
      Disjoint {x | x ∈ (lead i).support} {x | x ∈ (lead j).support})
    (missesOtherBags : ∀ ⦃i j⦄, i ≠ j →
      Disjoint {x | x ∈ (lead i).support} (M.bag j)) :
    MinorModel H G where
  bag i := M.bag i ∪ {x | x ∈ (lead i).support}
  connected i := induce_union_connected (M.connected i).preconnected
    (lead i).connected_induce_support.preconnected ⟨finish i, atBag i, (lead i).end_mem_support⟩
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro x (h₁ | h₁) (h₂ | h₂)
    · exact Set.disjoint_left.mp (M.disjoint hij) h₁ h₂
    · exact Set.disjoint_left.mp (missesOtherBags hij.symm) h₂ h₁
    · exact Set.disjoint_left.mp (missesOtherBags hij) h₁ h₂
    · exact Set.disjoint_left.mp (disjointPrefixes hij) h₁ h₂
  contact := by
    intro i j h
    obtain ⟨u, hu, v, hv, hadj⟩ := M.contact h
    exact ⟨u, Or.inl hu, v, Or.inl hv, hadj⟩

/-- Once the five pieces supplied by the surface linkage theorem have been
joined by their ten witness edges, extending through the cleared zone
keeps the sixth start outside the complete minor. -/
theorem rooted_five_of_prefixes (M : MinorModel (clique 5) G) {start finish : Fin 5 → V}
    (lead : ∀ i, G.Walk (start i) (finish i)) (atBag : ∀ i, finish i ∈ M.bag i)
    (disjointPrefixes : Pairwise fun i j =>
      Disjoint {x | x ∈ (lead i).support} {x | x ∈ (lead j).support})
    (missesOtherBags : ∀ ⦃i j⦄, i ≠ j →
      Disjoint {x | x ∈ (lead i).support} (M.bag j))
    (sixth : V) (hSixth : ∀ i, sixth ∉ M.bag i ∧ sixth ∉ (lead i).support) :
    ∃ N : MinorModel (clique 5) G, ∀ i, start i ∈ N.bag i ∧ sixth ∉ N.bag i := by
  refine ⟨attachPrefixes M lead atBag disjointPrefixes missesOtherBags, fun i => ?_⟩
  exact ⟨Or.inr (lead i).start_mem_support, fun h => h.elim (hSixth i).1 (hSixth i).2⟩

end Paper2.Surfaces
