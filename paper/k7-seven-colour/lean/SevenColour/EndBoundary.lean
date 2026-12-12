import SevenColour.EndMerge

/-! Boundary estimates before and after absorption in §2. -/

namespace SevenColour.EndCount

open Finset
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- External neighbours of A in the specified vertex set S. -/
noncomputable def outside (S A : Finset V) := hit G (S \ A) A

/-- An end has seven boundary vertices and no proper nonempty subset
with only seven external neighbours. Only the lower bounds are needed. -/
def EndBoundary (E B : Finset V) : Prop :=
  ∀ A ⊆ E, A.Nonempty → 7 ≤ (outside G (E ∪ B) A).card ∧
    (A ≠ E → 8 ≤ (outside G (E ∪ B) A).card)

/-- The sufficient expansion condition for the rooted theorem. -/
def FiveOutside (E K : Finset V) : Prop :=
  ∀ A ⊆ E, A.Nonempty → 5 ≤ (outside G (E ∪ K) A).card

private theorem omit_pair (E K : Finset V) (r t : V)
    (bound : EndBoundary G E (K ∪ {r,t})) (A : Finset V) (sub : A ⊆ E) (ne : A.Nonempty) :
    5 ≤ (outside G (E ∪ K) A).card ∧
      (A ≠ E → 6 ≤ (outside G (E ∪ K) A).card) := by
  have incl : outside G (E ∪ (K ∪ {r,t})) A ⊆ outside G (E ∪ K) A ∪ {r,t} := by
    intro x hx
    obtain ⟨m,a⟩ := mem_filter.mp hx
    obtain ⟨s,n⟩ := mem_sdiff.mp m
    rw [← union_assoc] at s
    rcases mem_union.mp s with k | rt
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,n⟩,a⟩)
    exact mem_union_right _ rt
  have b := (card_le_card incl).trans (card_union_le _ _)
  have p : ({r,t} : Finset V).card ≤ 2 := by simpa using card_insert_le r ({t} : Finset V)
  obtain ⟨lo,hi⟩ := bound A sub ne
  exact ⟨by omega, fun eq => by have := hi eq; omega⟩

theorem end_connected (E K : Finset V) (r t : V) (five : K.card = 5)
    (bound : EndBoundary G E (K ∪ {r,t})) :
    ∀ A ⊆ E, A.Nonempty → A ≠ E → ∃ c ∈ A, ∃ z ∈ E, z ∉ A ∧ G.Adj c z := by
  intro A sub ne proper
  have b := (omit_pair G E K r t bound A sub ne).2 proper
  by_contra! no
  have incl : outside G (E ∪ K) A ⊆ K := by
    intro z hz
    obtain ⟨m,c,hc,adj⟩ := mem_filter.mp hz
    obtain ⟨s,n⟩ := mem_sdiff.mp m
    exact (mem_union.mp s).resolve_left fun ez => no c hc z ez n adj
  have u := card_le_card incl
  omega

/-- Replacing a nonempty set of roots by its interior contacts cannot
leave a boundary of size five. This gives (6). -/
theorem contacts_expand (E K : Finset V) (r t : V) (five : K.card = 5)
    (large : 6 ≤ E.card) (bound : EndBoundary G E (K ∪ {r,t})) :
    ∀ J ⊆ K, J.Nonempty → J.card + 1 ≤ (hit G E J).card := by
  intro J sub ne
  let Z := hit G E J
  let A := E \ Z
  have size := card_le_card sub
  have pos := card_pos.mpr ne
  change J.card + 1 ≤ Z.card
  by_contra! small
  have count : A.card = E.card - Z.card := card_sdiff (show Z ⊆ E from filter_subset _ _)
  have a : A.Nonempty := card_pos.mp (by omega)
  have b := omit_pair G E K r t bound A sdiff_subset a
  have incl : outside G (E ∪ K) A ⊆ Z ∪ (K \ J) := by
    intro x hx
    obtain ⟨m,c,hc,adj⟩ := mem_filter.mp hx
    obtain ⟨s,n⟩ := mem_sdiff.mp m
    rcases mem_union.mp s with ex | k
    · exact mem_union_left _ (by
        by_contra out
        exact n (mem_sdiff.mpr ⟨ex,out⟩))
    have p := mem_sdiff.mp hc
    have nj : x ∉ J := fun j => p.2 (mem_filter.mpr ⟨p.1,x,j,adj.symm⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨k,nj⟩)
  have u := (card_le_card incl).trans (card_union_le _ _)
  rw [card_sdiff sub] at u
  have proper : A ≠ E := by
    intro eq
    have := congrArg Finset.card eq
    omega
  have := b.2 proper
  omega

theorem five_after_merge (E K : Finset V) (r t v z : V) (hz : z ∈ E)
    (bound : EndBoundary G E (K ∪ {r,t})) :
    FiveOutside (merge G v z) (E.erase z) K := by
  intro A sub ne
  have za : z ∉ A := fun m => (mem_erase.mp (sub m)).1 rfl
  have proper : A ≠ E := fun eq => za (eq.symm ▸ hz)
  have lo := (omit_pair G E K r t bound A (sub.trans (erase_subset _ _)) ne).2 proper
  have incl : outside G (E ∪ K) A ⊆
      insert z (outside (merge G v z) (E.erase z ∪ K) A) := by
    intro x hx
    obtain ⟨m,c,hc,adj⟩ := mem_filter.mp hx
    obtain ⟨s,n⟩ := mem_sdiff.mp m
    by_cases eq : x = z
    · exact mem_insert.mpr (Or.inl eq)
    have rem : x ∈ E.erase z ∪ K := by
      rcases mem_union.mp s with ex | k
      · exact mem_union_left _ (mem_erase.mpr ⟨eq,ex⟩)
      exact mem_union_right _ k
    have keep : (merge G v z).Adj c x :=
      ⟨(mem_erase.mp (sub hc)).1,eq,adj.ne,Or.inl adj⟩
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨rem,n⟩,c,hc,keep⟩))
  have b := (card_le_card incl).trans (card_insert_le _ _)
  omega

/-- The reduced graph meets both sufficient numerical conditions for
eight prescribed contacts. The five designated labels never change.
The rooted-minor theorem and the lift are separate steps. -/
theorem prepare_end (E K : Finset V) (r t : V)
    (five : K.card = 5) (sep : Disjoint E K)
    (rt : r ≠ t) (re : r ∉ E) (te : t ∉ E) (rk : r ∉ K) (tk : t ∉ K)
    (large : 6 ≤ E.card) (bound : EndBoundary G E (K ∪ {r,t}))
    (eight : ∀ x ∈ E, 8 ≤ (nbr G (E ∪ K ∪ {r,t}) x).card)
    (degrees : ∃ w : V, ∀ c ∈ E, c ≠ w → 9 ≤ (nbr G (E ∪ K ∪ {r,t}) c).card)
    (cap : ∀ c ∈ E, ∀ d ∈ E, G.Adj c d →
      ∀ A : Finset V, (∀ a ∈ A, G.Adj c a ∧ G.Adj d a) → A.card ≤ 4)
    (limit : TripleLimit G E r t) :
    (FiveOutside G E K ∧ 10 ≤ twiceDensity G E K) ∨
      ∃ v ∈ K, ∃ z ∈ E, G.Adj v z ∧ FiveOutside (merge G v z) (E.erase z) K ∧
        10 ≤ twiceDensity (merge G v z) (E.erase z) K := by
  rcases end_merge G E K r t five sep rt re te rk tk (end_connected G E K r t five bound)
      eight degrees cap limit (contacts_expand G E K r t five large bound)
      with done | ⟨v,hv,z,hz,adj,d⟩
  · exact Or.inl ⟨fun A sub ne => (omit_pair G E K r t bound A sub ne).1,done⟩
  · exact Or.inr ⟨v,hv,z,hz,adj,five_after_merge G E K r t v z hz bound,d⟩

#print axioms prepare_end

end SevenColour.EndCount
