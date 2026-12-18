import PaperFour.Glue

/-! Section 6, FamilySAT: the two membership literals for a partition
cannot both be true. Terminal indices are the seven positions in rules.py;
we forget block order, not terminal order. -/

namespace Section6Pilot.Family
open C21 C21.Graph Finset

/-- As in rules.py: take one fibre for each colour that occurs. -/
def blocks (w : Fin 7 → Fin 6) : Finset (Finset (Fin 7)) :=
  (univ.image w).image fun c => univ.filter fun i => w i = c

theorem same_block (w : Fin 7 → Fin 6) (i j : Fin 7) :
    (∃ s ∈ blocks w, i ∈ s ∧ j ∈ s) ↔ w i = w j := by
  constructor
  · rintro ⟨s, hs, hi, hj⟩
    obtain ⟨c, _, rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  · intro h
    exact ⟨_, mem_image.mpr ⟨w j, mem_image_of_mem w (mem_univ j), rfl⟩,
      mem_filter.mpr ⟨mem_univ _, h⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

variable {G : Graph} {T : Finset (Fin G.n)}

/-- Membership is witnessed by a proper six-colouring on the closed side.
The total function's values off that side are unconstrained. -/
def family (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A : Finset (Fin G.n)) : Set (Finset (Finset (Fin 7))) :=
  {p | ∃ f : Fin G.n → Fin 6,
    (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
    blocks (fun i => f (t i)) = p}

/-- Real entries have at most six blocks, each nonempty and stable in G[T]. -/
theorem entry {t : Fin 7 ≃ ↥T} {A : Finset (Fin G.n)} {p : Finset (Finset (Fin 7))}
    (hp : p ∈ family G t A) :
    p.card ≤ 6 ∧ ∀ s ∈ p, s.Nonempty ∧
      ∀ i ∈ s, ∀ j ∈ s, ¬ G.graph.Adj (t i) (t j) := by
  obtain ⟨f, hf, rfl⟩ := hp
  constructor
  · exact card_image_le.trans (by simpa using
      (card_le_univ (univ.image fun i => f (t i))))
  intro s hs
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
  obtain ⟨k, _, rfl⟩ := mem_image.mp hc
  refine ⟨⟨k, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, ?_⟩
  intro i hi j hj e
  exact hf _ (mem_union_right _ (t i).property) _ (mem_union_right _ (t j).property) e
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

/-- Matching unlabelled partitions glue, even if the two witnesses use
different colour names. Conversely a global colouring belongs to both sides
after restriction. -/
theorem disjoint_iff (t : Fin 7 ≃ ↥T) {A B : Finset (Fin G.n)}
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) :
    Disjoint (family G t A) (family G t B) ↔ ¬ G.graph.Colorable 6 := by
  constructor
  · rintro hd ⟨f⟩
    have ha : blocks (fun i => f (t i)) ∈ family G t A :=
      ⟨f, fun _ _ _ _ e => f.valid e, rfl⟩
    exact Set.disjoint_left.mp hd ha ⟨f, fun _ _ _ _ e => f.valid e, rfl⟩
  · intro h
    apply Set.disjoint_left.mpr
    rintro p ⟨f, hf, hfp⟩ ⟨g, hg, hgp⟩
    have left : ∀ x ∉ B, x ∈ A ∪ T := fun x hx =>
      mem_union.mpr (or_iff_not_imp_left.mpr fun ha => (cut x).mpr ⟨ha, hx⟩)
    have right : ∀ x ∉ A, x ∈ B ∪ T := fun x hx =>
      mem_union.mpr (or_iff_not_imp_left.mpr fun hb => (cut x).mpr ⟨hx, hb⟩)
    apply h
    refine PaperFour.Glue.partition_glue G 6 A B f g sep
      (fun x hx y hy => hf x (left x hx) y (left y hy))
      (fun x hx y hy => hg x (right x hx) y (right y hy)) ?_
    intro x xa xb y ya yb
    obtain ⟨i, hi⟩ := t.surjective ⟨x, (cut x).mpr ⟨xa, xb⟩⟩
    obtain ⟨j, hj⟩ := t.surjective ⟨y, (cut y).mpr ⟨ya, yb⟩⟩
    have matchIJ : f (t i) = f (t j) ↔ g (t i) = g (t j) := by
      rw [← same_block (fun k => f (t k)) i j, ← same_block (fun k => g (t k)) i j,
        hfp, hgp]
    simpa only [hi, hj] using matchIJ

/-- Section 6, Basic conditions: forbid common partitions. -/
theorem family_disjoint (t : Fin 7 ≃ ↥T) {A B : Finset (Fin G.n)}
    (crit : SevenColour.CriticalAt 6 G) (sep : G.Separated A B)
    (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) :
    Disjoint (family G t A) (family G t B) :=
  (disjoint_iff t sep cut).mpr crit.1

#check family_disjoint
#print axioms entry
#print axioms disjoint_iff
#print axioms family_disjoint
end Section6Pilot.Family
