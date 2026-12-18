import Section6Pilot.PairedBags
/-! Spanning forests relative to the original monochrome-pair terminal edges.
Use the cut characterization of connectivity; no choice of representative is needed. -/
namespace Section6Pilot.Paired
open C21 C21.Graph Finset
open scoped Classical
variable {G : Graph} {T A : Finset (Fin G.n)} {t : I ≃ ↥T}
  {L : Fin G.n → Fin 3} {D : I → Finset (Fin G.n)}

def Flat (E : Finset Edge) (u : I → Bool) := ∀ e ∈ E, u e.1 = u e.2

def Linked (E : Finset Edge) (i j : I) := ∀ u, Flat E u → u i = u j

/-- Equivalent path formulation; edges are stored once, oriented by index. -/
theorem linked_iff (E : Finset Edge) (i j : I) :
    Linked E i j ↔ Relation.EqvGen (fun a b => (a,b) ∈ E) i j := by
  let R := fun a b => (a,b) ∈ E
  constructor
  · intro h
    have flat : Flat E (fun k => decide (Relation.EqvGen R i k)) := by
      intro e he
      have r : Relation.EqvGen R e.1 e.2 := .rel _ _ he
      exact decide_eq_decide.mpr ⟨fun a => .trans _ _ _ a r,
        fun a => .trans _ _ _ a (.symm _ _ r)⟩
    exact (decide_eq_decide.mp (h _ flat)).mp (.refl _)
  · intro h u hu
    induction h with
    | rel a b hab => exact hu (a,b) hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk

def Base (G : Graph) {T : Finset (Fin G.n)} (t : I ≃ ↥T)
    (l : I → Fin 3) (i j : I) := l i = l j ∧ G.graph.Adj (t i) (t j)

def Respects (R : I → I → Prop) (u : I → Bool) :=
  ∀ i j, R i j → u i = u j

/-- Every added edge has a separating cut when deleted, even retaining
all original same-pair edges. Thus no cycle after identifying base components. -/
structure Forest (G : Graph) {T : Finset (Fin G.n)} (t : I ≃ ↥T)
    (l : I → Fin 3) (E : Finset Edge) : Prop where
  valid : ∀ e ∈ E, e.1 < e.2 ∧ l e.1 = l e.2 ∧ ¬ G.graph.Adj (t e.1) (t e.2)
  bridge : ∀ e ∈ E, ∃ u, Respects (Base G t l) u ∧ Flat (E.erase e) u ∧ u e.1 ≠ u e.2

def Touch (G : Graph) (D : I → Finset (Fin G.n)) (i j : I) :=
  ∃ x ∈ D i, ∃ y ∈ D j, G.graph.Adj x y

theorem forest (t : I ≃ ↥T) (D : I → Finset (Fin G.n)) (l : I → Fin 3) :
    ∃ E, Forest G t l E ∧ (∀ e ∈ E, Touch G D e.1 e.2) ∧
      ∀ u, Respects (Base G t l) u → Flat E u →
        ∀ i j, l i = l j → Touch G D i j → u i = u j := by
  let C := univ.filter fun e : Edge => e.1 < e.2 ∧ l e.1 = l e.2 ∧
    ¬ G.graph.Adj (t e.1) (t e.2) ∧ Touch G D e.1 e.2
  let Span := fun E => ∀ u, Respects (Base G t l) u → Flat E u →
    ∀ i j, l i = l j → Touch G D i j → u i = u j
  have full : Span C := by
    intro u hb hf i j eq h
    by_cases a : G.graph.Adj (t i) (t j)
    · exact hb i j ⟨eq, a⟩
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact hf (i,j) (mem_filter.mpr ⟨mem_univ _, lt, eq, a, h⟩)
    · rfl
    · obtain ⟨x, hx, y, hy, xy⟩ := h
      exact (hf (j,i) (mem_filter.mpr ⟨mem_univ _, gt, eq.symm, fun e => a e.symm,
        y, hy, x, hx, xy.symm⟩)).symm
  obtain ⟨E, he, minE⟩ := exists_min_image (C.powerset.filter Span) card
    ⟨C, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), full⟩⟩
  obtain ⟨sub, span⟩ := mem_filter.mp he
  have sub' := mem_powerset.mp sub
  have ok := fun e (h : e ∈ E) => (mem_filter.mp (sub' h)).2
  refine ⟨E, ⟨fun e h => ⟨(ok e h).1, (ok e h).2.1, (ok e h).2.2.1⟩, ?_⟩,
    fun e h => (ok e h).2.2.2, span⟩
  intro e h
  by_contra no
  apply not_le.mpr (card_erase_lt_of_mem h) (minE (E.erase e) _)
  refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) sub'), ?_⟩
  intro u hb hf
  apply span u hb
  intro d hd
  by_cases q : d = e
  · subst d
    exact of_not_not fun ne => no ⟨u, hb, hf, ne⟩
  exact hf _ (mem_erase.mpr ⟨q,hd⟩)

#print axioms forest
#print axioms linked_iff
end Section6Pilot.Paired
