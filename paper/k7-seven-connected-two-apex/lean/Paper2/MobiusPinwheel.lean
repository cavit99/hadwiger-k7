module

public import Paper2.HandoffLifting
import Mathlib.Data.Fin.VecNotation

/-! The Möbius two-pinwheel minor for the twisted return case of Theorem 5.7.
The branch-set labels follow Norin–Thomas, Figure 8. Its drawing has twelve
rungs and six marked vanes. The tail contraction applies in particular to
the twenty-four rungs and twelve marked vanes used in the manuscript.
-/

@[expose] public section

namespace Paper2.MobiusPinwheel

open SimpleGraph

abbrev Vertex (r : ℕ) := (Fin 2 × Fin r) ⊕ (Fin (r / 2) ⊕ Fin 2)

abbrev rail {r : ℕ} (side : Fin 2) (i : Fin r) : Vertex r := .inl (side, i)

abbrev vane {r : ℕ} (i : Fin (r / 2)) : Vertex r := .inr (.inl i)

abbrev hub {r : ℕ} (a : Fin 2) : Vertex r := .inr (.inr a)

/-- Consecutive rail edges, twisted end joins, ordinary rungs, and
the two halves and hub incidences of marked rungs. -/
def relation {r : ℕ} : Vertex r → Vertex r → Prop
  | .inl (s, i), .inl (t, j) =>
      (s = t ∧ i.val + 1 = j.val) ∨
      (s ≠ t ∧ i.val + 1 = r ∧ j.val = 0) ∨
      (s = 0 ∧ t = 1 ∧ i = j ∧ i.val % 2 = 0)
  | .inl (_, i), .inr (.inl j) => i.val = 2 * j.val + 1
  | .inl _, .inr (.inr _) => False
  | .inr _, .inl _ => False
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => False
  | .inr (.inr _), .inr (.inr _) => False

instance (r : ℕ) : DecidableRel (relation (r := r)) := fun x y =>
  match x, y with
  | .inl (s, i), .inl (t, j) =>
      inferInstanceAs (Decidable ((s = t ∧ i.val + 1 = j.val) ∨
        (s ≠ t ∧ i.val + 1 = r ∧ j.val = 0) ∨
        (s = 0 ∧ t = 1 ∧ i = j ∧ i.val % 2 = 0)))
  | .inl (_, i), .inr (.inl j) => inferInstanceAs (Decidable (i.val = 2 * j.val + 1))
  | .inl _, .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inr _, .inl _ => inferInstanceAs (Decidable False)
  | .inr (.inl _), .inr (.inl _) => inferInstanceAs (Decidable False)
  | .inr (.inl _), .inr (.inr _) => inferInstanceAs (Decidable True)
  | .inr (.inr _), .inr (.inl _) => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inr (.inr _) => inferInstanceAs (Decidable False)

def graph (r : ℕ) : SimpleGraph (Vertex r) := fromRel relation

instance (r : ℕ) : DecidableRel (graph r).Adj :=
  inferInstanceAs (DecidableRel (fromRel (relation (r := r))).Adj)

private theorem adj_of_relation {r : ℕ} {x y : Vertex r} (h : relation x y) :
    (graph r).Adj x y := by
  refine ⟨?_, Or.inl h⟩
  rintro rfl
  rcases x with ⟨s, i⟩ | (i | a)
  · simp [relation] at h
    obtain ⟨hs, ht, _⟩ := h
    exact (show (0 : Fin 2) ≠ 1 by decide) (hs.symm.trans ht)
  · exact h
  · exact h

private theorem connected_of_rank {V : Type} {G : SimpleGraph V} (root : V) (rank : V → ℕ)
    (step : ∀ v, v ≠ root → ∃ u, rank u < rank v ∧ G.Adj u v) : G.Connected := by
  apply (connected_iff_exists_forall_reachable G).mpr
  refine ⟨root, ?_⟩
  have reach : ∀ n : ℕ, ∀ w, rank w = n → G.Reachable root w := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih w hw
    by_cases he : w = root
    · subst w
      exact Reachable.rfl
    · obtain ⟨u, hu, hadj⟩ := step w he
      exact (ih (rank u) (hw ▸ hu) u rfl).trans hadj.reachable
  exact fun v => reach (rank v) v rfl

/-- The labels of the seven branch sets in the concrete Figure 8 model. -/
def owner : Vertex 12 → Fin 7
  | .inl (s, i) => if s = 0 then ![6, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4] i
    else ![4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6] i
  | .inr (.inl i) => ⟨i.val % 2, by omega⟩
  | .inr (.inr a) => a.castLE (by decide)

def root : Fin 7 → Vertex 12 :=
  ![hub 0, hub 1, rail 0 1, rail 0 5, rail 0 11, rail 1 3, rail 0 0]

private def rank : Vertex 12 → ℕ
  | .inl (s, i) => if s = 0 then ![0, 0, 1, 2, 3, 0, 1, 2, 3, 4, 1, 0] i
    else ![1, 2, 3, 0, 1, 2, 3, 4, 4, 3, 2, 1] i
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

private theorem root_owned : ∀ i, owner (root i) = i := by decide

private theorem owner_step :
    ∀ v, v ≠ root (owner v) →
      ∃ u, owner u = owner v ∧ rank u < rank v ∧ (graph 12).Adj u v := by decide

private theorem owner_contact :
    ∀ i j, i ≠ j → ∃ x y, owner x = i ∧ owner y = j ∧ (graph 12).Adj x y := by decide

/-- The Figure 8 certificate. -/
def figure8 : MinorModel (clique 7) (graph 12) where
  bag i := {v | owner v = i}
  connected i := by
    apply connected_of_rank ⟨root i, root_owned i⟩ (fun v => rank v.val)
    intro v hv
    obtain ⟨u, hu, hlt, hadj⟩ := owner_step v.val (fun h => hv (Subtype.ext (h.trans
      (congrArg root v.property))))
    exact ⟨⟨u, hu.trans v.property⟩, hlt, hadj⟩
  disjoint := fun _ _ hij => Set.disjoint_left.mpr (fun _ hi hj => hij (hi.symm.trans hj))
  contact := by
    intro i j hij
    obtain ⟨x, y, hx, hy, hadj⟩ := owner_contact i j hij
    exact ⟨x, hx, y, hy, hadj⟩

theorem twelve_hasK7Minor : HasK7Minor (graph 12) := ⟨figure8⟩

/-- Shortening fixes the first eleven rail vertices, contracts the remaining
tail of each rail into position eleven, and discards vanes after the sixth. -/
def shorten {r : ℕ} : Vertex r → Option (Vertex 12)
  | .inl (s, i) => some (rail s ⟨min i.val 11, by omega⟩)
  | .inr (.inl i) => if h : i.val < 6 then some (vane ⟨i.val, h⟩) else none
  | .inr (.inr a) => some (hub a)

private def keep {r : ℕ} (h : 12 ≤ r) : Vertex 12 → Vertex r
  | .inl (s, i) => rail s (i.castLE h)
  | .inr (.inl i) => vane (i.castLE (by omega))
  | .inr (.inr a) => hub a

private theorem shorten_keep {r : ℕ} (h : 12 ≤ r) (x : Vertex 12) :
    shorten (keep h x) = some x := by
  rcases x with ⟨s, i⟩ | (i | a)
  · simp [shorten, keep, Nat.min_eq_left (show i.val ≤ 11 by omega)]
  · have hi : i.val < 6 := i.isLt
    simp [shorten, keep, hi]
  · rfl

private def railRank {r : ℕ} : Vertex r → ℕ
  | .inl (_, i) => i.val
  | .inr _ => 0

private theorem shorten_rail_step {r : ℕ} (h : 12 ≤ r) (s : Fin 2) (j : Fin 12)
    {x : Vertex r} (hx : shorten x = some (rail s j)) (hne : x ≠ keep h (rail s j)) :
    ∃ y, shorten y = some (rail s j) ∧ (graph r).Adj y x ∧ railRank y < railRank x := by
  rcases x with ⟨t, i⟩ | (k | a)
  · simp only [shorten, rail, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, hi⟩ := hx
    have he : min i.val 11 = j.val := congrArg Fin.val hi
    have hlt : 11 < i.val := by
      by_contra! hh
      apply hne
      have hij : i.val = j.val := by omega
      simp [keep, rail, Fin.ext_iff, hij]
    let k : Fin r := ⟨i.val - 1, by omega⟩
    have hk : min k.val 11 = j.val := by dsimp [k]; omega
    have hk' : k.val + 1 = i.val := by dsimp [k]; omega
    exact ⟨rail t k, by simp [shorten, hk],
      adj_of_relation (Or.inl ⟨rfl, hk'⟩), by dsimp [railRank, k]; omega⟩
  · simp only [shorten] at hx
    split at hx <;> simp [vane, rail] at hx
  · simp [shorten, hub, rail] at hx

private theorem shorten_nonrail {r : ℕ} (h : 12 ≤ r) {x z} (hz : shorten z = some x)
    (hx : ∀ s j, x ≠ rail s j) : z = keep h x := by
  rcases x with ⟨s, j⟩ | (i | a)
  · exact (hx s j rfl).elim
  · rcases z with ⟨t, k⟩ | (k | b)
    · simp [shorten] at hz
    · simp only [shorten] at hz
      split at hz
      · simpa [keep, Fin.ext_iff, vane] using hz
      · simp at hz
    · simp [shorten, hub] at hz
  · rcases z with ⟨t, k⟩ | (k | b)
    · simp [shorten] at hz
    · simp only [shorten] at hz
      split at hz <;> simp_all [vane]
    · simpa [shorten, keep, hub] using hz

private theorem shorten_contact {r : ℕ} (h : 12 ≤ r) {x y : Vertex 12}
    (hr : relation x y) :
    ∃ u v, shorten u = some x ∧ shorten v = some y ∧ (graph r).Adj u v := by
  rcases x with ⟨s, i⟩ | (k | a)
  · rcases y with ⟨t, j⟩ | (l | b)
    · rcases hr with (hstep | hjoin | hrung)
      · exact ⟨keep h _, keep h _, shorten_keep h _, shorten_keep h _,
          adj_of_relation (Or.inl hstep)⟩
      · rcases hjoin with ⟨hst, hi, hj⟩
        let last : Fin r := ⟨r - 1, by omega⟩
        have hm : min last.val 11 = i.val := by dsimp [last]; omega
        exact ⟨rail s last, keep h _, by simp [shorten, hm], shorten_keep h _,
          adj_of_relation (Or.inr (Or.inl ⟨hst, by dsimp [last]; omega, hj⟩))⟩
      · rcases hrung with ⟨hs, ht, rfl, hpar⟩
        exact ⟨keep h _, keep h _, shorten_keep h _, shorten_keep h _,
          adj_of_relation (Or.inr (Or.inr ⟨hs, ht, rfl, hpar⟩))⟩
    · exact ⟨keep h _, keep h _, shorten_keep h _, shorten_keep h _, adj_of_relation hr⟩
    · exact hr.elim
  · rcases y with _ | (_ | _)
    · exact hr.elim
    · exact hr.elim
    · exact ⟨keep h _, keep h _, shorten_keep h _, shorten_keep h _, adj_of_relation trivial⟩
  · rcases y with _ | (_ | _)
    · exact hr.elim
    · exact hr.elim
    · exact hr.elim

/-- The two tail bags preserve opposite-rail end joins. The centres of the
first six marked vanes and both hubs have singleton preimages. -/
def tailModel {r : ℕ} (h : 12 ≤ r) : MinorModel (graph 12) (graph r) where
  bag x := {v | shorten v = some x}
  connected x := by
    let start : ↥{v : Vertex r | shorten v = some x} := ⟨keep h x, shorten_keep h x⟩
    by_cases hrail : ∃ s j, x = rail s j
    · obtain ⟨s, j, rfl⟩ := hrail
      apply connected_of_rank start (fun v => railRank v.val)
      intro v hv
      obtain ⟨u, hu, hadj, hlt⟩ := shorten_rail_step h s j v.property
        (fun he => hv (Subtype.ext he))
      exact ⟨⟨u, hu⟩, hlt, hadj⟩
    · apply (connected_iff_exists_forall_reachable _).mpr
      refine ⟨start, ?_⟩
      intro v
      have hv : v = start := Subtype.ext (shorten_nonrail h v.property
        (fun s j hxs => hrail ⟨s, j, hxs⟩))
      exact hv ▸ Reachable.rfl
  disjoint := fun _ _ hij => Set.disjoint_left.mpr
    (fun _ hi hj => hij (Option.some.inj (hi.symm.trans hj)))
  contact := by
    intro x y hadj
    rcases hadj.2 with hr | hr
    · obtain ⟨u, v, hu, hv, huvadj⟩ := shorten_contact h hr
      exact ⟨u, hu, v, hv, huvadj⟩
    · obtain ⟨v, u, hv, hu, hvuadj⟩ := shorten_contact h hr
      exact ⟨u, hu, v, hv, hvuadj.symm⟩

theorem twelve_minor_of_long {r : ℕ} (h : 12 ≤ r) : IsMinor (graph 12) (graph r) :=
  ⟨tailModel h⟩

theorem twelve_minor_of_twentyFour : IsMinor (graph 12) (graph 24) :=
  twelve_minor_of_long (by decide)

theorem long_hasK7Minor {r : ℕ} (h : 12 ≤ r) : HasK7Minor (graph r) :=
  twelve_hasK7Minor.trans (twelve_minor_of_long h)

theorem twentyFour_hasK7Minor : HasK7Minor (graph 24) := long_hasK7Minor (by decide)

/-- Lift the twisted two-pinwheel model through any routed copy of the
twenty-four-rung graph in the host. -/
theorem hasK7Minor_of_twentyFour {V : Type} {G : SimpleGraph V}
    (M : IsMinor (graph 24) G) : HasK7Minor G :=
  twentyFour_hasK7Minor.trans M

end Paper2.MobiusPinwheel
