module


public import Paper2.Basic

@[expose] public section

namespace Paper2

open scoped BigOperators

/-- The manuscript's bound for one round of homogenisation. -/
def homogenisationBound (n m : ℕ) : ℕ := (m + 2) ^ (n + 1) * (n + 1).factorial

def sectionCount (w : ℕ) : ℕ :=
  let u := w + w.choose 2
  let expand := homogenisationBound u
  let cylinder := (1000 * (w + 1) ^ 3) ^ (w + 1) * w.factorial
  let group := 100 * (w + 2) ^ 2
  let buffers := 10 ^ 5 * (w + 2) ^ 6
  let length := 10 ^ 9 * (w + 2) ^ 8 * (cylinder + 1)
  expand (expand (group * (buffers + 1) * (length + 5) + 10))

def chainOrderBound (w m : ℕ) : ℕ :=
  (w + 1) * ∑ i ∈ Finset.range (m ^ (w - 6)), (5 * (w + 1).choose 6) ^ i

def N₀ (w : ℕ) : ℕ :=
  if w < 7 then 1 else 1 + chainOrderBound w (sectionCount w)

/-- The conclusion of the manuscript's high-tangle theorem. -/
def HighTangleConclusion : Prop :=
  ∃ θ : ℕ, 1 ≤ θ ∧ ∀ {n} (G : SimpleGraph (Fin n)),
    IsSevenConnected G → ¬ HasK7Minor G →
    (∃ t ≥ θ, HasTangle G t) → IsTwoApex G

/-- The conclusion of the manuscript's bounded-treewidth theorem. -/
def BoundedTreewidthConclusion : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ {n} (G : SimpleGraph (Fin n)),
    IsSevenConnected G → ¬ HasK7Minor G → Treewidth G ≤ w →
    N₀ w ≤ n → IsTwoApex G

/-- Section 4 and Section 5 proof obligations of Paper 2. They are explicit
parameters of the introduction until their proofs have been formalised. -/
structure PaperObligations : Prop where
  highTangle : HighTangleConclusion
  boundedTreewidth : BoundedTreewidthConclusion

theorem theorem_1_1 (paper : PaperObligations) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G := by
  obtain ⟨θ, hθ, high⟩ := paper.highTangle
  let w := max 1 (3 * θ - 1)
  refine ⟨N₀ w, ?_⟩
  intro n G hconn hfree horder
  by_cases ht : (3 * θ : ℤ) ≤ Treewidth G
  · exact high G hconn hfree ⟨θ, le_rfl, hasTangle_of_treewidth hθ ht⟩
  · apply paper.boundedTreewidth w (le_max_left _ _) G hconn hfree _ horder
    have hw : 3 * θ - 1 ≤ w := le_max_right _ _
    omega

end Paper2
