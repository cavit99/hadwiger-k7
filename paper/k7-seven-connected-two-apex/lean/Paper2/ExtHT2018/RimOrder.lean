module

public import Paper2.ExtHT2018.RimModel

/-! The cyclic order needed to contract a free triangular cross.
Indices start at the fourth root, in the interior of the last segment. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

def onRimSegment (a b c : ℕ) (i : ℕ) (s : Fin 3) : Prop :=
  if s = 0 then a ≤ i ∧ i ≤ b else if s = 1 then b ≤ i ∧ i ≤ c else c ≤ i ∨ i ≤ a

def inRimSegment (a b c : ℕ) (i : ℕ) (s : Fin 3) : Prop :=
  if s = 0 then a < i ∧ i < b else if s = 1 then b < i ∧ i < c else c < i ∨ i < a

private def betweenRimPoints (x y z : ℕ) : Prop :=
  x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x

/-- The free feet can be assigned to the three triangle roots and the
fourth root by disjoint cyclic intervals. The bounds cut the rim into
the four successive parts beginning at the fourth root. -/
theorem free_triangular_cross_interval_bounds
    {n a b c i j k l : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < n)
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (hFirst : ∀ s, ¬ (onRimSegment a b c i s ∧ onRimSegment a b c k s))
    (hSecond : ∀ s, ¬ (onRimSegment a b c j s ∧ onRimSegment a b c l s))
    (hEach : ∀ s, inRimSegment a b c i s ∨ inRimSegment a b c j s ∨
      inRimSegment a b c k s ∨ inRimSegment a b c l s) :
    ∃ r t u v : ℕ, 0 < r ∧ r < t ∧ t < u ∧ u < v ∧ v ≤ n ∧
      (r ≤ a ∧ a < t) ∧ (t ≤ b ∧ b < u) ∧ (u ≤ c ∧ c < v) ∧
      (((r ≤ i ∧ i < t) ∧ (u ≤ k ∧ k < v) ∧
          ((t ≤ j ∧ j < u) ∧ (l < r ∨ v ≤ l) ∨ (t ≤ l ∧ l < u) ∧ (j < r ∨ v ≤ j))) ∨
        ((r ≤ j ∧ j < t) ∧ (u ≤ l ∧ l < v) ∧
          ((t ≤ i ∧ i < u) ∧ (k < r ∨ v ≤ k) ∨ (t ≤ k ∧ k < u) ∧ (i < r ∨ v ≤ i)))) := by
  have f₀ := hFirst 0
  have f₁ := hFirst 1
  have f₂ := hFirst 2
  have g₀ := hSecond 0
  have g₁ := hSecond 1
  have g₂ := hSecond 2
  have e₀ := hEach 0
  have e₁ := hEach 1
  have e₂ := hEach 2
  simp [onRimSegment, inRimSegment] at f₀ f₁ f₂ g₀ g₁ g₂ e₀ e₁ e₂
  have choose :
      (0 < i ∧ i < b ∧ b < k ∧
        ¬ betweenRimPoints a i j ∧ ¬ betweenRimPoints c k j ∧
        ¬ betweenRimPoints a i l ∧ ¬ betweenRimPoints c k l) ∨
      (0 < j ∧ j < b ∧ b < l ∧
        ¬ betweenRimPoints a j i ∧ ¬ betweenRimPoints c l i ∧
        ¬ betweenRimPoints a j k ∧ ¬ betweenRimPoints c l k) := by
    simp only [betweenRimPoints]
    omega
  rcases choose with h | h
  · refine ⟨min a i, min b j, min c k, max c k + 1, ?_⟩
    simp only [betweenRimPoints] at h
    omega
  · refine ⟨min a j, min b k, min c l, max c l + 1, ?_⟩
    simp only [betweenRimPoints] at h
    omega

end Paper2.Surfaces.HegdeThomas
