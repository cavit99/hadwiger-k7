module

public import Paper2.ExtKNTW18Nest.SplitNestRestoration
public import Paper2.HighTangle.Society
import Paper2.ExtKNTW18Leaps.SimpleUpgrade

@[expose] public section

namespace Paper2.Integration

open GraphMinor.GM09

/-- The bounded-depth classification of nested societies used after
the middle-ring split and nest restoration. -/
def BoundedDepthCosmopolitanClassification : Prop :=
  ∀ d : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ {V E : Type} {s : ℕ} (U : Society V E),
    25 ≤ s → U.IsKConnected 6 → ExtKNTW18.IsCosmopolitan U k →
    ExtKNTW18.IsNestedSociety U s → U.HasLinearDecompositionOfDepthLE d →
    ExtKNTW18.IsNearlyRural U ∨ ExtKNTW18.HasSocietyObstruction U

theorem kntwlarge_1_8_of_bounded (hbounded : BoundedDepthCosmopolitanClassification) :
    HighTangle.KNTWlarge_1_8 := by
  intro s hs
  obtain ⟨k, hk, classify⟩ := ExtKNTW18Nest.kntwlarge_1_8_simple_of_two_s_plus_one
    ExtKNTW18Leaps.leapUpgradeAtDepth25Simple hbounded s hs
  refine ⟨k, hk, ?_⟩
  intro V E S hsimple hc hcos hn
  rcases classify S hsimple hc hcos hn with hr | htriangle | ⟨U, N, ht, hnest, ho⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl htriangle)
  · refine Or.inr (Or.inr ⟨U, N, ht, hnest, ?_⟩)
    rcases ho with h | h | h | ⟨Ω, u, v, P, Q, a, b, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨u, v, P, Q, a, b, Ω, h⟩))

end Paper2.Integration
