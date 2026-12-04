module

public import Paper2.ExtKNTW18Nest.SplitNestRestoration
public import Paper2.HighTangle.Society
import Paper2.ExtKNTW18.OrderedRegionClassification
import Paper2.ExtKNTW18Leaps.SimpleUpgrade

@[expose] public section

namespace Paper2.Integration

theorem kntwlarge_1_8_unconditional : HighTangle.KNTWlarge_1_8 := by
  intro s hs
  obtain ⟨k, hk, classify⟩ := ExtKNTW18Nest.kntwlarge_1_8_simple_of_two_s_plus_one
    ExtKNTW18Leaps.leapUpgradeAtDepth25Simple ExtKNTW18.bounded_depth_classification s hs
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
