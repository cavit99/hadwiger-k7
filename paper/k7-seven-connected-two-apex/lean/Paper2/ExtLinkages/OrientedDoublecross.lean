module

public import Paper2.ExtLinkages.DoublecrossCases
import Paper2.ExtLinkages.JoinedDoublecross
import Paper2.ExtLinkages.MixedDoublecross

/-! The minor theorem for all connector placements. -/

@[expose] public section

namespace Paper2.ExtLinkages

open GraphMinor.GM09

/-- The mixed outer-gap placement forces a six-clique minor in a
sufficiently nested society with arbitrary vertex and edge types. -/
theorem separated_doublecross_mixed_outer_gap_minor_of_nested_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E), IsNestedSociety S L →
      HasMixedOuterGapSeparatedDoublecross S → IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨s, _, hm⟩ := separated_doublecross_mixed_outer_gap_minor_of_deep_nest
  refine ⟨s + 2, by omega, mixed_outer_gap_doublecross_minor_transfer (s := s) ?_⟩
  intro W _ G S hSG hn h
  obtain ⟨U, N, htr, D, C, _, hC⟩ := hn
  obtain ⟨T, hcomp, _⟩ := htr.exists_composition
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hi⟩ := h
  exact hm le_rfl hSG hcomp ⟨D, C, hC⟩ hΩ hcw hP hd hQ ha hb hi

/-- Every oriented separated doublecross forces a six-clique minor in
a sufficiently deep nest. -/
theorem separated_doublecross_minor_of_nested_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E), IsNestedSociety S L →
      HasSeparatedDoublecrossOriented S → IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨j, _, hj⟩ := separated_doublecross_joined_bumps_minor_of_nested_society
  obtain ⟨o, _, ho⟩ := separated_doublecross_mixed_outer_gap_minor_of_nested_society
  exact separated_doublecross_minor_of_nested_society_of_joined_cases ⟨j, hj⟩ ⟨o, ho⟩

end Paper2.ExtLinkages
