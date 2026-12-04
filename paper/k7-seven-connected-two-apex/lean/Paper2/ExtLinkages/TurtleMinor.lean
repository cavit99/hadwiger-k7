module

public import Paper2.ExtLinkages.TurtleCases
public import Paper2.ExtLinkages.TurtleOppositeMinor
import Paper2.ExtLinkages.JoinedDoublecross
import Paper2.ExtLinkages.OrientedDoublecross
import Paper2.ExtLinkages.NestDepth

/-! Both disjoint and intersecting turtle bodies force a six-clique
minor in a sufficiently deep nest. -/

@[expose] public section

namespace Paper2.ExtLinkages

open GraphMinor.GM09

/-- A turtle with either kind of neck and possibly intersecting bodies
forces a six-clique minor. -/
theorem turtle_minor_of_nested_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E),
      IsNestedSociety S L → HasTurtle S → IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨d, hd, hdmin⟩ := turtle_disjoint_bodies_minor_of_nested_society
  obtain ⟨m, _, hmmin⟩ := crossed_paths_or_gridlet_minor_of_nested_society
  obtain ⟨j, _, hjmin⟩ := separated_doublecross_joined_bumps_minor_of_nested_society
  obtain ⟨o, _, homin⟩ := separated_doublecross_mixed_outer_gap_minor_of_nested_society
  obtain ⟨f, _, hfmin⟩ := opposite_leg_fork_minor_of_nested_labelled_society
  let s := d + m + j + o + f
  refine ⟨s + 2, by omega, turtle_minor_transfer (s := s) ?_⟩
  intro V _ G S hSG hn ht
  rcases turtle_clockwise_target_cases ht with h | h | (h | h) | h
  · exact hdmin S (hn.of_le (show d ≤ s by dsimp [s]; omega)) h
  · exact hmmin S (hn.of_le (show m ≤ s by dsimp [s]; omega)) h
  · exact hjmin S (hn.of_le (show j ≤ s by dsimp [s]; omega)) h
  · exact homin S (hn.of_le (show o ≤ s by dsimp [s]; omega)) h
  · exact hfmin S hSG (hn.of_le (show f ≤ s by dsimp [s]; omega)) h

end Paper2.ExtLinkages
