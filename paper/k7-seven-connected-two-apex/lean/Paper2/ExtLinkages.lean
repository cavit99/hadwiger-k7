module

public import Paper2.ExtLinkages.EulerBipartite

public import Paper2.ExtLinkages.CylinderReduction
public import Paper2.ExtLinkages.CylinderCertificates
public import Paper2.ExtLinkages.LinkedCylinder
public import Paper2.ExtLinkages.DoubleCrossedCylinder
public import Paper2.ExtLinkages.KomanGeometry
public import Paper2.ExtLinkages.SingularLinkage
public import Paper2.ExtLinkages.SeparatorCover
public import Paper2.ExtLinkages.SpiderPacking
public import Paper2.ExtLinkages.PairedLinkage
public import Paper2.ExtLinkages.SocietyTruncation
public import Paper2.ExtLinkages.BoundaryConfigurations
public import Paper2.ExtLinkages.VorticalDecomposition
public import Paper2.ExtLinkages.NestedSocieties
public import Paper2.ExtLinkages.NestCut
public import Paper2.ExtLinkages.CuffChord
public import Paper2.ExtLinkages.CapCombing
public import Paper2.ExtLinkages.CapDecomposition
public import Paper2.ExtLinkages.ExcursionReturns
public import Paper2.ExtLinkages.ExcursionBlocking
public import Paper2.ExtLinkages.ExcursionWidth
public import Paper2.ExtLinkages.MatchingPerpendicular
public import Paper2.ExtLinkages.IrrelevantVertex
public import Paper2.ExtLinkages.SubdivisionMinor
public import Paper2.ExtLinkages.CapGluing
public import Paper2.ExtLinkages.ScreenWidth
public import Paper2.ExtLinkages.DegreeTwoWidth
public import Paper2.ExtLinkages.LinkageSuppression
public import Paper2.ExtLinkages.CombedCylinder
public import Paper2.ExtLinkages.NestRestriction
public import Paper2.ExtLinkages.TargetWidth
public import Paper2.ExtLinkages.TargetRerouting
public import Paper2.ExtLinkages.TargetTemplate
public import Paper2.ExtLinkages.TargetReturns
public import Paper2.ExtLinkages.TargetSweep
public import Paper2.ExtLinkages.TemplatePaths
public import Paper2.ExtLinkages.TemplateCap
public import Paper2.ExtLinkages.CrossedPaths
public import Paper2.ExtLinkages.LargeSociety
public import Paper2.ExtLinkages.NestDepth
public import Paper2.ExtLinkages.ReversedDoublecross
public import Paper2.ExtLinkages.SeparatedDoublecross
public import Paper2.ExtLinkages.DoublecrossMatching
public import Paper2.ExtLinkages.JoinedDoublecross
public import Paper2.ExtLinkages.MixedDoublecrossTemplate
public import Paper2.ExtLinkages.MixedDoublecross
public import Paper2.ExtLinkages.BranchRerouting
public import Paper2.ExtLinkages.BranchedReturns
public import Paper2.ExtLinkages.SpecialPockets
public import Paper2.ExtLinkages.Turtle
public import Paper2.ExtLinkages.TurtleMatching
public import Paper2.ExtLinkages.TurtleSplit
public import Paper2.ExtLinkages.SimpleSocieties
public import Paper2.ExtLinkages.FiniteSocieties
public import Paper2.ExtLinkages.LargeSocietyMinors
public import Paper2.ExtLinkages.TurtleFork
public import Paper2.ExtLinkages.DoublecrossCases
public import Paper2.ExtLinkages.TurtleForkExtraction
public import Paper2.ExtLinkages.OrientedDoublecross
public import Paper2.ExtLinkages.BufferedFork
public import Paper2.ExtLinkages.TurtleMinor

@[expose] public section

namespace Paper2.ExtLinkages

open GraphMinor.GM09

/-- The four oriented society obstructions force a six-clique minor
in a sufficiently deeply nested society. -/
theorem kntwlarge_11_1_11_2_oriented :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E),
      IsNestedSociety S L → HasSocietyObstructionOriented S →
      IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨t, ht, htmin⟩ := turtle_minor_of_nested_society
  obtain ⟨m, _, hmmin⟩ := crossed_paths_or_gridlet_minor_of_nested_society
  obtain ⟨d, _, hdmin⟩ := separated_doublecross_minor_of_nested_society
  refine ⟨max t (max m d), ht.trans (le_max_left _ _), ?_⟩
  intro V E S hn h
  rcases h with h | h | h | h
  · exact htmin S (hn.of_le (le_max_left _ _)) h
  · exact hmmin S (hn.of_le ((le_max_left _ _).trans (le_max_right _ _))) (Or.inl h)
  · exact hmmin S (hn.of_le ((le_max_left _ _).trans (le_max_right _ _))) (Or.inr h)
  · exact hdmin S (hn.of_le ((le_max_right _ _).trans (le_max_right _ _))) h

end Paper2.ExtLinkages
