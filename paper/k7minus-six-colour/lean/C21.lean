import C21.Family
import C21.CoverageClosure
import C21.MappingVerification
import C21.TableVerification
import C21.SplitException
import C21.FragmentEnd
import C21.DegreeSix
import C21.CycleJoin
import C21.SmallOrder
import C21.RootedSeparation
import C21.SixConnectivity

namespace C21.Graph

/-- The full five-connected equality statement. The component proofs below
include the inverse split of the exceptional graph and the all-order lower witness. -/
def FiveConnectedException : Prop := ∀ G : Graph, KConnected 5 G →
  4*G.n ≤ G.edges+8 → IsMinor k7minus G.graph ∨ Nonempty (G.graph ≃g crossPolytope)

theorem nineProfileCoverage : NineProfileCoverage :=
  coverage_of_checks CoverageCheck.tablesValid ProfileEncoding.mappingsValid

/-- The large host only needs the triangle condition at the chosen vertex. -/
theorem degreeSevenAt (G : Graph) (order : 9 ≤ G.n) (conn : KConnected 6 G) (v : Fin G.n)
    (degree : G.deg v = 7) (around : ∀ w, G.graph.Adj v w → 4 ≤ G.trianglesOn v w) :
    IsMinor k7minus G.graph := by
  obtain ⟨D,sub,card,host⟩ := degreeSevenQuotient G order conn v degree
  obtain ⟨r,profile⟩ := nineProfileCoverage G v D degree around sub card
  exact ((NineCases.verified r).trans profile).trans host

theorem degreeSevenBranch : DegreeSevenBranch := by
  rintro G order conn tri ⟨v,degree⟩
  exact degreeSevenAt G order conn v degree (tri v)

theorem sharp_and_C21 (dnr : DNR16) (structural : StructureAt 7)
    (rst : DegreeSix.FourTerminalBound) : Extremal 7 ∧ ColourConclusion :=
  sharp_and_colour_of_structure dnr structural (DegreeSix.degreeSixBound_of_fourTerminals rst) degreeSevenBranch

/-- The individual structural obligations for the five-to-six-connectivity
argument in place of the global six-connectivity input. -/
theorem sharp_and_C21_of_fragments (dnr : DNR16) (rst : DegreeSix.FourTerminalBound)
    (targets : RootedSeparation.RootedTargets) (helpers : RootedSeparation.RootedHelpers)
    (five : ∀ G, MinBad 7 G → KConnected 5 G)
    (large : ∀ G, MinBad 7 G → ∀ A, FragmentEnd.ProperFiveFragment G A → 4 ≤ A.card)
    (noHeavy : ∀ G, MinBad 7 G → SixConnectivity.NoSeparatedHeavy G)
    (low : ∀ G, MinBad 7 G → SixConnectivity.LowSideEdge G) : Extremal 7 ∧ ColourConclusion := by
  apply sharp_and_C21 dnr _ rst
  intro G minimal
  exact SixConnectivity.minBad_six_connected G minimal (five G minimal) targets helpers
    (large G minimal) (noHeavy G minimal) (low G minimal)

end C21.Graph

#print axioms C21.Model.comp
#print axioms C21.eightVertexExclusion
#print axioms C21.sharpWitness
#print axioms C21.CycleJoin.sharpWitness
#print axioms C21.NineCases.verified
#print axioms C21.Graph.degreeSevenQuotient
#print axioms C21.CoverageCheck.tablesValid
#print axioms C21.ProfileEncoding.mappingsValid
#print axioms C21.Graph.degreeSevenAt
#print axioms C21.Graph.degreeSevenBranch
#print axioms C21.SplitException.inverseSplitOfCrossPolytope
#print axioms C21.SmallOrder.denseSmall
#print axioms C21.SmallOrder.eightFreeIff
#print axioms C21.SmallOrder.fiveConnectedEight
#print axioms C21.Graph.FragmentEnd.no_edge_through_end
#print axioms C21.Graph.FragmentEnd.no_family_edge_through_end
#print axioms C21.Graph.DegreeSix.degreeSixBound_of_fourTerminals
#print axioms C21.Graph.RootedSeparation.orientation_minBad
#print axioms C21.Graph.SixConnectivity.minBad_six_connected
#print axioms C21.EightCases.transitionsValid
#print axioms C21.SmallOrder.eightFreeIffOfChecks
#print axioms C21.Graph.properMinor_decreases
#print axioms C21.Graph.minimalFailure
#print axioms C21.Graph.sharp_and_C21
#print axioms C21.Graph.sharp_and_C21_of_fragments
