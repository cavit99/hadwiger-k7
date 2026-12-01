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
import C21.BilightGlobal
import C21.RootedHelpers
import C21.FiveConnected

namespace C21.Graph

/-- The full five-connected equality statement (Theorem 1.2), proved in
`fiveConnectedException` and `fiveConnectedException_complete`. -/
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

/-- The sharp 4-bilight bound and six-colourability from the named literature
inputs and the five-root helper theorem. -/
theorem sharp_and_C21_of_literature (dnr : DNR16) (rst : DegreeSix.FourTerminalBound)
    (targets : RootedSeparation.RootedTargets) (helpers : RootedSeparation.RootedHelpers)
    (reduction : RootedSeparation.DNR_Reduction) (extract : RootedSeparation.DNR_Extraction) :
    Extremal 7 ∧ ColourConclusion :=
  sharp_and_C21 dnr (BilightGlobal.structureAt_seven targets helpers extract reduction) rst

/-- Theorem 2.1. The sharp 4-bilight 4n - 7 bound from the named external literature inputs alone. -/
theorem extremal_seven_complete (rst : DegreeSix.FourTerminalBound)
    (targets : RootedSeparation.RootedTargets)
    (reduction : RootedSeparation.DNR_Reduction)
    (rootedReduction : HelperReductions.RootedReduction)
    (extract : RootedSeparation.DNR_Extraction) :
    Extremal 7 :=
  FiveConn.extremal rst targets (rootedHelpers targets rootedReduction) reduction extract

/-- Theorems 1.1 and 2.1. The sharp 4-bilight bound and six-colourability of K7^- -minor-free
graphs from the named external literature inputs alone. -/
theorem sharp_and_C21_complete (dnr : DNR16) (rst : DegreeSix.FourTerminalBound)
    (targets : RootedSeparation.RootedTargets)
    (reduction : RootedSeparation.DNR_Reduction)
    (rootedReduction : HelperReductions.RootedReduction)
    (extract : RootedSeparation.DNR_Extraction) :
    Extremal 7 ∧ ColourConclusion :=
  sharp_and_C21_of_literature dnr rst targets (rootedHelpers targets rootedReduction) reduction extract

/-- Theorem 1.2. The five-connected 4n - 8 bound with unique exception K_{2,2,2,2}
from the named external literature inputs alone. -/
theorem fiveConnectedException_complete (rst : DegreeSix.FourTerminalBound)
    (targets : RootedSeparation.RootedTargets)
    (reduction : RootedSeparation.DNR_Reduction)
    (rootedReduction : HelperReductions.RootedReduction)
    (extract : RootedSeparation.DNR_Extraction) :
    FiveConnectedException :=
  fiveConnectedException rst targets (rootedHelpers targets rootedReduction) reduction extract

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

#print axioms C21.SmallOrder.seven_le_order
#print axioms C21.Linkage.menger
#print axioms C21.Linkage.menger_paths
#print axioms C21.Graph.FanBags.initial
#print axioms C21.Graph.FanBags.cover
#print axioms C21.Graph.FanBags.component_size
#print axioms C21.Graph.LocalRooted.rootedStar
#print axioms C21.Graph.SmallRooted.rootedAtMostTwo
#print axioms C21.Graph.SmallRooted.rootedTriangle
#print axioms C21.Graph.LocalRooted.rootedDart
#print axioms C21.Graph.contractEdgeWithShoreLift
#print axioms C21.Graph.LocalRooted.no_crossing_unique
#print axioms C21.Graph.LocalRooted.quasiFiveContraction
#print axioms C21.Graph.LocalRooted.QuasiFiveConnected.bilight
#print axioms C21.Graph.HeavyLinkage.noHeavy
#print axioms C21.Graph.BilightGlobal.noPositivePair
#print axioms C21.Graph.BilightGlobal.minimumLowCut
#print axioms C21.Graph.BilightGlobal.min_deg_five
#print axioms C21.Graph.BilightGlobal.five
#print axioms C21.Graph.BilightGlobal.exact_edges_of_five
#print axioms C21.Graph.BilightGlobal.exact_edges
#print axioms C21.Graph.BilightGlobal.restriction_count
#print axioms C21.Graph.BilightGlobal.fullComponent
#print axioms C21.Graph.BilightGlobal.fillMissingEdgeLabelled
#print axioms C21.Graph.neighbourhoodQuotient
#print axioms C21.Graph.BilightGlobal.cliqueNeighbourhood
#print axioms C21.Graph.DegreeFive.contractionLowShore
#print axioms C21.Graph.DegreeFive.splitOffPair
#print axioms C21.Graph.DegreeFive.cycleImpossible
#print axioms C21.Graph.DegreeFive.minDegreeSix
#print axioms C21.Graph.LowSide.double_incident
#print axioms C21.Graph.LowSide.low_vertex
#print axioms C21.Graph.LowSide.small_heavy
#print axioms C21.Graph.LowSide.helpersAt
#print axioms C21.Graph.LowSide.lowSideEdge_of_opposite
#print axioms C21.Graph.LowSide.lowSideEdge
#print axioms C21.Graph.BilightGlobal.large_of_degree
#print axioms C21.Graph.BilightGlobal.min_deg_six
#print axioms C21.Graph.BilightGlobal.large
#print axioms C21.Graph.BilightGlobal.noHeavy
#print axioms C21.Graph.BilightGlobal.low
#print axioms C21.Graph.BilightGlobal.structureAt_seven
#print axioms C21.Graph.sharp_and_C21_of_literature
#print axioms C21.Graph.HelperAtom.maderAtom
#print axioms C21.Graph.HelperIsolator.fiveRootIsolator
#print axioms C21.Graph.rootedHelpers
#print axioms C21.Graph.extremal_seven_complete
#print axioms C21.Graph.sharp_and_C21_complete
#print axioms C21.Graph.fiveConnectedException
#print axioms C21.Graph.fiveConnectedException_complete
