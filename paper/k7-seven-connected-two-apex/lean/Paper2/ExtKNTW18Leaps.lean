module

public import Paper2.ExtKNTW18Leaps.Jump
public import Paper2.ExtKNTW18Leaps.NestCut
public import Paper2.ExtKNTW18Leaps.FrameLinkage
public import Paper2.ExtKNTW18Leaps.ArcDepth
public import Paper2.ExtKNTW18Leaps.NormalDisc
public import Paper2.ExtKNTW18Leaps.BandSplice
public import Paper2.ExtKNTW18Leaps.BandContacts
public import Paper2.ExtKNTW18Leaps.BandReindex
public import Paper2.ExtKNTW18Leaps.NormalBand
public import Paper2.ExtKNTW18Leaps.CleanCuff
public import Paper2.ExtKNTW18Leaps.InitialTruncation
public import Paper2.ExtKNTW18Leaps.AugmentationShortcuts
public import Paper2.ExtKNTW18Leaps.Exposure
public import Paper2.ExtKNTW18Leaps.CutDepth
public import Paper2.ExtKNTW18Leaps.SourceSlide
public import Paper2.ExtKNTW18Leaps.TargetSlide
public import Paper2.ExtKNTW18Leaps.LeapRerouting
public import Paper2.ExtKNTW18Leaps.RingConvexity
public import Paper2.ExtKNTW18Leaps.Counterexample
public import Paper2.ExtKNTW18Leaps.TripleHubCrosses
public import Paper2.ExtKNTW18Leaps.TripleHubTurtle
public import Paper2.ExtKNTW18Leaps.SimpleUpgrade
public import Paper2.ExtKNTW18Leaps.JumpContacts
public import Paper2.ExtKNTW18Leaps.ExposureContacts
public import Paper2.ExtKNTW18Leaps.StableTransaction
public import Paper2.ExtKNTW18Leaps.FirstBridge
public import Paper2.ExtKNTW18Leaps.NearRural
public import Paper2.ExtKNTW18Leaps.DiverseExit
public import Paper2.ExtKNTW18Leaps.FrameShortening
public import Paper2.ExtKNTW18Leaps.TerminalExchange
public import Paper2.ExtKNTW18Leaps.FourCycleCut
public import Paper2.ExtKNTW18Leaps.FinalOuterExchange
public import Paper2.ExtKNTW18Leaps.CircuitExchange
public import Paper2.ExtKNTW18Leaps.GapSlide
public import Paper2.ExtKNTW18Leaps.TriangleCrossElimination
public import Paper2.ExtKNTW18Leaps.ShortestChain
public import Paper2.ExtKNTW18Leaps.OuterSource
public import Paper2.ExtKNTW18Leaps.HighContactStrip
public import Paper2.ExtKNTW18Leaps.StableTriangle
public import Paper2.ExtKNTW18Leaps.TriangleUpgrade
public import Paper2.ExtKNTW18Leaps.StableVertex
public import Paper2.ExtKNTW18Leaps.VertexMiddleCross
public import Paper2.ExtKNTW18Leaps.VertexTunnel
public import Paper2.ExtKNTW18Leaps.VertexTunnelAdapter
public import Paper2.ExtKNTW18Leaps.VertexUpgrade
public import Paper2.ExtKNTW18Leaps.StripOutcome
import Paper2.ExtKNTW18Leaps.EndpointExample

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

/-- The multigraph counterexample criterion. The lattice construction in
`Counterexample.lean` supplies the society and its witnesses in the
mathematical argument. -/
theorem not_leapUpgradeAtDepth25_of_three_hub_certificate
    {V E : Type} {S T : Society V E} {a b c : V} {P Q : Fin 3 → Graph V E}
    (hconn : S.IsKConnected 6) (hnest : IsNestedSociety S 25)
    (hleap : ExtLinkages.LeapOfFive S)
    (hT : T.G ≤ S.G) (hV : V(T.G) = V(S.G)) (hΩ : T.Ω = S.Ω)
    (hbase : ¬ ∃ A B, T.IsCross A B)
    (hhubs : Disjoint ({a, b, c} : Set V) S.Ω.bar)
    (hextra : ∀ {e x y}, S.G.IsLink e x y → e ∉ E(T.G) →
      x ∈ ({a, b, c} : Set V) ∧ y ∈ ({a, b, c} : Set V) ∧ x ≠ y)
    (hfour : ∀ {x y}, S.G.Adj x y → 4 ≤ {e | S.G.IsLink e x y}.ncard)
    (hcross : ∀ i, S.IsCross (P i) (Q i))
    (hcommon : (⋂ i, V(P i) ∪ V(Q i)) = ∅) :
    ¬ LeapUpgradeAtDepth25 := by
  intro hup
  have hmeet {A B : Graph V E} := interior_meeting_of_three_hubs
    hT hV hhubs hextra (P := A) (Q := B)
  rcases hup S le_rfl hconn hnest hleap with hr | ht | ho
  · exact nearly_rural_exit_false (fun k hk => hconn k (by omega)) hcross hcommon hr
  · exact triangle_deletion_exit_false hfour ⟨P 0, Q 0, hcross 0⟩ ht
  · rcases ho with h | h | h | h
    · exact not_hasTurtle_of_exceptional_paths_meet hΩ hbase hmeet h
    · exact no_threeCrossedPaths_of_common_interior hΩ hbase hmeet h
    · exact no_gridlet_of_common_interior hΩ hbase hmeet h
    · exact no_separatedDoublecross_of_common_interior hΩ hbase hmeet h

end Paper2.ExtKNTW18Leaps
