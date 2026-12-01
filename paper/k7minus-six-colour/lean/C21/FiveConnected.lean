import C21.FiveConnBalancedOrientation
import C21.FiveConnCutComponents
import C21.FiveConnEligibility
import C21.FiveConnEnd
import C21.FiveConnLinkage

/-! The five-connected equality case of the extremal theorem (Theorem 1.2). -/

namespace C21.Graph

open RootedSeparation FragmentEnd FiveConn

/-- Every five-connected graph with at least four times its order minus eight
edges contains a seven-clique minus an edge as a minor, or is isomorphic to
the complete four-partite graph with parts of size two. -/
theorem fiveConnectedException
    (rst : DegreeSix.FourTerminalBound)
    (targets : RootedSeparation.RootedTargets)
    (helpers : RootedSeparation.RootedHelpers)
    (reduction : RootedSeparation.DNR_Reduction)
    (extract : RootedSeparation.DNR_Extraction) :
    ∀ G : Graph, KConnected 5 G → 4 * G.n ≤ G.edges + 8 →
      IsMinor k7minus G.graph ∨ Nonempty (G.graph ≃g crossPolytope) := by
  apply of_no_minimal
  intro G h
  have sharp := FiveConn.extremal rst targets helpers reduction extract
  have eqn := exact_edges sharp h
  have ori := orientationEquality sharp h targets helpers
  have nh := noHeavyOfOrientation h.five h.free targets helpers ori
  have joined := cutJoined h.five h.free (by unfold globalDensity; omega) targets ori
  have d5 : ∃ v, G.deg v = 5 := by
    by_contra! none
    exact noMinDegSix rst targets h.five (FiveConn.order h) h.dense (by omega) h.free
      (fun P pr => (ori P pr).2) nh (edgeCut h) (fun v => by have := degree_of_connected h.five v; have := none v; omega)
  have pairs (W : Finset (Fin G.n)) (pr : ProperFiveFragment G W) (sz : W.card = 2) :
      density G W ≤ 1 := by
    apply pairLow h.five h.dense h.free sevenDense _ W pr sz
    intro P proper heavy
    obtain ⟨_,b,lo,_⟩ := ori P proper
    cases b
    · exact lo
    · change density G (P.openSide false) ≤ 1 at lo
      omega
  exact eliminateEnds sharp targets h ori joined nh d5 fun v degree =>
    sparseOfEligible targets sharp h nh pairs degree (eligible h degree)

end C21.Graph

#print axioms C21.Graph.fiveConnectedException
