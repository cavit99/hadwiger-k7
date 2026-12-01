import C21.FiveConnCutSmall
import C21.FiveConnBalanced

/-! The minimum-degree-six elimination of Proposition 5.4. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd SixConnectivity

variable {G : Graph}

/-- The oriented opposite side supplies the rooted clique required by
the low-side edge lemma, including at density minus eight. -/
theorem lowEdgeOnShore (targets : RootedTargets) (five : KConnected 5 G)
    (dense : 4 * G.n ≤ G.edges + 8) (free : ¬IsMinor k7minus G.graph)
    (orient : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) →
      1 ≤ missing G P.roots ∧ ∃ b, density G (P.openSide (!b)) ≤ 1 ∧
        (missing G P.roots : ℤ) + 1 ≤ density G (P.openSide b))
    {A : Finset (Fin G.n)} (frag : ProperFiveFragment G A) (low : density G A ≤ 1)
    (degree : ∀ v ∈ A, 6 ≤ G.deg v) :
    ∃ x ∈ A, ∃ y, G.graph.Adj x y ∧ G.trianglesOn x y ≤ 3 := by
  classical
  apply LowSide.lowSideEdge_of_opposite targets frag five free low degree
  intro P left
  have sum := density_sum P false
  change density G (P.openSide false) + density G (P.openSide true) = _ at sum
  rw [left] at sum
  unfold globalDensity at sum
  have opp : (P.openSide true).Nonempty := by
    by_contra no
    have eq := Finset.not_nonempty_iff_eq_empty.mp no
    have zero : density G (P.openSide true) = 0 := by
      simp [eq,density,incidentCount,incidentEdges]
    omega
  have proper : ∀ b, (P.openSide b).Nonempty := by
    intro b
    cases b
    · exact left ▸ frag.1
    · exact opp
  have positive := (orient P proper).1
  omega

/-- Proposition 5.4 under its cut-orientation, separated-heavy-fragment
and edge-in-five-cut hypotheses. The degree-six and degree-seven terminal
branches use only their respective established inputs. -/
theorem noMinDegSix (rst : DegreeSix.FourTerminalBound) (targets : RootedTargets)
    (five : KConnected 5 G) (order : 9 ≤ G.n) (dense : 4 * G.n ≤ G.edges + 8)
    (sparse : G.edges < 4 * G.n) (free : ¬IsMinor k7minus G.graph)
    (orient : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) →
      ∃ b, density G (P.openSide (!b)) ≤ 1 ∧
        (missing G P.roots : ℤ) + 1 ≤ density G (P.openSide b))
    (noHeavy : NoSeparatedHeavy G) (cut : EdgeInFiveBoundary G)
    (degree : ∀ v, 6 ≤ G.deg v) : False := by
  have oriented (P : FiveCut G) (proper : ∀ b, (P.openSide b).Nonempty) : Oriented P :=
    ⟨cutMissingPositive five free P proper,orient P proper⟩
  have large := fun A f => largeShore five dense free oriented A f (fun v _ => degree v)
  have low : LowSideEdge G := fun _ frag lo =>
    lowEdgeOnShore targets five dense free oriented frag lo (fun v _ => degree v)
  have six := of_oriented_fragments G (by omega) five large (by
    intro P proper
    obtain ⟨pos,b,lo,hi⟩ := oriented P proper
    exact ⟨b,by omega,lo⟩) noHeavy low cut
  have tri : G.Triangles := by
    intro x y e
    by_contra small
    obtain ⟨A,⟨ha,bd,B,hb,sep⟩,_⟩ := cut x y e (by omega)
    have bound := six.2 A B ha hb sep
    omega
  rcases degreeSixOrSeven G degree sparse with d6 | d7
  · have count := DegreeSix.degreeSixBound_of_fourTerminals rst G order six free tri d6
    omega
  · exact free (degreeSevenBranch G order six tri d7)

end C21.Graph.FiveConn
