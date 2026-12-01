import C21.HelperBasic
import C21.HelperDegreeFive
import C21.HelperEliminate
import C21.HelperFinish
import C21.HelperSplit

/-! Section 4. The rooted two-helper theorem, with Dvořák's five-root
target theorem and the rooted DNR maximal-fragment replacement as inputs. -/

namespace C21.Graph

open RootedSeparation HelperReductions

/-- Lemma 4.7. A degree-five nonroot in a closed minimum instance admits a
split-off. Either orientation of its density-one fragment contradicts
minimality after contraction in the clique-completed graph. -/
theorem HelperReductions.degreeSix (targets : RootedTargets) (red : RootedReduction)
    {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}
    (min : Minimal G r A) (closed : A = (rootSet r)ᶜ)
    (proper : ProperDensity G A) (degree : ∀ x ∈ A, 5 ≤ G.deg x)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card) :
    ∀ x ∈ A, 6 ≤ G.deg x := by
  have conn := HelperEliminate.completionConnected closed (nonemptySide min) internal
  have rootDeg := rootDegree min proper internal
  have noPair : ∀ p ∈ A, ∀ q ∈ A, G.graph.Adj p q → G.deg p = 5 → G.deg q = 5 →
      G.trianglesOn p q = 3 → False := by
    intro p hp q hq edge dp dq tri
    have bound := degreeFivePairCodegree targets red min internal proper hp hq edge dp dq
    omega
  intro v hv
  apply Nat.le_of_not_lt
  intro low
  have deg : G.deg v = 5 := by have := degree v hv; omega
  obtain ⟨a,b,va,vb,ab,miss⟩ := degreeFiveNonedge r A min.1.1 internal min.1.2.2.2 hv deg
    ((rootNeighbours min proper internal hv).trans (by decide))
  obtain ⟨Y,strict,size,bd,rho,vbd,orientation⟩ := HelperSplit.splitWitness min proper internal
    hv deg va vb ab miss
  have sub := (Finset.ssubset_iff_subset_ne.mp strict).1
  rcases orientation with ⟨ya,_,unique⟩|⟨yb,_,unique⟩
  · exact HelperEliminate.splitImpossible min conn degree rootDeg noPair hv deg va vb ab miss
      sub size bd rho vbd ya unique
  · exact HelperEliminate.splitImpossible min conn degree rootDeg noPair hv deg vb va ab.symm
      (fun e => miss e.symm) sub size bd rho vbd yb unique

/-- Theorem 4.1. Every four-light five-rooted side of density at least two
contains the prescribed roots and two helper bags with at least ten contacts. -/
theorem rootedHelpers (targets : RootedSeparation.RootedTargets)
    (rootedReduction : HelperReductions.RootedReduction) : RootedSeparation.RootedHelpers := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨_,_,_,min₀⟩ := minimumCounterexample failure
  obtain ⟨G,r,A,min,closed⟩ := closedMinimum min₀
  have proper := properDensity rootedReduction min
  have degree := degreeFive min proper
  have internal := internalFive rootedReduction min degree
  apply HelperFinish.atomContradiction min.1.1 internal min.1.2.2.2 (densityTwo min proper internal)
    (degreeSix targets rootedReduction min closed proper degree internal) proper
  intro v hv u edge few
  obtain ⟨U,strict,ne,order,vb,ub,_,_⟩ := HelperContraction.blocker edge min hv internal proper few
  exact ⟨U,strict,ne,order,vb,ub⟩

end C21.Graph

#print axioms C21.Graph.rootedHelpers
