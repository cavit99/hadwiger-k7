import SevenColour.Census0
import SevenColour.Census1
import SevenColour.Census2
import SevenColour.Census3
import SevenColour.Census4
import SevenColour.Census5
import SevenColour.Census6
import SevenColour.Census7
import SevenColour.Census8
import SevenColour.CensusInduction
import SevenColour.Terminal

namespace SevenColour.Census
open C21 C21.Graph Kempe Finset

variable {G : Graph} {u : Fin G.n} {U : Finset (Fin G.n)}

set_option maxRecDepth 8192 in
theorem coverage (ok : Restrictions G U) : Reached G U 9 terminals := by
  have l0 : Reached G U 0 parents0 := start
  have l1 : Reached G U 1 parents1 := advance ok l0 checked0
  have l2 : Reached G U 2 parents2 := advance ok l1 checked1
  have l3 : Reached G U 3 parents3 := advance ok l2 checked2
  have l4 : Reached G U 4 parents4 := advance ok l3 checked3
  have l5 : Reached G U 5 parents5 := advance ok l4 checked4
  have l6 : Reached G U 6 parents6 := advance ok l5 checked5
  have l7 : Reached G U 7 parents7 := advance ok l6 checked6
  have l8 : Reached G U 8 parents8 := advance ok l7 checked7
  exact advance ok l8 checked8

theorem local_result (five : FiveTargets) (leaf : AddLeaf)
    (crit : CriticalAt 7 G) (free : ¬ IsMinor K7 G.graph) (degree : G.deg u = 9)
    (ok : Restrictions G (G.neighbours u)) :
    (∀ v, G.graph.Adj u v → 2 ≤ G.trianglesOn u v) ∧
    ∃ T : Finset (Fin G.n), T.card = 3 ∧ ∀ b ∈ T, Eligible G u b := by
  obtain ⟨m,mem,⟨L⟩⟩ := coverage ok _ (Subset.refl _) ((card_neighbours G u).trans degree)
  exact (terminal_checked m mem).apply five leaf crit free
    ⟨L.f,fun x => (mem_neighbours G u x).symm.trans (L.onto x),L.adj⟩

#print axioms coverage
#print axioms local_result
end SevenColour.Census
