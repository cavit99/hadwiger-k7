import SevenColour.Incidence

namespace SevenColour
open C21 C21.Graph

def InFive (G : Graph) (u : Fin G.n) : Prop :=
  ∃ T : Finset (Fin G.n), T.card = 5 ∧ u ∈ T ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G.graph.Adj i j

noncomputable def goodNine (G : Graph) := by
  classical exact Finset.univ.filter (fun u => G.deg u = 9 ∧ ¬ InFive G u)

theorem goodNine_degree (G : Graph) : ∀ u ∈ goodNine G, G.deg u = 9 := by
  classical
  intro u hu
  exact (Finset.mem_filter.mp hu).2.1

def TwoTriangles (G : Graph) (X : Finset (Fin G.n)) : Prop :=
  ∀ u ∈ X, ∀ v, G.graph.Adj u v → 2 ≤ G.trianglesOn u v

end SevenColour
