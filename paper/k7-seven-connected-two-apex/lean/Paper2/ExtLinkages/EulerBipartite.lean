module

public import Paper2.External
public import GraphMinor.Crossing.PlanarEuler

public section

namespace Paper2.ExtLinkages

open GraphMinor.Crossing

/-- Euler's edge bound for finite two-colourable plane graphs. -/
theorem eulerBipartite : BipartiteEulerBound := by
  intro W _ J horder hplanar ⟨c⟩
  have hbip : IsBipartiteOn J Set.univ :=
    ⟨fun u => finTwoEquiv (c u), fun _ _ _ _ huv he => c.valid huv (finTwoEquiv.injective he)⟩
  have h := planar_bipartite_edge_bound hplanar hbip (by simpa using horder)
  simpa [edgesOn, edgeCount] using h

end Paper2.ExtLinkages
