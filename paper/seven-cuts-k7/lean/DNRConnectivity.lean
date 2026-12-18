import Paper2Adapters
import MaderEdgeBound
import Paper2.Corollaries
import Paper2.ExtMader.Mader1968b

namespace C21.Graph

theorem critical_iff_paper2 (G : Graph) :
    G.Critical ↔ Paper2.MinorMinimalNonSixColourable G.graph := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m H hminor hempty
    rcases hminor with ⟨hm⟩
    apply h.2 (⟨m, H⟩ : Graph)
    refine ⟨⟨C21.Model.ofPaper2 hm⟩, ?_⟩
    intro hne
    rcases hne with ⟨e⟩
    exact IsEmpty.false e
  · intro h
    refine ⟨h.1, ?_⟩
    intro H hprop
    rcases hprop.1 with ⟨hm⟩
    exact h.2 H.graph ⟨C21.Model.toPaper2 hm⟩ ⟨fun e => hprop.2 ⟨e⟩⟩

theorem no_clique_seven_iso (G : Graph) (free : ¬ IsMinor k7minus G.graph) :
    IsEmpty (G.graph ≃g Paper2.clique 7) := by
  refine ⟨fun e => ?_⟩
  apply free
  refine ⟨C21.Model.ofInjectiveHom (⇑e.symm) e.symm.injective ?_⟩
  intro i j hij
  exact (e.symm.map_adj_iff).mpr hij.1

theorem dnr16_connectivity (G : Graph) (free : ¬ IsMinor k7minus G.graph)
    (critical : G.Critical) : KConnected 7 G := by
  exact C21.Graph.ofPaper2Connected 7 G
    (Paper2.Mader1968b G.graph
      (Paper2.colourable_seven_of_minorMinimal ((critical_iff_paper2 G).mp critical))
      ((critical_iff_paper2 G).mp critical)
      (no_clique_seven_iso G free))

theorem dnr16_iff_density :
    DNR16 ↔ ∀ G : Graph, ¬ IsMinor k7minus G.graph → G.Critical → 4 * G.n ≤ G.edges + 2 := by
  constructor
  · intro hD G hfree hcrit
    exact (hD G hfree hcrit).2
  · intro hdens G hfree hcrit
    exact ⟨dnr16_connectivity G hfree hcrit, hdens G hfree hcrit⟩

end C21.Graph
