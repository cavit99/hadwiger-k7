module

public import Paper2.ExtBridges.FMWPairings
public import Paper2.ExtBridges.FMWFan
public import Paper2.ExtBridges.FMWReduce

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- The rooted-minor implication in Fabila-Monroy and Wood, Theorem 8. -/
theorem rootedK4_of_three_pairings [Finite V] (conn : IsKConnected 3 G)
    (x : Fin 4 ↪ V) (links : ThreePairings G x) :
    ∃ M : MinorModel (clique 4) G, ∀ i, x i ∈ M.bag i := by
  rcases rooted_minor_or_cycle conn x with h | ⟨c, hc, hx⟩
  · exact h
  obtain ⟨e, ⟨R⟩⟩ := fourRootRim_of_cycle hc hx
  obtain ⟨p, q, hp, hq, hd⟩ := (threePairings_iff_forall_opposite x).mp links e
  exact rooted_minor_reindex e (rootedK4_of_rim_and_linkage R p q hp hq hd)

/-- Fabila-Monroy and Wood, Theorem 9, for a prescribed plane embedding. -/
theorem FMW2013_9 [Finite V] (conn : IsKConnected 3 G) (F : PlaneEmbedding G univ)
    (x : Fin 4 ↪ V) :
    (∃ M : MinorModel (clique 4) G, ∀ i, x i ∈ M.bag i) ∨
      ∃ face ∈ F.faces, ∀ i, F.pt (x i) ∈ frontier face := by
  classical
  by_cases h : ThreePairings G x
  · exact Or.inl (rootedK4_of_three_pairings conn x h)
  · exact Or.inr (common_face_of_not_three_pairings conn F x h)

end Paper2.ExtBridges
