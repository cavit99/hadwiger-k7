import BipartiteContractibility.MainTheorem
import BipartiteContractibility.RadiusTwo
import BipartiteContractibility.Flow
import BipartiteContractibility.Examples

namespace BipartiteContractibility

universe u

/-- Corollary 4.1: a finite bipartite flow of minimum demand degree two
has a minor model rooted at all terminals. -/
theorem bipartite_flow_minor : BipartiteFlowProperty.{u,u} := by
  intro T _ H side hs hd V _ G r F
  exact bipartite_flow_of_contractible (bipartite_contractible H ⟨side, hs⟩) hs hd F

theorem bipartite_flow_minor_of_degree {T V : Type u} [Finite T] [Finite V]
    {H : SimpleGraph T} [∀ i, Fintype (H.neighborSet i)] {G : SimpleGraph V}
    {s : T → Bool} {r : T ↪ V} (hs : Bipartition H s) (hd : ∀ i, 2 ≤ H.degree i)
    (F : IndependentFlow H G r) : Nonempty (RootedModel H G r) :=
  bipartite_flow_minor hs ((twoNeighbours_iff_degree_ge_two H).2 hd) F

end BipartiteContractibility
