import PaperFour.Bundle

namespace PaperFour.ReachBlock
open C21 C21.Graph Finset
open scoped Classical
theorem reach_block : ∀ (G : Graph) (P : Fin G.n → Prop) (a : Fin G.n), P a →
    ∃ C : Finset (Fin G.n), a ∈ C ∧ (∀ x, x ∈ C ↔ Within G.graph P a x) ∧
      (∀ x ∈ C, P x) ∧ (G.graph.induce (↑C : Set (Fin G.n))).Connected ∧
      (∀ x ∈ C, ∀ y, G.graph.Adj x y → P y → y ∈ C) := by
  intro G P a ha
  let C : Finset (Fin G.n) := Finset.univ.filter (fun x => Within G.graph P a x)
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Within.refl ha⟩
  · intro x
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
  · intro x hx
    cases (Finset.mem_filter.mp hx).2 <;> assumption
  · have hset : (↑C : Set (Fin G.n)) = {x | Within G.graph P a x} := by
      ext x
      rw [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
      exact and_iff_right (Finset.mem_univ x)
    rw [hset, SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨a, Within.refl ha⟩⟩⟩
    intro u v
    exact (Bundle.within_component_reachable (G := G.graph) (B := P) ha u.property).symm.trans
      (Bundle.within_component_reachable (G := G.graph) (B := P) ha v.property)
  · intro x hx y hxy hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      Within.step (Finset.mem_filter.mp hx).2 hxy hy⟩

end PaperFour.ReachBlock

#print axioms PaperFour.ReachBlock.reach_block
