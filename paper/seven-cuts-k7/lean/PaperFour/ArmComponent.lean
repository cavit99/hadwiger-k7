import PaperFour.Bundle

namespace PaperFour.ArmComponent
open C21 C21.Graph Finset
open scoped Classical
theorem arm_component : ∀ (G : Graph) (A S : Finset (Fin G.n)), ∀ a ∈ A \ S, let C := (A \ S).filter (fun u => Within G.graph (fun z => z ∈ A \ S) a u); a ∈ C ∧ C ⊆ A \ S ∧ (∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ A \ S) x y) ∧ (∀ x ∈ C, ∀ y ∈ A \ S, G.graph.Adj x y → y ∈ C) := by
  classical
  intro G A S a ha
  dsimp only
  refine ⟨Finset.mem_filter.mpr ⟨ha, Within.refl ha⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x hx y hy
    exact ((Finset.mem_filter.mp hx).2.reverse).trans (Finset.mem_filter.mp hy).2
  · intro x hx y hy hxy
    exact Finset.mem_filter.mpr ⟨hy, (Finset.mem_filter.mp hx).2.step hxy hy⟩

end PaperFour.ArmComponent

#print axioms PaperFour.ArmComponent.arm_component
