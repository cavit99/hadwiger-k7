import PaperFour.ArmTrace

namespace PaperFour.ArmTraceEnd
open C21 C21.Graph Finset
open scoped Classical
theorem arm_trace_end : ∀ (G : Graph) (A M : Finset (Fin G.n)) (x y : Fin G.n), ∀ H : SimpleGraph (Fin G.n), (∀ u v, H.Adj u v ↔ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) → x ∉ A → y ∉ A → x ≠ y → (∀ z ∈ M, z ∈ A ∨ z = x ∨ z = y) → Within H (fun u => u ∈ M) x y → ∃ C ⊆ A ∩ M, C.Nonempty ∧ (∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun z => z ∈ C) u v) ∧ (∃ a ∈ C, G.graph.Adj x a) ∧ (∃ a ∈ C, G.graph.Adj y a) := by
  intro G A M x y H hH hx hy hxy hM hpath
  rcases PaperFour.ArmTrace.arm_trace G A M x y H hH hx hy hxy hM y hpath with
    hgood | hyx | ⟨C, hC, hyC, _⟩
  · exact hgood
  · exact (hxy hyx.symm).elim
  · exact (hy (Finset.mem_inter.mp (hC hyC)).1).elim

end PaperFour.ArmTraceEnd

#print axioms PaperFour.ArmTraceEnd.arm_trace_end
