import PaperFour.ExtendPartition
import PaperFour.PartitionContact

namespace PaperFour.TripodPartition
open C21 C21.Graph Finset
open scoped Classical
theorem tripod_partition : ∀ (G : Graph) (E X Y : Finset (Fin G.n)), (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) → X ⊆ E → Y ⊆ E → (X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y)) → ∀ D W : Finset (Fin G.n), (∀ x ∈ D, (∃ y ∈ X, G.graph.Adj x y)) → (∀ x ∈ D, (∃ y ∈ Y, G.graph.Adj x y)) → (∀ x ∈ W, (∃ y ∈ E, G.graph.Adj x y)) → ∃ H L : Finset (Fin G.n), X ⊆ H ∧ Y ⊆ L ∧ H ∪ L = E ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧ (∀ x ∈ H, ∀ y ∈ H, Within G.graph (fun z => z ∈ H) x y) ∧ (∀ x ∈ L, ∀ y ∈ L, Within G.graph (fun z => z ∈ L) x y) ∧ (∃ x ∈ H, ∃ y ∈ L, G.graph.Adj x y) ∧ (∀ x ∈ D, (∃ y ∈ H, G.graph.Adj x y)) ∧ (∀ x ∈ D, (∃ y ∈ L, G.graph.Adj x y)) ∧ (∀ x ∈ W, (∃ y ∈ H, G.graph.Adj x y) ∨ (∃ y ∈ L, G.graph.Adj x y)) := by
  intro G E X Y hE hXE hYE hXY D W hDX hDY hWE
  obtain ⟨H, L, hXH, hYL, hcover, hH, hL, hdisj, hconnH, hconnL⟩ :=
    PaperFour.ExtendPartition.extend_partition G E X Y hE hXE hYE hXY
  have hcontact := PaperFour.PartitionContact.partition_contact G E H L
    hE hH hL hdisj hcover
  refine ⟨H, L, hXH, hYL, hcover, hH, hL, hdisj, hconnH, hconnL,
    hcontact, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hadj⟩ := hDX x hx
    exact ⟨y, hXH hy, hadj⟩
  · intro x hx
    obtain ⟨y, hy, hadj⟩ := hDY x hx
    exact ⟨y, hYL hy, hadj⟩
  · intro x hx
    obtain ⟨y, hy, hadj⟩ := hWE x hx
    have hyUnion : y ∈ H ∪ L := by
      rw [hcover]
      exact hy
    rcases Finset.mem_union.mp hyUnion with hyH | hyL
    · exact Or.inl ⟨y, hyH, hadj⟩
    · exact Or.inr ⟨y, hyL, hadj⟩

end PaperFour.TripodPartition

#print axioms PaperFour.TripodPartition.tripod_partition
