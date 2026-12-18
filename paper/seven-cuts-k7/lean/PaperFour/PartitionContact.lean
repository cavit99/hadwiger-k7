import PaperFour.FirstExit

namespace PaperFour.PartitionContact
open C21 C21.Graph Finset
open scoped Classical
theorem partition_contact : ∀ (G : Graph) (E H L : Finset (Fin G.n)), (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) → H.Nonempty → L.Nonempty → Disjoint H L → H ∪ L = E → (∃ x ∈ H, ∃ y ∈ L, G.graph.Adj x y) := by
  classical
  intro G E H L hconn hH hL hdisj hunion
  have hHE : H ⊆ E := by
    intro x hx
    rw [← hunion]
    exact Finset.mem_union.mpr (Or.inl hx)
  obtain ⟨z, hzL⟩ := hL
  have hzE : z ∈ E := by
    rw [← hunion]
    exact Finset.mem_union.mpr (Or.inr hzL)
  have hzH : z ∉ H := fun hz => Finset.disjoint_left.mp hdisj hz hzL
  have hne : H ≠ E := by
    intro h
    exact hzH (h ▸ hzE)
  have hproper : H ⊂ E := by
    first
    | exact Finset.ssubset_iff_subset_ne.mpr ⟨hHE, hne⟩
    | exact lt_of_le_of_ne hHE hne
    | exact ⟨hHE, fun h => hzH (h hzE)⟩
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    PaperFour.FirstExit.first_exit G E H hconn hH hproper
  obtain ⟨hyE, hyH⟩ := Finset.mem_sdiff.mp hy
  rw [← hunion] at hyE
  exact ⟨x, hx, y, (Finset.mem_union.mp hyE).resolve_left hyH, hxy⟩

end PaperFour.PartitionContact

#print axioms PaperFour.PartitionContact.partition_contact
