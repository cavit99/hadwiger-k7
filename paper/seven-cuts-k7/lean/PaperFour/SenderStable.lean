import PaperFour

namespace PaperFour.SenderStable
open C21 C21.Graph Finset
open scoped Classical
theorem sender_stable : ∀ (G : Graph) (I L W F Z : Finset (Fin G.n)) (p : Fin G.n → ℕ), Z ⊆ I.filter (fun x => p x = 5) → (∀ v ∈ I, 5 ≤ p v ∧ G.deg v ≤ p v + 2 ∧ (p v = 5 → G.deg v = 7 ∧ W \ F ⊆ G.neighbours v)) → (∀ z ∈ Z, ∀ v ∈ I ∪ L, G.graph.Adj z v → 8 ≤ G.deg v ∧ (W \ F ⊆ G.neighbours v → 9 ≤ G.deg v)) → G.graph.IsIndepSet (↑Z : Set (Fin G.n)) := by
  intro G I L W F Z p hZ hI hAdj
  intro z hz v hv _ hadj
  have hvZ : v ∈ Z := hv
  obtain ⟨hvI, hp⟩ := Finset.mem_filter.mp (hZ hvZ)
  have hdeg : G.deg v = 7 := ((hI v hvI).2.2 hp).1
  have hvIL : v ∈ I ∪ L := Finset.mem_union.mpr (Or.inl hvI)
  have hge := (hAdj z hz v hvIL hadj).1
  rw [hdeg] at hge
  exact (by decide : ¬ 8 ≤ 7) hge

end PaperFour.SenderStable

#print axioms PaperFour.SenderStable.sender_stable
