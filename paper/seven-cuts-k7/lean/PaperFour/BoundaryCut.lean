import PaperFour.Bundle

namespace PaperFour.BoundaryCut
open C21 C21.Graph Finset
open scoped Classical
theorem boundary_cut : ∀ (G : Graph) (A B E : Finset (Fin G.n)), KConnected 7 G → G.Separated A B → B.Nonempty →
    E ⊆ A → E.Nonempty → (G.boundary E).card ≤ 7 →
    (G.boundary E).card = 7 ∧ PaperFour.Cut G (G.boundary E) ∧ Disjoint B (G.boundary E) := by
  intro G A B E hK hsep hB hEA hE hcard
  obtain ⟨_, hconn⟩ := hK
  obtain ⟨hAB, hno⟩ := hsep
  have hdis : Disjoint E B := by
    rw [Finset.disjoint_left] at hAB ⊢
    intro x hxE
    exact hAB (hEA hxE)
  have hnoE : ∀ a ∈ E, ∀ b ∈ B, ¬ G.graph.Adj a b := by
    intro a ha b hb
    exact hno a (hEA ha) b hb
  have hsepE : G.Separated E B := And.intro hdis hnoE
  have hge : 7 ≤ (G.boundary E).card := hconn E B hE hB hsepE
  have heq : (G.boundary E).card = 7 := Nat.le_antisymm hcard hge
  have hBE : Disjoint B (G.boundary E) := by
    rw [Finset.disjoint_left]
    intro b hb hbnd
    obtain ⟨_, a, ha, hadj⟩ := Bundle.boundary_mem_iff.mp hbnd
    exact hnoE a ha b hb hadj
  have hET : Disjoint E (G.boundary E) := by
    rw [Finset.disjoint_left]
    intro e he heT
    exact (Bundle.boundary_mem_iff.mp heT).1 he
  refine ⟨heq, ?_, hBE⟩
  obtain ⟨b, hb⟩ := hB
  exact ⟨E, ⟨hE, ⟨hET, ⟨subset_refl _, ⟨b, ⟨Finset.disjoint_right.mp hdis hb, Finset.disjoint_left.mp hBE hb⟩⟩⟩⟩⟩⟩

end PaperFour.BoundaryCut

#print axioms PaperFour.BoundaryCut.boundary_cut
