import PaperFour.IndependentCase
import PaperFour.LowLink
import PaperFour.HighLink
import PaperFour.HighReduce

namespace PaperFour.PairWitness
open C21 C21.Graph Finset
open scoped Classical
theorem pair_witness : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n), G.Critical →
    KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
    u ≠ v → u ∉ T → v ∉ T →
    (∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) →
    ∃ A B : Finset (Fin G.n), A ⊆ T ∧ B ⊆ T ∧ Disjoint A B ∧ A.card = 3 ∧
      B.card ≤ 3 ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, G.graph.Adj x y) := by
  intro G T u v hc hk ht cut huv hu hv comp
  by_cases hi : ∃ U ⊆ T, U.card = 3 ∧ G.graph.IsIndepSet (↑U : Set (Fin G.n))
  · exact IndependentCase.independent_link_witness G T u v hc hk ht cut huv hu hv comp hi
  have tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z := by
    intro x hx y hy z hz hxy hxz hyz
    by_contra! h
    apply hi
    refine ⟨{x,y,z}, by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> assumption, by simp [hxy,hxz,hyz], ?_⟩
    intro a ha b hb hab
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | exact h.1 | exact h.2.1 | exact h.2.2 |
        exact fun e => h.1 e.symm | exact fun e => h.2.1 e.symm | exact fun e => h.2.2 e.symm
  by_cases hl : ∃ w ∈ T, (T ∩ G.neighbours w).card ≤ 3
  · obtain ⟨w, hw, hd⟩ := hl
    exact LowLink.low_link_witness G T ht tri w hw hd
  obtain ⟨R, hr, h6, hd, ha⟩ := HighReduce.delete_one G T ht tri
    (fun x hx => Nat.lt_of_not_ge (fun h => hl ⟨x,hx,h⟩))
  obtain ⟨A,B,hA,hB,rest⟩ := HighLink.high_link_witness G R h6 hd ha
  exact ⟨A,B,hA.trans hr,hB.trans hr,rest⟩

end PaperFour.PairWitness

#print axioms PaperFour.PairWitness.pair_witness
