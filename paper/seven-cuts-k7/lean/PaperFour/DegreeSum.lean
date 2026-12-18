import PaperFour.Bundle

namespace PaperFour.DegreeSum
open C21 C21.Graph Finset
open scoped Classical
theorem interior_degree_sum : ∀ (G : Graph) (A T : Finset (Fin G.n)), Disjoint A T → G.boundary A ⊆ T →
    (∀ x ∈ A, 7 ≤ G.deg x) →
    7*A.card ≤ (∑ x ∈ A, (A ∩ G.neighbours x).card) + ∑ t ∈ T, (A ∩ G.neighbours t).card := by
  intro G A T hdis hbound hdeg
  have hpart : ∀ x ∈ A, G.neighbours x ⊆ A ∪ T := by
    intro x hx y hy
    by_cases hyA : y ∈ A
    · exact mem_union_left T hyA
    · exact mem_union_right A (hbound (Bundle.boundary_mem_iff.mpr
        ⟨hyA, ⟨x, hx, (G.mem_neighbours x y).mp hy⟩⟩))
  have hsplit : ∀ x ∈ A, (G.neighbours x).card =
      (A ∩ G.neighbours x).card + (T ∩ G.neighbours x).card := by
    intro x hx
    have hdisj : Disjoint (A ∩ G.neighbours x) (T ∩ G.neighbours x) :=
      hdis.mono
        (inter_subset_left : A ∩ G.neighbours x ⊆ A)
        (inter_subset_left : T ∩ G.neighbours x ⊆ T)
    have hU : (A ∩ G.neighbours x) ∪ (T ∩ G.neighbours x) = G.neighbours x := by
      ext y
      constructor
      · intro hy
        rcases mem_union.mp hy with hyI | hyI
        · exact And.right (mem_inter.mp hyI)
        · exact And.right (mem_inter.mp hyI)
      · intro hy
        rcases mem_union.mp (hpart x hx hy) with hyA | hyT
        · exact mem_union_left _ (mem_inter.mpr ⟨hyA, hy⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hyT, hy⟩)
    have hcard := card_union_of_disjoint hdisj
    rw [hU] at hcard
    exact hcard
  have hineq : ∀ x ∈ A, 7 ≤ (A ∩ G.neighbours x).card + (T ∩ G.neighbours x).card := by
    intro x hx
    rw [← hsplit x hx, G.card_neighbours x]
    exact hdeg x hx
  have hsum : 7 * A.card ≤
      (∑ x ∈ A, (A ∩ G.neighbours x).card) + ∑ x ∈ A, (T ∩ G.neighbours x).card := by
    have hs : ∑ x ∈ A, (7 : ℕ) ≤
        ∑ x ∈ A, ((A ∩ G.neighbours x).card + (T ∩ G.neighbours x).card) :=
      sum_le_sum hineq
    rwa [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm, sum_add_distrib] at hs
  have hcross : ∑ x ∈ A, (T ∩ G.neighbours x).card =
      ∑ t ∈ T, (A ∩ G.neighbours t).card := by
    have hboole : ∀ (S N : Finset (Fin G.n)),
        (S ∩ N).card = ∑ u ∈ S, if u ∈ N then 1 else 0 := by
      intro S N
      rw [card_eq_sum_ones]
      exact (sum_ite_mem S N (fun _ => (1 : ℕ))).symm
    have hsym : ∀ (a b : Fin G.n), a ∈ G.neighbours b ↔ b ∈ G.neighbours a := by
      intro a b
      rw [G.mem_neighbours, G.mem_neighbours, G.graph.adj_comm]
    have hL : ∑ x ∈ A, (T ∩ G.neighbours x).card =
        ∑ x ∈ A, ∑ w ∈ T, if w ∈ G.neighbours x then 1 else 0 := by
      refine sum_congr rfl ?_
      intro x _
      exact hboole T (G.neighbours x)
    rw [hL, sum_comm]
    refine sum_congr rfl ?_
    intro t _
    rw [hboole A (G.neighbours t)]
    refine sum_congr rfl ?_
    intro x _
    by_cases htx : t ∈ G.neighbours x
    · rw [if_pos htx, if_pos ((hsym t x).mp htx)]
    · rw [if_neg htx, if_neg (fun hxt => htx ((hsym t x).mpr hxt))]
  rwa [hcross] at hsum

end PaperFour.DegreeSum

#print axioms PaperFour.DegreeSum.interior_degree_sum
