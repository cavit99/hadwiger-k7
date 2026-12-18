import PaperFour.Bundle
import PaperFour.DegreeSum

namespace PaperFour.SideDegrees
open C21 C21.Graph Finset
open scoped Classical
theorem deg_ge_seven (G : Graph) (hK : KConnected 7 G) (x : Fin G.n) : 7 ≤ G.deg x := by
  by_contra h
  have hlt : G.deg x < 7 := (Nat.not_le).mp h
  have hcard : (insert x (G.neighbours x)).card ≤ G.deg x + 1 := by
    rw [← card_neighbours G x]
    exact card_insert_le x (G.neighbours x)
  have hltn : (insert x (G.neighbours x)).card < G.n := by
    have hn : 7 < G.n := hK.1
    omega
  have hex : ∃ b : Fin G.n, b ∉ insert x (G.neighbours x) := by
    by_contra hex
    have hsub : (univ : Finset (Fin G.n)) ⊆ insert x (G.neighbours x) := by
      intro b _hb
      by_contra hmem
      exact hex ⟨b, hmem⟩
    have hle := card_le_card hsub
    rw [card_univ] at hle
    rw [Fintype.card_fin] at hle
    omega
  obtain ⟨b, hb⟩ := hex
  have hbx : b ≠ x := by
    intro hbx
    apply hb
    simp [hbx]
  have hbn : b ∉ G.neighbours x := by
    intro hbn
    apply hb
    simp [hbn]
  have hsep : G.Separated (singleton x) (singleton b) := by
    constructor
    · rw [disjoint_singleton_right]
      intro hbmem
      exact hbx (mem_singleton.mp hbmem)
    · intro a ha c hc hadj
      have hax : a = x := mem_singleton.mp ha
      have hcb : c = b := mem_singleton.mp hc
      rw [hax, hcb] at hadj
      exact hbn ((mem_neighbours G x b).mpr hadj)
  have hboundary : G.boundary (singleton x) ⊆ G.neighbours x := by
    intro v hv
    obtain ⟨_, a, ha, hadj⟩ := Bundle.boundary_mem_iff.mp hv
    have hax : a = x := mem_singleton.mp ha
    rw [hax] at hadj
    exact (mem_neighbours G x v).mpr hadj
  have h7 : 7 ≤ (G.boundary (singleton x)).card :=
    hK.2 (singleton x) (singleton b) (singleton_nonempty x) (singleton_nonempty b) hsep
  have hle : (G.boundary (singleton x)).card ≤ G.deg x := by
    rw [← card_neighbours G x]
    exact card_le_card hboundary
  omega
theorem side_degrees : ∀ (G : Graph) (A T : Finset (Fin G.n)), KConnected 7 G → A.Nonempty → G.boundary A = T →
    7*A.card ≤ (∑ x ∈ A, (A ∩ G.neighbours x).card) + ∑ t ∈ T, (A ∩ G.neighbours t).card := by
  intro G A T hK _hA hT
  refine DegreeSum.interior_degree_sum G A T ?_ ?_ ?_
  · rw [← hT, Finset.disjoint_left]
    intro x hx hxB
    exact (Bundle.boundary_mem_iff.mp hxB).1 hx
  · exact le_of_eq hT
  · intro x _hx
    exact deg_ge_seven G hK x

end PaperFour.SideDegrees

#print axioms PaperFour.SideDegrees.side_degrees
