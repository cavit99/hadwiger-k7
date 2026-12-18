import PaperFour.Bundle

namespace PaperFour.ArmSmall
open C21 C21.Graph Finset
open scoped Classical
theorem arm_small : ∀ (G : Graph) (C S X rSet : Finset (Fin G.n)), KConnected 7 G → C.Nonempty → S.card ≤ 2 → rSet.card ≤ 1 → X.card = 3 → G.boundary C ⊆ S ∪ rSet ∪ X → ∀ y ∉ C, y ∈ G.boundary C := by
  intro G C S X rSet hK hC hS hr hX hb y hy
  by_contra hyb
  have hsep : G.Separated C {y} := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro z hz hzy
      have heq : z = y := Finset.mem_singleton.mp hzy
      rw [heq] at hz
      exact hy hz
    · intro a ha b hby hab
      have heq : b = y := Finset.mem_singleton.mp hby
      rw [heq] at hab
      exact hyb (PaperFour.Bundle.boundary_mem_iff.mpr ⟨hy, a, ha, hab⟩)
  have hlo : 7 ≤ (G.boundary C).card :=
    hK.2 C {y} hC ⟨y, by simp⟩ hsep
  have hsub := Finset.card_le_card hb
  have hsr : (S ∪ rSet).card ≤ S.card + rSet.card :=
    Finset.card_union_le S rSet
  have hsrx : (S ∪ rSet ∪ X).card ≤ (S ∪ rSet).card + X.card :=
    Finset.card_union_le (S ∪ rSet) X
  omega

end PaperFour.ArmSmall

#print axioms PaperFour.ArmSmall.arm_small
