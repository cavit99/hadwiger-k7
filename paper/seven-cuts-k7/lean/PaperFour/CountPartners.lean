import PaperFour

namespace PaperFour.CountPartners
open C21 C21.Graph Finset
open scoped Classical
theorem closedPartners_card_le_two
    {V : Type} {F : Finset V} {R : V → V → Prop} {x : V}
    (huniq : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
      a ≠ b → a ≠ c → b ≠ c → R a b → R a c → False)
    (hx : x ∈ F) :
    (insert x (F.filter fun y => R x y)).card ≤ 2 := by
  classical
  by_cases h : ∃ y ∈ F, y ≠ x ∧ R x y
  · rcases h with ⟨y, hyF, hyx, hRxy⟩
    have hxy : x ≠ y := by
      intro heq
      exact hyx heq.symm
    have hsub : insert x (F.filter fun z => R x z) ⊆ insert x (insert y (∅ : Finset V)) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzx | hzmem
      · exact Finset.mem_insert.mpr (Or.inl hzx)
      · rcases Finset.mem_filter.mp hzmem with ⟨hzF, hRxz⟩
        by_cases hzeq : z = x
        · exact Finset.mem_insert.mpr (Or.inl hzeq)
        · have hzy : z = y := by
            by_contra hzney
            have hxz : x ≠ z := by
              intro heq
              exact hzeq heq.symm
            have hyz : y ≠ z := by
              intro heq
              exact hzney heq.symm
            exact huniq x hx y hyF z hzF hxy hxz hyz hRxy hRxz
          have hziny : z ∈ insert y (∅ : Finset V) := by
            rw [hzy]
            exact Finset.mem_insert.mpr (Or.inl rfl)
          exact Finset.mem_insert.mpr (Or.inr hziny)
    have hone : (insert y (∅ : Finset V)).card ≤ 1 := by
      have hle := Finset.card_insert_le y (∅ : Finset V)
      rw [Finset.card_empty] at hle
      exact hle
    have htwo : (insert x (insert y (∅ : Finset V))).card ≤ 2 := by
      exact le_trans (Finset.card_insert_le x (insert y (∅ : Finset V)))
        (Nat.add_le_add_right hone 1)
    exact le_trans (Finset.card_le_card hsub) htwo
  · have hsub : insert x (F.filter fun z => R x z) ⊆ insert x (∅ : Finset V) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzx | hzmem
      · exact Finset.mem_insert.mpr (Or.inl hzx)
      · rcases Finset.mem_filter.mp hzmem with ⟨hzF, hRxz⟩
        by_cases hzeq : z = x
        · exact Finset.mem_insert.mpr (Or.inl hzeq)
        · exact False.elim (h ⟨z, hzF, hzeq, hRxz⟩)
    have hone : (insert x (∅ : Finset V)).card ≤ 1 := by
      have hle := Finset.card_insert_le x (∅ : Finset V)
      rw [Finset.card_empty] at hle
      exact hle
    exact le_trans (Finset.card_le_card hsub) (le_trans hone (Nat.le_succ 1))
theorem count_partners : ∀ (V : Type) (F : Finset V) (R : V → V → Prop),
    (∀ x ∈ F, ∀ y ∈ F, R x y → R y x) →
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x ≠ y → x ≠ z → y ≠ z → R x y → R x z → False) →
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x ≠ y → x ≠ z → y ≠ z → ¬ R x y → ¬ R x z → ¬ R y z → False) →
    F.card ≤ 4 := by
  intro V F R hsym huniq htri
  rcases Finset.eq_empty_or_nonempty F with hF | hF
  · rw [hF, Finset.card_empty]
    exact Nat.zero_le 4
  · obtain ⟨x, hx⟩ := hF
    let Nx := insert x (F.filter fun t => R x t)
    have hNx : Nx.card ≤ 2 := closedPartners_card_le_two huniq hx
    cases Classical.em (F ⊆ Nx) with
    | inl hcover =>
      exact Nat.le_trans (Nat.le_trans (Finset.card_le_card hcover) hNx)
        (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3))
    | inr hcover =>
      obtain ⟨y, hy, hyN⟩ := Finset.not_subset.mp hcover
      let Ny := insert y (F.filter fun t => R y t)
      have hNy : Ny.card ≤ 2 := closedPartners_card_le_two huniq hy
      have hsub : F ⊆ Nx ∪ Ny := by
        intro z hz
        cases Classical.em (z ∈ Nx) with
        | inl hzN => exact Finset.mem_union_left Ny hzN
        | inr hzN =>
          cases Classical.em (z ∈ Ny) with
          | inl hzNy => exact Finset.mem_union_right Nx hzNy
          | inr hzNy =>
            exfalso
            have hyx : y ≠ x := by
              intro h
              apply hyN
              rw [h]
              exact Finset.mem_insert_self _ _
            have hzx : z ≠ x := by
              intro h
              apply hzN
              rw [h]
              exact Finset.mem_insert_self _ _
            have hzy : z ≠ y := by
              intro h
              apply hzNy
              rw [h]
              exact Finset.mem_insert_self _ _
            have hnRyx : ¬ R y x := by
              intro hR
              apply hyN
              exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, hsym y hy x hx hR⟩)
            have hnRxy : ¬ R x y := by
              intro hR
              exact hnRyx (hsym x hx y hy hR)
            have hnRxz : ¬ R x z := by
              intro hR
              apply hzN
              exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz, hR⟩)
            have hnRyz : ¬ R y z := by
              intro hR
              apply hzNy
              exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz, hR⟩)
            exact htri x hx y hy z hz hyx.symm hzx.symm hzy.symm hnRxy hnRxz hnRyz
      exact Nat.le_trans (Finset.card_le_card hsub)
        (Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add hNx hNy))

end PaperFour.CountPartners

#print axioms PaperFour.CountPartners.count_partners
