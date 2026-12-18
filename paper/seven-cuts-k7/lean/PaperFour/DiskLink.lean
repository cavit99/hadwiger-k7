import PaperFour

namespace PaperFour.DiskLink
open C21 C21.Graph Finset
open scoped Classical
theorem common_link_choice : ∀ (n : ℕ) (W : Finset (Fin n)) (A B : Fin n → Prop), W.card = 4 →
    (W.filter (fun x => ¬ A x)).card ≤ 2 → (W.filter (fun x => ¬ B x)).card ≤ 2 →
    ((W.filter (fun x => ¬ A x)).card = 2 → (W.filter (fun x => ¬ B x)).card ≤ 1) →
    ∃ x ∈ W, A x ∧ B x := by
  intro n W A B hW hA hB hAB
  apply Classical.byContradiction
  intro hnone
  let FA := W.filter (fun x => ¬ A x)
  let FB := W.filter (fun x => ¬ B x)
  have hcov : W ⊆ FA ∪ FB := by
    intro x hx
    by_cases hAx : A x
    · by_cases hBx : B x
      · exact (hnone ⟨x, hx, hAx, hBx⟩).elim
      · exact mem_union_right FA (mem_filter.mpr ⟨hx, hBx⟩)
    · exact mem_union_left FB (mem_filter.mpr ⟨hx, hAx⟩)
  have hle : W.card ≤ FA.card + FB.card :=
    le_trans (card_le_card hcov) (card_union_le FA FB)
  have hge : 2 + 2 ≤ FA.card + FB.card := by
    rw [hW] at hle
    exact hle
  have heq : FA.card + FB.card = 2 + 2 :=
    le_antisymm (Nat.add_le_add hA hB) hge
  have hA2 : FA.card = 2 := by
    apply le_antisymm hA
    apply Nat.le_of_add_le_add_right
    exact le_trans (Nat.add_le_add_left hB 2) heq.symm.le
  have hAdd : FA.card + 2 = 2 + 2 := congrArg (fun k => k + 2) hA2
  have hB2 : FB.card = 2 := Nat.add_left_cancel (heq.trans hAdd.symm)
  have hBle : FB.card ≤ 1 := hAB hA2
  rw [hB2] at hBle
  exact Nat.not_succ_le_self 1 hBle

end PaperFour.DiskLink

#print axioms PaperFour.DiskLink.common_link_choice
