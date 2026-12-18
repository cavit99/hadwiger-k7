import PaperFour

namespace PaperFour.SpareExtend
open C21 C21.Graph Finset
open scoped Classical
theorem exists_equal_card_outside (q : ℕ) (S F : Finset (Fin q))
    (h : S.card + F.card ≤ q) :
    ∃ T : Finset (Fin q), T ⊆ univ \ F ∧ T.card = S.card := by
  have hcard : S.card ≤ (univ \ F).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    exact Nat.le_sub_of_add_le h
  exact exists_subset_card_eq hcard
theorem prescribe_colours : ∀ (q : ℕ) (S F : Finset (Fin q)), S.card + F.card ≤ q →
    ∃ e : Equiv.Perm (Fin q), ∀ x ∈ S, e x ∉ F := by
  intro q S F h
  classical
  obtain ⟨T, hTF, hcard⟩ := exists_equal_card_outside q S F h
  have hS : Fintype.card {x // x ∈ S} + Fintype.card {x // x ∉ S} = Fintype.card (Fin q) := by
    rw [← Fintype.card_congr (Equiv.sumCompl (· ∈ S)), Fintype.card_sum]
  have hT : Fintype.card {x // x ∈ T} + Fintype.card {x // x ∉ T} = Fintype.card (Fin q) := by
    rw [← Fintype.card_congr (Equiv.sumCompl (· ∈ T)), Fintype.card_sum]
  have hSmem : Fintype.card {x // x ∈ S} = S.card := Fintype.card_coe S
  have hTmem : Fintype.card {x // x ∈ T} = T.card := Fintype.card_coe T
  have hsc : Fintype.card {x // x ∉ S} = Fintype.card {x // x ∉ T} := by
    have hsum : Fintype.card {x // x ∈ S} + Fintype.card {x // x ∉ S} =
        Fintype.card {x // x ∈ S} + Fintype.card {x // x ∉ T} := by
      rw [hS, ← hT, hTmem, hSmem, hcard]
    exact Nat.add_left_cancel hsum
  let e₁ : {x // x ∈ S} ≃ {x // x ∈ T} :=
    Fintype.equivOfCardEq (hSmem.trans (hcard.symm.trans hTmem.symm))
  let e₂ : {x // x ∉ S} ≃ {x // x ∉ T} := Fintype.equivOfCardEq hsc
  let e : Equiv.Perm (Fin q) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e, ?_⟩
  intro x hx
  have hsym : (Equiv.sumCompl (· ∈ S)).symm x = Sum.inl ⟨x, hx⟩ :=
    (Equiv.sumCompl (· ∈ S)).symm_apply_apply (Sum.inl ⟨x, hx⟩)
  have hcalc : e x = (e₁ ⟨x, hx⟩ : Fin q) := by
    dsimp only [e]
    rw [Equiv.trans_apply, Equiv.trans_apply, hsym]
    rfl
  rw [hcalc]
  exact (Finset.mem_sdiff.mp (Finset.mem_of_subset hTF (e₁ ⟨x, hx⟩).property)).2

end PaperFour.SpareExtend

#print axioms PaperFour.SpareExtend.prescribe_colours
