import PaperFour

namespace PaperFour.ExchangeLabels
open C21 C21.Graph Finset
open scoped Classical
theorem exchange_labels : ∀ (V : Type) (T : Finset (Finset V)) (M : Finset V), M ∈ T → M.card = 3 →
    (∀ q ⊆ M, q.card = 2 → (T.filter (fun N => q ⊆ N)).card ≤ 2) →
    (T.filter (fun N => N ≠ M ∧ (M ∩ N).card = 2)).card ≤ 3 := by
  intro V T M hMT hMcard hpair
  classical
  have hSle : (T.filter (fun N => N ≠ M ∧ (M ∩ N).card = 2)).card ≤ (M.powersetCard 2).card := by
    refine Finset.card_le_card_of_injOn (f := fun N => M ∩ N) ?_ ?_
    · intro N hN
      rcases Finset.mem_filter.mp hN with ⟨_, _, hc⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hc⟩
    · intro N1 h1 N2 h2 heq
      have hinterEq : M ∩ N1 = M ∩ N2 := heq
      by_contra hne
      rcases Finset.mem_filter.mp h1 with ⟨hT1, hN1M, hc1⟩
      rcases Finset.mem_filter.mp h2 with ⟨hT2, hN2M, _⟩
      have hfew := hpair (M ∩ N1) Finset.inter_subset_left hc1
      have hMmem : M ∈ T.filter (fun N => M ∩ N1 ⊆ N) :=
        Finset.mem_filter.mpr ⟨hMT, Finset.inter_subset_left⟩
      have hN1mem : N1 ∈ T.filter (fun N => M ∩ N1 ⊆ N) :=
        Finset.mem_filter.mpr ⟨hT1, Finset.inter_subset_right⟩
      have hN2mem : N2 ∈ T.filter (fun N => M ∩ N1 ⊆ N) :=
        Finset.mem_filter.mpr ⟨hT2, by rw [hinterEq]; exact Finset.inter_subset_right⟩
      have hnot1 : N1 ∉ ({N2} : Finset (Finset V)) := by
        intro h
        exact hne (Finset.mem_singleton.mp h)
      have hnotM : M ∉ insert N1 ({N2} : Finset (Finset V)) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hN1M h.symm
        · exact hN2M h.symm
      have hUcard : (insert M (insert N1 ({N2} : Finset (Finset V)))).card = 3 := by
        rw [Finset.card_insert_of_notMem hnotM, Finset.card_insert_of_notMem hnot1,
          Finset.card_singleton]
      have hUsub : insert M (insert N1 ({N2} : Finset (Finset V))) ⊆
          T.filter (fun N => M ∩ N1 ⊆ N) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx
        · rw [hx]; exact hMmem
        · rw [hx]; exact hN1mem
        · rw [hx]; exact hN2mem
      have hthree : 3 ≤ (T.filter (fun N => M ∩ N1 ⊆ N)).card := by
        rw [← hUcard]
        exact Finset.card_le_card hUsub
      exact (Nat.not_le.mpr (Nat.lt_of_le_of_lt hfew (Nat.lt_succ_self 2))) hthree
  have hP : (M.powersetCard 2).card = 3 := by
    rw [Finset.card_powersetCard, hMcard]
    rfl
  exact Nat.le_trans hSle (le_of_eq hP)

end PaperFour.ExchangeLabels

#print axioms PaperFour.ExchangeLabels.exchange_labels
