import PaperFour

namespace PaperFour.AlphaSplit
open C21 C21.Graph Finset
open scoped Classical
theorem alpha_split : ∀ (G : Graph) (T : Finset (Fin G.n)), ¬ (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) ↔ (∀ U ⊆ T, G.graph.IsIndepSet (↑U : Set (Fin G.n)) → U.card ≤ 2) := by
  intro G T
  constructor
  · intro h U hUT hU
    by_contra hle
    have hcard : 3 ≤ U.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    have hcard₁ : (U.erase a).card = U.card - 1 :=
      Finset.card_erase_of_mem ha
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (U.erase a).card by omega)
    have hcard₂ : ((U.erase a).erase b).card = (U.erase a).card - 1 :=
      Finset.card_erase_of_mem hb
    obtain ⟨c, hc⟩ :=
      Finset.card_pos.mp (show 0 < ((U.erase a).erase b).card by omega)
    obtain ⟨hba, hbU⟩ := Finset.mem_erase.mp hb
    obtain ⟨hcb, hc₁⟩ := Finset.mem_erase.mp hc
    obtain ⟨hca, hcU⟩ := Finset.mem_erase.mp hc₁
    let I : Finset (Fin G.n) := {a, b, c}
    have hIU : I ⊆ U := by
      intro v hv
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv
      · simpa only [hv] using ha
      · simpa only [hv] using hbU
      · simpa only [hv] using hcU
    have hIcard : I.card = 3 := by
      have hnot : a ∉ ({b, c} : Finset (Fin G.n)) := by
        simp [Ne.symm hba, Ne.symm hca]
      have hpair : ({b, c} : Finset (Fin G.n)).card = 2 :=
        Finset.card_eq_two.mpr ⟨b, c, Ne.symm hcb, rfl⟩
      change (insert a ({b, c} : Finset (Fin G.n))).card = 3
      rw [Finset.card_insert_of_notMem hnot, hpair]
    have hsub : (↑I : Set (Fin G.n)) ⊆ (↑U : Set (Fin G.n)) := by
      intro v hv
      exact hIU hv
    refine h ⟨I, hIU.trans hUT, hIcard, ?_⟩
    first
    | exact hU.mono hsub
    | intro a ha b hb hab
      exact hU (hsub ha) (hsub hb) hab
  · rintro h ⟨I, hIT, hIcard, hI⟩
    have hle := h I hIT hI
    omega

end PaperFour.AlphaSplit

#print axioms PaperFour.AlphaSplit.alpha_split
