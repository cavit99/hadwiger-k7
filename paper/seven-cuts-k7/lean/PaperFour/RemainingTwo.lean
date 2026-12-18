import PaperFour

namespace PaperFour.RemainingTwo
open C21 C21.Graph Finset
open scoped Classical
theorem remaining_two : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 → ∀ z : Fin 5 → Fin G.n, Function.Injective z → (∀ i, z i ∈ T) → ∃ u v : Fin G.n, u ≠ v ∧ (∀ i, z i ≠ u ∧ z i ≠ v) ∧ (∀ x, x ∈ T ↔ x = u ∨ x = v ∨ ∃ i, z i = x) := by
  classical
  intro G T hT z hz hzT
  let Z : Finset (Fin G.n) := Finset.univ.image z
  have hmem (x : Fin G.n) : x ∈ Z ↔ ∃ i, z i = x := by
    simp [Z]
  have hsub : Z ⊆ T := by
    intro x hx
    obtain ⟨i, hi⟩ := (hmem x).mp hx
    rw [← hi]
    exact hzT i
  have hZ : Z.card = 5 := by
    simpa [Z] using (Finset.card_image_of_injective (Finset.univ : Finset (Fin 5)) hz)
  have hdiff : (T \ Z).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hT, hZ] <;> decide
  obtain ⟨u, v, huv, hp⟩ := Finset.card_eq_two.mp hdiff
  have hpair (x : Fin G.n) : x ∈ T \ Z ↔ x = u ∨ x = v := by
    simp only [hp, Finset.mem_insert, Finset.mem_singleton]
  have hu := Finset.mem_sdiff.mp ((hpair u).mpr (Or.inl rfl))
  have hv := Finset.mem_sdiff.mp ((hpair v).mpr (Or.inr rfl))
  refine ⟨u, v, huv, ?_, ?_⟩
  · intro i
    exact ⟨fun hi => hu.2 ((hmem u).mpr ⟨i, hi⟩),
      fun hi => hv.2 ((hmem v).mpr ⟨i, hi⟩)⟩
  · intro x
    constructor
    · intro hx
      by_cases hxZ : x ∈ Z
      · exact Or.inr (Or.inr ((hmem x).mp hxZ))
      · rcases (hpair x).mp (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩) with hxu | hxv
        · exact Or.inl hxu
        · exact Or.inr (Or.inl hxv)
    · rintro (hxu | hxv | hzx)
      · rw [hxu]
        exact hu.1
      · rw [hxv]
        exact hv.1
      · exact hsub ((hmem x).mpr hzx)

end PaperFour.RemainingTwo

#print axioms PaperFour.RemainingTwo.remaining_two
