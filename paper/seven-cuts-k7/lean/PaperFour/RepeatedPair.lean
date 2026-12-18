import PaperFour

namespace PaperFour.RepeatedPair
open C21 C21.Graph Finset
open scoped Classical
theorem repeated_pair : ∀ (G : Graph) (T : Finset (Fin G.n)) (f : Fin G.n → Fin 6),
    T.card = 7 → (∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → f x ≠ f y) →
    ∃ P ⊆ T, P.card = 2 ∧ G.graph.IsIndepSet (↑P : Set (Fin G.n)) ∧ ∀ x ∈ P, ∀ y ∈ P, f x = f y := by
  intro G T f hT hproper
  have hex : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ f x = f y := by
    by_contra hnone
    have hinj : Set.InjOn f (↑T : Set (Fin G.n)) := by
      intro a ha b hb hfeq
      by_contra hab
      exact hnone ⟨a, ha, b, hb, hab, hfeq⟩
    have hcard : (T.image f).card = T.card := Finset.card_image_iff.mpr hinj
    have hle : (T.image f).card ≤ 6 :=
      (Finset.card_le_univ (T.image f)).trans_eq (Fintype.card_fin 6)
    have hcontr : (T.image f).card < (T.image f).card := by
      calc
        (T.image f).card ≤ 6 := hle
        _ < 7 := Nat.lt_succ_self 6
        _ = T.card := hT.symm
        _ = (T.image f).card := hcard.symm
    exact Nat.lt_irrefl _ hcontr
  obtain ⟨x, hx, y, hy, hxy, hfeq⟩ := hex
  refine ⟨{x, y}, (Finset.insert_subset_iff).mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩,
    Finset.card_pair hxy, ?_, ?_⟩
  · unfold SimpleGraph.IsIndepSet Set.Pairwise
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exfalso
      exact hab (ha.trans hb.symm)
    · rw [ha, hb]
      intro hadj
      exact hproper x hx y hy hadj hfeq
    · rw [ha, hb]
      intro hadj
      exact hproper y hy x hx hadj hfeq.symm
    · exfalso
      exact hab (ha.trans hb.symm)
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]
    · rw [ha, hb]
      exact hfeq
    · rw [ha, hb]
      exact hfeq.symm
    · rw [ha, hb]

end PaperFour.RepeatedPair

#print axioms PaperFour.RepeatedPair.repeated_pair
