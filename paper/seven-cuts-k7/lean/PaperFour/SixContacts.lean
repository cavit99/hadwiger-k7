import PaperFour

namespace PaperFour.SixContacts
open C21 C21.Graph Finset
open scoped Classical
theorem six_contacts : ∀ (G : Graph) (X : Finset (Fin G.n)) (t : Fin 6 → Fin G.n), Function.Injective t → (∀ x, x ∈ X ↔ ∃ i, t i = x) → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) → (∀ x ∈ X, ∃ z ∈ Xᶜ, G.graph.Adj x z) → let M := fun i : Fin 7 => if h : i.val < 6 then ({t ⟨i.val,h⟩} : Finset (Fin G.n)) else Xᶜ; (∀ i j, i ≠ j → (∃ a ∈ (M i), ∃ b ∈ (M j), G.graph.Adj a b)) := by
  classical
  intro G X t ht hX hclique hout
  let M := fun i : Fin 7 =>
    if h : i.val < 6 then ({t ⟨i.val, h⟩} : Finset (Fin G.n)) else Xᶜ
  change ∀ i j : Fin 7, i ≠ j → ∃ a ∈ M i, ∃ b ∈ M j, G.graph.Adj a b
  have hmem (k : Fin 6) : t k ∈ X := (hX (t k)).2 ⟨k, rfl⟩
  intro i j hij
  by_cases hi : i.val < 6
  · by_cases hj : j.val < 6
    · have hne : t ⟨i.val, hi⟩ ≠ t ⟨j.val, hj⟩ := by
        intro he
        have hval : i.val = j.val := congrArg (fun k : Fin 6 => k.val) (ht he)
        exact hij (Fin.ext hval)
      simp only [M, dite_eq_left hi, dite_eq_left hj]
      exact ⟨_, Finset.mem_singleton_self _, _, Finset.mem_singleton_self _,
        hclique _ (hmem ⟨i.val, hi⟩) _ (hmem ⟨j.val, hj⟩) hne⟩
    · obtain ⟨z, hz, hadj⟩ := hout _ (hmem ⟨i.val, hi⟩)
      simp only [M, dite_eq_left hi, dite_eq_right hj]
      exact ⟨_, Finset.mem_singleton_self _, z, hz, hadj⟩
  · by_cases hj : j.val < 6
    · obtain ⟨z, hz, hadj⟩ := hout _ (hmem ⟨j.val, hj⟩)
      simp only [M, dite_eq_right hi, dite_eq_left hj]
      exact ⟨z, hz, _, Finset.mem_singleton_self _, hadj.symm⟩
    · exfalso
      apply hij
      apply Fin.ext
      have hii := i.isLt
      have hjj := j.isLt
      omega

end PaperFour.SixContacts

#print axioms PaperFour.SixContacts.six_contacts
