import PaperFour

namespace PaperFour.SpareLabels
open C21 C21.Graph Finset
open scoped Classical
theorem spare_labels : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → (∀ i j : Fin 7, i ≠ j → (i.val < 4 ↔ j.val < 4) → G.graph.Adj (t i) (t j)) → (∀ i j : Fin 7, 4 ≤ i.val → j.val < 3 → ¬ G.graph.Adj (t i) (t j)) → ∃ X Y : Finset (Fin G.n), X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ t 3 ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = t 3 := by
  intro G T t ht hT hclique hcross
  let A : Finset (Fin 7) := {4, 5, 6}
  let B : Finset (Fin 7) := {0, 1, 2, 3}
  let X := A.image t
  let Y := B.image t
  have hA (i : Fin 7) : i ∈ A ↔ 4 ≤ i.val := by
    change i ∈ ({4, 5, 6} : Finset (Fin 7)) ↔ 4 ≤ i.val
    fin_cases i <;> decide
  have hB (i : Fin 7) : i ∈ B ↔ i.val < 4 := by
    change i ∈ ({0, 1, 2, 3} : Finset (Fin 7)) ↔ i.val < 4
    fin_cases i <;> decide
  have hX (x : Fin G.n) : x ∈ X ↔ ∃ i : Fin 7, 4 ≤ i.val ∧ t i = x := by
    simp only [X, Finset.mem_image, hA]
  have hY (x : Fin G.n) : x ∈ Y ↔ ∃ i : Fin 7, i.val < 4 ∧ t i = x := by
    simp only [Y, Finset.mem_image, hB]
  have imageCard (S : Finset (Fin 7)) : (S.image t).card = S.card := by
    first
    | exact Finset.card_image_of_injOn ht.injOn
    | exact Finset.card_image_of_injective S ht
  have hcardX : X.card = 3 := (imageCard A).trans (show A.card = 3 by decide)
  have hcardY : Y.card = 4 := (imageCard B).trans (show B.card = 4 by decide)
  have hdisj : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, hix⟩ := (hX x).mp hx
    obtain ⟨j, hj, hjx⟩ := (hY x).mp hy
    have hij : i = j := ht (hix.trans hjx.symm)
    rw [hij] at hi
    omega
  have hunion : X ∪ Y = T := by
    apply Finset.ext
    intro x
    rw [Finset.mem_union, hT x]
    constructor
    · rintro (hx | hy)
      · obtain ⟨i, _, hix⟩ := (hX x).mp hx
        exact ⟨i, hix⟩
      · obtain ⟨i, _, hix⟩ := (hY x).mp hy
        exact ⟨i, hix⟩
    · rintro ⟨i, hix⟩
      by_cases hi : i.val < 4
      · exact Or.inr ((hY x).mpr ⟨i, hi, hix⟩)
      · exact Or.inl ((hX x).mpr ⟨i, by omega, hix⟩)
  refine ⟨X, Y, hcardX, hcardY, hdisj, hunion, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨i, hi, hix⟩ := (hX x).mp hx
    obtain ⟨j, hj, hjy⟩ := (hX y).mp hy
    have hij : i ≠ j := by
      intro he
      exact hne (hix.symm.trans ((congrArg t he).trans hjy))
    have ha := hclique i j hij (iff_of_false (by omega) (by omega))
    simpa only [hix, hjy] using ha
  · intro x hx y hy hne
    obtain ⟨i, hi, hix⟩ := (hY x).mp hx
    obtain ⟨j, hj, hjy⟩ := (hY y).mp hy
    have hij : i ≠ j := by
      intro he
      exact hne (hix.symm.trans ((congrArg t he).trans hjy))
    have ha := hclique i j hij (iff_of_true hi hj)
    simpa only [hix, hjy] using ha
  · exact (hY (t 3)).mpr ⟨3, by decide, rfl⟩
  · intro x hx y hy hadj
    obtain ⟨i, hi, hix⟩ := (hX x).mp hx
    obtain ⟨j, hj, hjy⟩ := (hY y).mp hy
    have hjn : ¬ j.val < 3 := by
      intro hjlt
      apply hcross i j hi hjlt
      simpa only [hix, hjy] using hadj
    have hj3 : j = 3 := by
      apply Fin.ext
      change j.val = 3
      omega
    exact hjy.symm.trans (congrArg t hj3)

end PaperFour.SpareLabels

#print axioms PaperFour.SpareLabels.spare_labels
