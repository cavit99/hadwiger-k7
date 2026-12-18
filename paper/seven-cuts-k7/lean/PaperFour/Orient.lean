import PaperFour.Glue

namespace PaperFour.Orient
open C21 C21.Graph Finset
open scoped Classical
theorem color_eq_iff_eq_or_both_in
    {n q : ℕ} {T U : Finset (Fin n)} {f : Fin n → Fin q} {i : Fin q}
    (hexact : ∀ x ∈ T, f x = i ↔ x ∈ U)
    (hcollide : ∀ x ∈ T \ U, ∀ y ∈ T \ U, f x = f y → x = y) :
    ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ x = y ∨ x ∈ U ∧ y ∈ U := by
  intro x hx y hy
  constructor
  · intro hxy
    by_cases hxu : x ∈ U
    · by_cases hyu : y ∈ U
      · right
        exact ⟨hxu, hyu⟩
      · exfalso
        exact hyu ((hexact y hy).mp (hxy.symm.trans ((hexact x hx).mpr hxu)))
    · by_cases hyu : y ∈ U
      · exfalso
        exact hxu ((hexact x hx).mp (hxy.trans ((hexact y hy).mpr hyu)))
      · left
        exact hcollide x (Finset.mem_sdiff.mpr ⟨hx, hxu⟩) y
          (Finset.mem_sdiff.mpr ⟨hy, hyu⟩) hxy
  · rintro (rfl | ⟨hxu, hyu⟩)
    · rfl
    · exact ((hexact x hx).mpr hxu).trans ((hexact y hy).mpr hyu).symm
theorem partition_color_agreement
    {G : Graph} {q : ℕ} {A B T U : Finset (Fin G.n)}
    {f g : Fin G.n → Fin q} {i j : Fin q}
    (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (hfexact : ∀ x ∈ T, f x = i ↔ x ∈ U)
    (hgexact : ∀ x ∈ T, g x = j ↔ x ∈ U)
    (hfinj : ∀ x ∈ T \ U, ∀ y ∈ T \ U, f x = f y → x = y)
    (hginj : ∀ x ∈ T \ U, ∀ y ∈ T \ U, g x = g y → x = y) :
    ∀ x ∉ A, x ∉ B → ∀ y ∉ A, y ∉ B → (f x = f y ↔ g x = g y) := by
  intro x hxA hxB y hyA hyB
  have hxT : x ∈ T := (hT x).mpr ⟨hxA, hxB⟩
  have hyT : y ∈ T := (hT y).mpr ⟨hyA, hyB⟩
  exact (color_eq_iff_eq_or_both_in hfexact hfinj x hxT y hyT).trans
    (color_eq_iff_eq_or_both_in hgexact hginj x hxT y hyT).symm

theorem both_sides_exact_colorable
    (G : Graph) (q : ℕ) (A B T U : Finset (Fin G.n))
    (hsep : G.Separated A B)
    (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (f g : Fin G.n → Fin q) (i j : Fin q)
    (hf : ∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y)
    (hg : ∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y)
    (hfexact : ∀ x ∈ T, f x = i ↔ x ∈ U)
    (hgexact : ∀ x ∈ T, g x = j ↔ x ∈ U)
    (hfinj : ∀ x ∈ T \ U, ∀ y ∈ T \ U, f x = f y → x = y)
    (hginj : ∀ x ∈ T \ U, ∀ y ∈ T \ U, g x = g y → x = y) :
    G.graph.Colorable q := by
  exact PaperFour.Glue.partition_glue G q A B f g hsep hf hg
    (partition_color_agreement hT hfexact hgexact hfinj hginj)

theorem choose_obstructed_side : ∀ (G : Graph) (q : ℕ) (A B T U : Finset (Fin G.n)),
    ¬ G.graph.Colorable q → G.Separated A B →
    (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → U ⊆ T →
    ∃ X, (X = A ∨ X = B) ∧
      ∀ (f : Fin G.n → Fin q) (i : Fin q),
        (∀ x ∉ X, ∀ y ∉ X, G.graph.Adj x y → f x ≠ f y) →
        (∀ x ∈ T, f x = i ↔ x ∈ U) →
        ∃ x ∈ T \ U, ∃ y ∈ T \ U, x ≠ y ∧ f x = f y := by
  intro G q A B T U hncol hsep hT _
  by_contra h
  simp only [not_exists] at h
  have hA : ¬ ∀ (f : Fin G.n → Fin q) (i : Fin q),
      (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → f x ≠ f y) →
      (∀ x ∈ T, f x = i ↔ x ∈ U) →
      ∃ x ∈ T \ U, ∃ y ∈ T \ U, x ≠ y ∧ f x = f y :=
    fun hQ => h A ⟨Or.inl rfl, hQ⟩
  have hB : ¬ ∀ (g : Fin G.n → Fin q) (j : Fin q),
      (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → g x ≠ g y) →
      (∀ x ∈ T, g x = j ↔ x ∈ U) →
      ∃ x ∈ T \ U, ∃ y ∈ T \ U, x ≠ y ∧ g x = g y :=
    fun hQ => h B ⟨Or.inr rfl, hQ⟩
  rcases Classical.not_forall.mp hA with ⟨f, hf⟩
  rcases Classical.not_forall.mp hf with ⟨i, hi⟩
  rcases (not_imp).mp hi with ⟨hfprop, hi⟩
  rcases (not_imp).mp hi with ⟨hfexact, hfnocol⟩
  rcases Classical.not_forall.mp hB with ⟨g, hg⟩
  rcases Classical.not_forall.mp hg with ⟨j, hj⟩
  rcases (not_imp).mp hj with ⟨hgprop, hj⟩
  rcases (not_imp).mp hj with ⟨hgexact, hgnocol⟩
  have hfinj : ∀ x ∈ T \ U, ∀ y ∈ T \ U, f x = f y → x = y := by
    intro x hx y hy heq
    by_contra hne
    exact hfnocol ⟨x, hx, y, hy, hne, heq⟩
  have hginj : ∀ x ∈ T \ U, ∀ y ∈ T \ U, g x = g y → x = y := by
    intro x hx y hy heq
    by_contra hne
    exact hgnocol ⟨x, hx, y, hy, hne, heq⟩
  exact hncol (both_sides_exact_colorable G q A B T U hsep hT g f j i
    hgprop hfprop hgexact hfexact hginj hfinj)

end PaperFour.Orient

#print axioms PaperFour.Orient.choose_obstructed_side
