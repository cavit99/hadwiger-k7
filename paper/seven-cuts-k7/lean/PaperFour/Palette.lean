import PaperFour

namespace PaperFour.Palette
open C21 C21.Graph Finset
open scoped Classical
theorem simultaneous : ∀ (G : Graph) (q : ℕ) (c : Fin G.n → Fin q),
    (∀ x y, G.graph.Adj x y → c x ≠ c y) →
    ∀ (s : Fin q) (I : Finset (Fin q)) (S : Fin q → Finset (Fin G.n)),
    s ∉ I →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → G.Separated (S i) (S j)) →
    (∀ i ∈ I, ∀ x ∈ S i, c x = s ∨ c x = i) →
    (∀ i ∈ I, ∀ x ∈ S i, ∀ y, G.graph.Adj x y → (c y = s ∨ c y = i) → y ∈ S i) →
    ∃ d : Fin G.n → Fin q, (∀ x y, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ i ∈ I, ∀ x ∈ S i, d x = Equiv.swap s i (c x)) ∧
      ∀ x, (∀ i ∈ I, x ∉ S i) → d x = c x := by
  intro G q c hc s I S _hs hsep hpal hclo
  let pred : Fin G.n → Fin q → Prop := fun x i => i ∈ I ∧ x ∈ S i
  let d : Fin G.n → Fin q := fun x =>
    if h : ∃ i, pred x i then Equiv.swap s (Classical.choose h) (c x) else c x
  have uniq : ∀ x i j, pred x i → pred x j → i = j := by
    intro x i j hpi hpj
    rcases hpi with ⟨hi, hxi⟩
    rcases hpj with ⟨hj, hxj⟩
    by_contra hne
    exact (disjoint_left.mp (hsep i hi j hj hne).1) hxi hxj
  have hd_on : ∀ i ∈ I, ∀ x ∈ S i, d x = Equiv.swap s i (c x) := by
    intro i hi x hx
    have hpi : pred x i := ⟨hi, hx⟩
    have hxact : ∃ j, pred x j := ⟨i, hpi⟩
    simp only [d, dite_eq_left hxact]
    rw [uniq x _ _ (Classical.choose_spec hxact) hpi]
  have hd_off : ∀ x, (∀ i ∈ I, x ∉ S i) → d x = c x := by
    intro x hx
    have hn : ¬ ∃ i, pred x i := by
      intro ⟨i, hi, hxi⟩
      exact hx i hi hxi
    simp only [d, dite_eq_right hn]
  refine ⟨d, ?_, hd_on, hd_off⟩
  intro x y hxy
  by_cases hx : ∃ i, pred x i <;> by_cases hy : ∃ j, pred y j
  · have hdx : d x = Equiv.swap s (Classical.choose hx) (c x) := by
      simp only [d, dite_eq_left hx]
    have hdy : d y = Equiv.swap s (Classical.choose hy) (c y) := by
      simp only [d, dite_eq_left hy]
    rcases Classical.choose_spec hx with ⟨hi, hxi⟩
    rcases Classical.choose_spec hy with ⟨hj, hyj⟩
    by_cases hij : Classical.choose hx = Classical.choose hy
    · rw [hdx, hdy, hij]
      intro heq
      exact hc x y hxy ((Equiv.swap s (Classical.choose hy)).injective heq)
    · exfalso
      exact (hsep _ hi _ hj hij).2 x hxi y hyj hxy
  · have hdx : d x = Equiv.swap s (Classical.choose hx) (c x) := by
      simp only [d, dite_eq_left hx]
    have hdy : d y = c y := by
      simp only [d, dite_eq_right hy]
    rcases Classical.choose_spec hx with ⟨hi, hxi⟩
    intro heq
    rw [hdx, hdy] at heq
    have hcol : c y = s ∨ c y = Classical.choose hx := by
      rcases hpal _ hi x hxi with hcs | hci
      · rw [hcs, Equiv.swap_apply_left] at heq
        exact Or.inr heq.symm
      · rw [hci, Equiv.swap_apply_right] at heq
        exact Or.inl heq.symm
    exact hy ⟨Classical.choose hx, hi, hclo _ hi x hxi y hxy hcol⟩
  · have hdy : d y = Equiv.swap s (Classical.choose hy) (c y) := by
      simp only [d, dite_eq_left hy]
    have hdx : d x = c x := by
      simp only [d, dite_eq_right hx]
    rcases Classical.choose_spec hy with ⟨hj, hyj⟩
    intro heq
    rw [hdx, hdy] at heq
    have hcol : c x = s ∨ c x = Classical.choose hy := by
      rcases hpal _ hj y hyj with hcs | hci
      · rw [hcs, Equiv.swap_apply_left] at heq
        exact Or.inr heq
      · rw [hci, Equiv.swap_apply_right] at heq
        exact Or.inl heq
    exact hx ⟨Classical.choose hy, hj, hclo _ hj y hyj x hxy.symm hcol⟩
  · have hdx : d x = c x := by simp only [d, dite_eq_right hx]
    have hdy : d y = c y := by simp only [d, dite_eq_right hy]
    rw [hdx, hdy]
    exact hc x y hxy

end PaperFour.Palette
