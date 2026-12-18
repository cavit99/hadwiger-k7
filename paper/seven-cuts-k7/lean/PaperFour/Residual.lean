import PaperFour

namespace PaperFour.Residual
open C21 C21.Graph Finset
open scoped Classical
theorem residual_swap : ∀ (G : Graph) (q : ℕ) (R : Finset (Fin G.n)) (c b t : Fin G.n → Fin q) (s : Fin q),
    (∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → c x ≠ c y) →
    (∀ x ∉ R, ∀ y ∉ R, G.graph.Adj x y → b x ≠ b y) →
    (∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → t x = t y) →
    (∀ x ∈ R, ∀ y ∉ R, G.graph.Adj x y → c x ≠ b y ∧ s ≠ b y ∧ t x ≠ b y) →
    ∃ d : Fin G.n → Fin q, (∀ x y, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ R, c x = s → d x = t x) ∧ (∀ x ∉ R, d x = b x) := by
  intro G q R c b t s hc hb ht hcross
  let d : Fin G.n → Fin q := fun x => if x ∈ R then Equiv.swap (α := Fin q) s (t x) (c x) else b x
  have hd_def : ∀ x, d x = if x ∈ R then Equiv.swap (α := Fin q) s (t x) (c x) else b x := fun _ => rfl
  have hdR : ∀ x, x ∈ R → d x = Equiv.swap (α := Fin q) s (t x) (c x) := by
    intro x hx
    rw [hd_def x]
    split
    · rfl
    · contradiction
  have hdN : ∀ x, x ∉ R → d x = b x := by
    intro x hx
    rw [hd_def x]
    split
    · contradiction
    · rfl
  have hswap_cross : ∀ x y, x ∈ R → y ∉ R → G.graph.Adj x y →
      Equiv.swap (α := Fin q) s (t x) (c x) ≠ b y := by
    intro x y hx hy hxy
    obtain ⟨hcb, hsb, htb⟩ := hcross x hx y hy hxy
    by_cases hcs : c x = s
    · rw [hcs, Equiv.swap_apply_left (α := Fin q) s (t x)]
      exact htb
    · by_cases hct : c x = t x
      · rw [hct, Equiv.swap_apply_right (α := Fin q) s (t x)]
        exact hsb
      · rw [Equiv.swap_apply_of_ne_of_ne (α := Fin q) hcs hct]
        exact hcb
  refine ⟨d, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · rw [hdR x hx, hdR y hy, ht x hx y hy hxy]
      intro h
      exact hc x hx y hy hxy (Equiv.injective (Equiv.swap (α := Fin q) s (t y)) h)
    · rw [hdR x hx, hdN y hy]
      exact hswap_cross x y hx hy hxy
    · rw [hdN x hx, hdR y hy]
      exact Ne.symm (hswap_cross y x hy hx hxy.symm)
    · rw [hdN x hx, hdN y hy]
      exact hb x hx y hy hxy
  · intro x hx hcs
    rw [hdR x hx, hcs, Equiv.swap_apply_left (α := Fin q) s (t x)]
  · intro x hx
    exact hdN x hx

end PaperFour.Residual

#print axioms PaperFour.Residual.residual_swap
