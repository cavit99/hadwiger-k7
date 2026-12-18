import PaperFour.SpareExtend

namespace PaperFour.TwoPins
open C21 C21.Graph Finset
open scoped Classical
theorem rename_two_pins : ∀ (q : ℕ) (S F : Finset (Fin q)) (a b i j : Fin q),
    a ≠ b → i ≠ j → a ∉ S → b ∉ S → i ∈ F → j ∈ F → S.card + F.card ≤ q →
    ∃ e : Equiv.Perm (Fin q), e a = i ∧ e b = j ∧ ∀ x ∈ S, e x ∉ F := by
  intro q S F a b i j hab hij haS hbS hiF hjF hcard
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin q), ∀ x ∈ S, e x ∉ F :=
    PaperFour.SpareExtend.prescribe_colours q S F hcard
  set e₁ : Equiv.Perm (Fin q) := Equiv.swap (e a) i * e with he₁def
  have he₁a : e₁ a = i := by
    rw [he₁def, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left (e a) i
  have he₁S : ∀ x ∈ S, e₁ x = e x := by
    intro x hx
    have hxa : x ≠ a := ne_of_mem_of_not_mem hx haS
    have h1 : e x ≠ e a := e.injective.ne hxa
    have h2 : e x ≠ i := fun h => he x hx (h ▸ hiF)
    rw [he₁def, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  set e₂ : Equiv.Perm (Fin q) := Equiv.swap (e₁ b) j * e₁ with he₂def
  have he₂b : e₂ b = j := by
    rw [he₂def, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left (e₁ b) j
  have hne : i ≠ e₁ b := fun h => hab (e₁.injective (he₁a.trans h))
  have he₂a : e₂ a = i := by
    rw [he₂def, Equiv.Perm.mul_apply, he₁a]
    exact Equiv.swap_apply_of_ne_of_ne hne hij
  have he₂S : ∀ x ∈ S, e₂ x ∉ F := by
    intro x hx
    have hxb : x ≠ b := ne_of_mem_of_not_mem hx hbS
    have h1 : e₁ x ≠ e₁ b := e₁.injective.ne hxb
    have hxeq : e₁ x = e x := he₁S x hx
    have h2 : e₁ x ≠ j := fun h => he x hx (hxeq ▸ (h.symm ▸ hjF))
    rw [he₂def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, hxeq]
    exact he x hx
  exact ⟨e₂, he₂a, he₂b, he₂S⟩

end PaperFour.TwoPins

#print axioms PaperFour.TwoPins.rename_two_pins
