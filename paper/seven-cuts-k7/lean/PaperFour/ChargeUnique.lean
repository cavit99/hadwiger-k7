import PaperFour

namespace PaperFour.ChargeUnique
open C21 C21.Graph Finset
open scoped Classical
theorem charge_unique : ∀ (V : Type) (T : Finset (Finset V)) (L : SimpleGraph (Finset V)) (A B : Finset V → Prop) , (∀ x, A x → ¬ B x) → let H := T.filter (fun x => ∃ y ∈ T, L.Adj x y ∧ ((A x ∧ ¬ A y) ∨ (B x ∧ ¬ B y))); let D := fun x y : Finset V => L.Adj x y ∧ ((A x ∧ B y ∧ A (x ∩ y)) ∨ (B x ∧ A y ∧ B (x ∩ y))); ∀ x ∈ H, ∀ y ∈ H, D x y → ¬ D y x := by
  intro V T L A B hExclusive
  dsimp only
  intro x hx y hy hxy hyx
  rcases hxy.2 with ⟨hAx, hBy, hAi⟩ | ⟨hBx, hAy, hBi⟩
  · rcases hyx.2 with ⟨hAy, _, _⟩ | ⟨_, _, hBi⟩
    · exact hExclusive y hAy hBy
    · rw [Finset.inter_comm y x] at hBi
      exact hExclusive (x ∩ y) hAi hBi
  · rcases hyx.2 with ⟨_, _, hAi⟩ | ⟨_, hAx, _⟩
    · rw [Finset.inter_comm y x] at hAi
      exact hExclusive (x ∩ y) hAi hBi
    · exact hExclusive x hAx hBx

end PaperFour.ChargeUnique

#print axioms PaperFour.ChargeUnique.charge_unique
