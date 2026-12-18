import PaperFour.NoExposure
import PaperFour.ChargeFirst
import PaperFour.ChargeSecond
import PaperFour.ChargeUnique
import PaperFour.UnexposedOwnership
import PaperFour.OwnerPropagation

namespace PaperFour.ExchangeOwnership
open C21 C21.Graph Finset
open scoped Classical
theorem exchange_ownership : ∀ (V : Type) (T : Finset (Finset V)) (L : SimpleGraph (Finset V)) (A B : Finset V → Prop) , (∀ x ∈ T, x.card = 3) → (∀ x, A x → ¬ B x) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → A q ∨ ∃ y ∈ T, q ⊆ y ∧ A y) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → B q ∨ ∃ y ∈ T, q ⊆ y ∧ B y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y ↔ x ≠ y ∧ (x ∩ y).card = 2) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → A x → ¬ A y → ∃ q ⊆ x, q.card = 2 ∧ A q ∧ q ≠ x ∩ y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → B x → ¬ B y → ∃ q ⊆ x, q.card = 2 ∧ B q ∧ q ≠ x ∩ y) → (∀ q : Finset V, q.card = 2 → (T.filter (fun N => q ⊆ N)).card ≤ 2) → T.Nonempty → (∀ x ∈ T, ∀ y ∈ T, Within L (fun v => v ∈ T) x y) → (∀ x ∈ T, A x) ∨ (∀ x ∈ T, B x) := by
  classical
  intro V T L A B hcard hdis hcoverA hcoverB hadj hswitchA hswitchB hpair hne hconn
  let H := T.filter (fun x =>
    ∃ y ∈ T, L.Adj x y ∧ (A x ∧ ¬ A y ∨ B x ∧ ¬ B y))
  let D : Finset V → Finset V → Prop := fun x y =>
    L.Adj x y ∧ (A x ∧ B y ∧ A (x ∩ y) ∨ B x ∧ A y ∧ B (x ∩ y))
  have hmem (x : Finset V) :
      x ∈ H ↔ x ∈ T ∧ ∃ y ∈ T, L.Adj x y ∧ (A x ∧ ¬ A y ∨ B x ∧ ¬ B y) := by
    simp only [H, Finset.mem_filter]
  have hsub : H ⊆ T := by
    intro x hx
    exact ((hmem x).mp hx).1
  have hzero : H = ∅ := by
    refine PaperFour.NoExposure.no_exposure V T H D hsub hcard hpair ?_ ?_ ?_ ?_
    · intro x hx y hy hd
      exact (hadj x (hsub hx) y (hsub hy)).mp hd.1
    · exact PaperFour.ChargeFirst.charge_first V T L A B
        hcard hdis hcoverA hcoverB hadj hswitchA hswitchB
    · exact PaperFour.ChargeSecond.charge_second V T L A B
        hcard hdis hcoverA hcoverB hadj hswitchA hswitchB
    · exact PaperFour.ChargeUnique.charge_unique V T L A B hdis
  have hown : ∀ x ∈ T, A x ∨ B x :=
    PaperFour.UnexposedOwnership.unexposed_ownership V T L A B
      hcard hdis hcoverA hcoverB hadj hpair hzero
  have hcloseA : ∀ x ∈ T, ∀ y ∈ T, L.Adj x y → A x → A y := by
    intro x hx y hy hxy ha
    by_contra hn
    have hxH : x ∈ H := (hmem x).mpr ⟨hx, y, hy, hxy, Or.inl ⟨ha, hn⟩⟩
    rw [hzero] at hxH
    simp at hxH
  have hcloseB : ∀ x ∈ T, ∀ y ∈ T, L.Adj x y → B x → B y := by
    intro x hx y hy hxy hb
    by_contra hn
    have hxH : x ∈ H := (hmem x).mpr ⟨hx, y, hy, hxy, Or.inr ⟨hb, hn⟩⟩
    rw [hzero] at hxH
    simp at hxH
  exact PaperFour.OwnerPropagation.owner_propagation (Finset V) L T A B
    hne hconn hown hcloseA hcloseB

end PaperFour.ExchangeOwnership

#print axioms PaperFour.ExchangeOwnership.exchange_ownership
