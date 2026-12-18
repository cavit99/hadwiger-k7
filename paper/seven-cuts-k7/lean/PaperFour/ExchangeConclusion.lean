import PaperFour.ExchangeOwnership
import PaperFour.OppositeDoubles

namespace PaperFour.ExchangeConclusion
open C21 C21.Graph Finset
open scoped Classical
theorem exchange_conclusion : ∀ (V : Type) (T : Finset (Finset V)) (L : SimpleGraph (Finset V)) (A B : Finset V → Prop) , (∀ x ∈ T, x.card = 3) → (∀ x, A x → ¬ B x) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → A q ∨ ∃ y ∈ T, q ⊆ y ∧ A y) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → B q ∨ ∃ y ∈ T, q ⊆ y ∧ B y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y ↔ x ≠ y ∧ (x ∩ y).card = 2) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → A x → ¬ A y → ∃ q ⊆ x, q.card = 2 ∧ A q ∧ q ≠ x ∩ y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → B x → ¬ B y → ∃ q ⊆ x, q.card = 2 ∧ B q ∧ q ≠ x ∩ y) → (∀ q : Finset V, q.card = 2 → (T.filter (fun N => q ⊆ N)).card ≤ 2) → T.Nonempty → (∀ x ∈ T, ∀ y ∈ T, Within L (fun v => v ∈ T) x y) → ((∀ x ∈ T, A x) ∧ ∀ q : Finset V, q.card = 2 → (∃ x ∈ T, q ⊆ x) → B q ∧ ¬ A q) ∨ ((∀ x ∈ T, B x) ∧ ∀ q : Finset V, q.card = 2 → (∃ x ∈ T, q ⊆ x) → A q ∧ ¬ B q) := by
  intro V T L A B hcard hdisj hextA hextB hadj hswitchA hswitchB hbound hne hconn
  rcases PaperFour.ExchangeOwnership.exchange_ownership V T L A B
      hcard hdisj hextA hextB hadj hswitchA hswitchB hbound hne hconn with hA | hB
  · refine Or.inl ⟨hA, PaperFour.OppositeDoubles.opposite_doubles V T A B hA hdisj ?_⟩
    intro q hq hsub
    obtain ⟨x, hx, hqx⟩ := hsub
    exact hextB x hx q hqx hq
  · have hdisj' : ∀ x, B x → ¬ A x := fun x hb ha => hdisj x ha hb
    refine Or.inr ⟨hB, PaperFour.OppositeDoubles.opposite_doubles V T B A hB hdisj' ?_⟩
    intro q hq hsub
    obtain ⟨x, hx, hqx⟩ := hsub
    exact hextA x hx q hqx hq

end PaperFour.ExchangeConclusion

#print axioms PaperFour.ExchangeConclusion.exchange_conclusion
