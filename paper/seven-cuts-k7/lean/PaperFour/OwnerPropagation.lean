import PaperFour

namespace PaperFour.OwnerPropagation
open C21 C21.Graph Finset
open scoped Classical
theorem propagate_pred {V : Type} {L : SimpleGraph V} {T : Finset V} {P : V → Prop}
    (hclose : ∀ x ∈ T, ∀ y ∈ T, L.Adj x y → P x → P y)
    {x y : V} (h : Within L (fun v => v ∈ T) x y) (hP : P x) : P y := by
  induction h with
  | refl => exact hP
  | step q adj hz ih => exact hclose _ q.finish _ hz adj ih

theorem owner_propagation : ∀ (V : Type) (L : SimpleGraph V) (T : Finset V) (A B : V → Prop),
    T.Nonempty → (∀ x ∈ T, ∀ y ∈ T, Within L (fun v => v ∈ T) x y) →
    (∀ x ∈ T, A x ∨ B x) →
    (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → A x → A y) →
    (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → B x → B y) →
    (∀ x ∈ T, A x) ∨ (∀ x ∈ T, B x) := by
  intro V L T A B hT hconn hcover hA hB
  obtain ⟨t, ht⟩ := hT
  rcases hcover t ht with hAt | hBt
  · left
    intro y hy
    exact propagate_pred hA (hconn t ht y hy) hAt
  · right
    intro y hy
    exact propagate_pred hB (hconn t ht y hy) hBt

end PaperFour.OwnerPropagation

#print axioms PaperFour.OwnerPropagation.owner_propagation
