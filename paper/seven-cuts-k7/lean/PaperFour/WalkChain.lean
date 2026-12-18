import PaperFour

namespace PaperFour.WalkChain
open C21 C21.Graph Finset
open scoped Classical
theorem walk_chain : ∀ (V : Type) (w : List V) (L : SimpleGraph V) (B : V → Prop), (∀ x ∈ w, B x) → (∀ p ∈ w.zip w.tail, L.Adj p.1 p.2) → ∀ x ∈ w, ∀ y ∈ w, Within L B x y := by
  intro V w L B
  induction w with
  | nil =>
      intro _ _ x hx
      simp at hx
  | cons a w ih =>
      intro hB hAdj
      cases w with
      | nil =>
          intro x hx y hy
          simp only [List.mem_singleton] at hx hy
          subst x
          subst y
          exact Within.refl (hB a (by simp))
      | cons b t =>
          have hzip : (a :: b :: t).zip (a :: b :: t).tail =
              (a, b) :: (b :: t).zip (b :: t).tail := by
            first | rfl | simp [List.zip]
          have hab : L.Adj a b := hAdj (a, b) (by rw [hzip]; simp)
          have htail : ∀ x ∈ b :: t, ∀ y ∈ b :: t, Within L B x y := by
            apply ih
            · intro v hv
              exact hB v (List.mem_cons.mpr (Or.inr hv))
            · intro p hp
              apply hAdj p
              rw [hzip]
              exact List.mem_cons.mpr (Or.inr hp)
          have haa : Within L B a a := Within.refl (hB a (by simp))
          have hab' : Within L B a b := Within.step haa hab (hB b (by simp))
          have hfrom : ∀ z ∈ a :: b :: t, Within L B a z := by
            intro z hz
            rcases List.mem_cons.mp hz with hza | hz
            · subst z
              exact haa
            · exact hab'.trans (htail b (by simp) z hz)
          intro x hx y hy
          exact (hfrom x hx).reverse.trans (hfrom y hy)

end PaperFour.WalkChain

#print axioms PaperFour.WalkChain.walk_chain
