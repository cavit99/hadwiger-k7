import PaperFour

namespace PaperFour.SwitchOne
open C21 C21.Graph Finset
open scoped Classical
theorem switch_one : ∀ (G : Graph) (D : Finset (Fin G.n)) (f : (Fin G.n → Fin 6)) (a v : Fin G.n), a ∈ D → v ∈ D → f a ≠ f v → (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) → ∃ g : (Fin G.n → Fin 6), (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧ (∀ z ∈ D, Within G.graph (fun z => z ∈ D ∧ (f z = f a ∨ f z = f v)) a z → g z = Equiv.swap (f a) (f v) (f z)) ∧ (∀ z ∈ D, ¬ Within G.graph (fun z => z ∈ D ∧ (f z = f a ∨ f z = f v)) a z → g z = f z) := by
  intro G D f a v _ _ _ hprop
  let B : Fin G.n → Prop := fun z => z ∈ D ∧ (f z = f a ∨ f z = f v)
  haveI : DecidablePred (fun z : Fin G.n => Within G.graph B a z) :=
    fun z => Classical.propDecidable (Within G.graph B a z)
  let g : Fin G.n → Fin 6 := fun z =>
    if Within G.graph B a z then Equiv.swap (f a) (f v) (f z) else f z
  have cross : ∀ {x y : Fin G.n}, x ∈ D → y ∈ D → G.graph.Adj x y →
      Within G.graph B a x → ¬ Within G.graph B a y → g x ≠ g y := by
    intro x y _hx hy hxy hxU hyU
    have hBx : B x := by cases hxU <;> assumption
    have hgx : g x = Equiv.swap (f a) (f v) (f x) := by
      unfold g
      exact ite_eq_left hxU
    have hgy : g y = f y := by
      unfold g
      exact ite_eq_right hyU
    rw [hgx, hgy]
    intro heq
    have hyNot : f y ≠ f a ∧ f y ≠ f v := by
      constructor
      · intro h
        exact hyU (Within.step hxU hxy ⟨hy, Or.inl h⟩)
      · intro h
        exact hyU (Within.step hxU hxy ⟨hy, Or.inr h⟩)
    rcases hBx.2 with hxa | hxv
    · rw [hxa, Equiv.swap_apply_left] at heq
      exact hyNot.2 heq.symm
    · rw [hxv, Equiv.swap_apply_right] at heq
      exact hyNot.1 heq.symm
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxU : Within G.graph B a x
    · by_cases hyU : Within G.graph B a y
      · have hgx : g x = Equiv.swap (f a) (f v) (f x) := by
          unfold g
          exact ite_eq_left hxU
        have hgy : g y = Equiv.swap (f a) (f v) (f y) := by
          unfold g
          exact ite_eq_left hyU
        rw [hgx, hgy]
        exact (Equiv.swap (f a) (f v)).injective.ne (hprop x hx y hy hxy)
      · exact cross hx hy hxy hxU hyU
    · by_cases hyU : Within G.graph B a y
      · exact Ne.symm (cross hy hx (G.graph.symm.symm x y hxy) hyU hxU)
      · have hgx : g x = f x := by
          unfold g
          exact ite_eq_right hxU
        have hgy : g y = f y := by
          unfold g
          exact ite_eq_right hyU
        rw [hgx, hgy]
        exact hprop x hx y hy hxy
  · intro z _ hzU
    unfold g
    exact ite_eq_left hzU
  · intro z _ hzN
    unfold g
    exact ite_eq_right hzN

end PaperFour.SwitchOne

#print axioms PaperFour.SwitchOne.switch_one
