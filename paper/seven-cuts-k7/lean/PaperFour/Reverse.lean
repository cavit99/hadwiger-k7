import PaperFour.TripleSwitch

namespace PaperFour.Reverse
open C21 C21.Graph Finset
open scoped Classical
theorem reversible_isolation : ∀ (G : Graph) (q : ℕ) (c : G.graph.Coloring (Fin q)) (i j : Fin q)
    (W : Finset (Fin G.n)), i ≠ j → W.card = 3 → (∀ t ∈ W, c t = i) →
    (¬ ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun v => c v = i ∨ c v = j) x y) →
    ∃ (d : G.graph.Coloring (Fin q)) (z : Fin G.n), z ∈ W ∧ d z = j ∧
      (∀ x ∈ W, x ≠ z → d x = i) ∧ (∀ x, c x ≠ i → c x ≠ j → d x = c x) ∧
      ∀ e : G.graph.Coloring (Fin q), (∀ x, e x = i ↔ d x = i) →
        (∀ x, e x = j ↔ d x = j) →
        ∃ f : G.graph.Coloring (Fin q), (∀ x ∈ W, f x = i) ∧
          ∀ x, e x ≠ i → e x ≠ j → f x = e x := by
  intro G q c i j W hij hcard hW hsep
  obtain ⟨z, hzW, honly⟩ := PaperFour.TripleSwitch.exists_isolated_member G q c i j W hW hcard hsep
  let U : Set (Fin G.n) := {x | Within G.graph (fun v => c v = i ∨ c v = j) z x}
  have hU := PaperFour.TripleSwitch.bichromaticComponent_swapClosed G q c i j z
  let d : G.graph.Coloring (Fin q) := Paper2.ExtMader.swapOn c i j U hU
  have hzU : z ∈ U := by
    change Within G.graph (fun v => c v = i ∨ c v = j) z z
    exact Within.refl (Or.inl (hW z hzW))
  have hdz : d z = j := by
    rw [Paper2.ExtMader.swapOn_of_mem c i j (U := U) hU hzU, hW z hzW]
    by_cases h : i = j
    · exact absurd h hij
    · exact Equiv.swap_apply_left i j
  have hdW : ∀ x ∈ W, x ≠ z → d x = i := by
    intro x hxW hxz
    have hxU : x ∉ U := by
      intro hx
      exact hxz (honly x hxW (hx : Within G.graph (fun v => c v = i ∨ c v = j) z x))
    rw [Paper2.ExtMader.swapOn_of_notMem c i j (U := U) hU hxU, hW x hxW]
  have hdkeep : ∀ x, c x ≠ i → c x ≠ j → d x = c x := by
    intro x hi hj
    have hxU : x ∉ U := by
      intro hx
      rcases Within.finish (hx : Within G.graph (fun v => c v = i ∨ c v = j) z x) with hxi | hxj
      · exact hi hxi
      · exact hj hxj
    exact Paper2.ExtMader.swapOn_of_notMem c i j (U := U) hU hxU
  have hmem : ∀ x, (d x = i ∨ d x = j) ↔ (c x = i ∨ c x = j) := by
    intro x
    by_cases hxU : x ∈ U
    · have hxB : c x = i ∨ c x = j := by
        have hxIn : Within G.graph (fun v => c v = i ∨ c v = j) z x := hxU
        cases hxIn <;> assumption
      apply iff_of_true
      · rcases hxB with hxi | hxj
        · apply Or.inr
          rw [Paper2.ExtMader.swapOn_of_mem c i j (U := U) hU hxU, hxi]
          exact Equiv.swap_apply_left i j
        · apply Or.inl
          rw [Paper2.ExtMader.swapOn_of_mem c i j (U := U) hU hxU, hxj]
          exact Equiv.swap_apply_right i j
      · exact hxB
    · rw [Paper2.ExtMader.swapOn_of_notMem c i j (U := U) hU hxU]
  refine ⟨d, z, hzW, hdz, hdW, hdkeep, ?_⟩
  intro e hei hej
  have hiff : ∀ x, (e x = i ∨ e x = j) ↔ (c x = i ∨ c x = j) := by
    intro x
    constructor
    · intro h
      rcases h with h | h
      · exact (hmem x).mp (Or.inl ((hei x).mp h))
      · exact (hmem x).mp (Or.inr ((hej x).mp h))
    · intro h
      rcases (hmem x).mpr h with hdi | hdj
      · exact Or.inl ((hei x).mpr hdi)
      · exact Or.inr ((hej x).mpr hdj)
  let color : Fin G.n → Fin q := fun x => if e x = i ∨ e x = j then c x else e x
  let f : G.graph.Coloring (Fin q) :=
    SimpleGraph.Coloring.mk color (by
      intro x y hxy
      unfold color
      split
      next hx =>
        split
        next _ =>
          exact SimpleGraph.Coloring.valid c hxy
        next hy =>
          rcases (hiff x).mp hx with hxi | hxj
          · rw [hxi]
            intro h
            exact hy (Or.inl h.symm)
          · rw [hxj]
            intro h
            exact hy (Or.inr h.symm)
      next hx =>
        split
        next hy =>
          rcases (hiff y).mp hy with hyi | hyj
          · rw [hyi]
            intro h
            exact hx (Or.inl h)
          · rw [hyj]
            intro h
            exact hx (Or.inr h)
        next _ =>
          exact SimpleGraph.Coloring.valid e hxy)
  refine ⟨f, ?_, ?_⟩
  · intro x hxW
    have hfx : f x = color x := rfl
    rw [hfx]
    unfold color
    split
    next _ =>
      exact hW x hxW
    next hcond =>
      exfalso
      by_cases hxz : x = z
      · apply hcond
        rw [hxz]
        exact Or.inr ((hej z).mpr hdz)
      · apply hcond
        exact Or.inl ((hei x).mpr (hdW x hxW hxz))
  · intro x hi hj
    have hfx : f x = color x := rfl
    rw [hfx]
    unfold color
    split
    next hcond =>
      exact False.elim (Or.elim hcond hi hj)
    next _ =>
      rfl

end PaperFour.Reverse

#print axioms PaperFour.Reverse.reversible_isolation
