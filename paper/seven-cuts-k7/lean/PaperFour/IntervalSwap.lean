import PaperFour

namespace PaperFour.IntervalSwap
open C21 C21.Graph Finset
open scoped Classical
theorem interval_swap : ∀ (G : Graph) (D C Q : Finset (Fin G.n)) (f : Fin G.n → Fin 6) (i j : Fin 6),
    C ⊆ D \ Q → (∀ x ∈ C, ∀ y ∈ D \ Q, G.graph.Adj x y → y ∈ C) →
    (∀ x ∈ Q, f x ≠ i ∧ f x ≠ j) →
    (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) →
    ∃ d : Fin G.n → Fin 6, (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ C, d x = Equiv.swap i j (f x)) ∧ (∀ x ∉ C, d x = f x) ∧
      ∀ x, f x ≠ i → f x ≠ j → d x = f x := by
  intro G D C Q f i j _hCD hclosed hQ hproper
  let d : Fin G.n → Fin 6 := fun x => if x ∈ C then Equiv.swap i j (f x) else f x
  have hd_mem : ∀ x ∈ C, d x = Equiv.swap i j (f x) := by
    intro x hx
    unfold d
    rw [if_pos hx]
  have hd_not : ∀ x, x ∉ C → d x = f x := by
    intro x hx
    unfold d
    rw [if_neg hx]
  refine ⟨d, ?_, hd_mem, hd_not, ?_⟩
  · intro x hx y hy hxy
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · rw [hd_mem x hxC, hd_mem y hyC]
      intro heq
      exact hproper x hx y hy hxy (Equiv.injective (Equiv.swap i j) heq)
    · rw [hd_mem x hxC, hd_not y hyC]
      have hyQ : y ∈ Q := by
        by_contra hyn
        exact hyC (hclosed x hxC y (Finset.mem_sdiff.mpr ⟨hy, hyn⟩) hxy)
      have hyij := hQ y hyQ
      by_cases hfi : f x = i
      · rw [hfi, Equiv.swap_apply_left]
        intro h
        exact hyij.2 h.symm
      · by_cases hfj : f x = j
        · rw [hfj, Equiv.swap_apply_right]
          intro h
          exact hyij.1 h.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hfi hfj]
          exact hproper x hx y hy hxy
    · rw [hd_not x hxC, hd_mem y hyC]
      have hxQ : x ∈ Q := by
        by_contra hxn
        exact hxC (hclosed y hyC x (Finset.mem_sdiff.mpr ⟨hx, hxn⟩) hxy.symm)
      have hxij := hQ x hxQ
      by_cases hfi : f y = i
      · rw [hfi, Equiv.swap_apply_left]
        exact hxij.2
      · by_cases hfj : f y = j
        · rw [hfj, Equiv.swap_apply_right]
          exact hxij.1
        · rw [Equiv.swap_apply_of_ne_of_ne hfi hfj]
          exact hproper x hx y hy hxy
    · rw [hd_not x hxC, hd_not y hyC]
      exact hproper x hx y hy hxy
  · intro x hi hj
    by_cases hx : x ∈ C
    · rw [hd_mem x hx, Equiv.swap_apply_of_ne_of_ne hi hj]
    · exact hd_not x hx

end PaperFour.IntervalSwap

#print axioms PaperFour.IntervalSwap.interval_swap
