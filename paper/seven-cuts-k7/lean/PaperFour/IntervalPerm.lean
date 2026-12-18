import PaperFour

namespace PaperFour.IntervalPerm
open C21 C21.Graph Finset
open scoped Classical
theorem interval_perm : ∀ (a b c u v : Fin 6), a ≠ b → a ≠ c → b ≠ c →
    u ∈ ({a,b,c} : Finset (Fin 6)) → v ∈ ({a,b,c} : Finset (Fin 6)) → u ≠ v →
    ∃ e : Equiv.Perm (Fin 6), e b = u ∧ e c = v ∧ ∀ x, x ≠ a → x ≠ b → x ≠ c → e x = x := by
  intro a b c u v hab hac hbc hu hv huv
  let σ : Equiv.Perm (Fin 6) := Equiv.swap b u
  have hσc : σ c ≠ u := by
    intro h
    have hcb : σ c = σ b := by
      rw [Equiv.swap_apply_left]
      exact h
    exact hbc.symm (Equiv.injective σ hcb)
  let τ : Equiv.Perm (Fin 6) := Equiv.swap (σ c) v
  refine ⟨σ.trans τ, ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hσc.symm huv
  · rw [Equiv.trans_apply]
    exact Equiv.swap_apply_left (σ c) v
  · intro x hxa hxb hxc
    have hxout : x ∉ ({a, b, c} : Finset (Fin 6)) := by
      intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · exact hxa h
      · exact hxb h
      · exact hxc h
    have hxu : x ≠ u := by
      intro h
      rw [← h] at hu
      exact hxout hu
    have hxv : x ≠ v := by
      intro h
      rw [← h] at hv
      exact hxout hv
    have hsc : σ c ∈ ({a, b, c} : Finset (Fin 6)) := by
      by_cases hcu : c = u
      · have hsb : σ c = b := by
          rw [hcu]
          exact Equiv.swap_apply_right b u
        rw [hsb]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self b ({c} : Finset (Fin 6)))
      · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hbc) hcu]
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have hxsc : x ≠ σ c := by
      intro h
      rw [← h] at hsc
      exact hxout hsc
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hxb hxu,
      Equiv.swap_apply_of_ne_of_ne hxsc hxv]

end PaperFour.IntervalPerm

#print axioms PaperFour.IntervalPerm.interval_perm
