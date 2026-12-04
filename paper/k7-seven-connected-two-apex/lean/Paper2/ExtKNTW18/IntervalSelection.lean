module

import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

@[expose] public section

namespace Paper2.ExtKNTW18

/-- A family of nonempty integer intervals either contains `m` intervals
in strictly separated order, or has a transversal of size less than `m`. -/
theorem interval_packing_or_transversal (m : ℕ) {ι : Type} (l r : ι → ℕ)
    (h : ∀ i, l i ≤ r i) :
    (∃ f : Fin m → ι, ∀ i j, i < j → r (f i) < l (f j)) ∨
      ∃ Z : Finset ℕ, Z.card < m ∧ ∀ i, ∃ j ∈ Z, l i ≤ j ∧ j ≤ r i := by
  classical
  induction m generalizing ι with
  | zero =>
    exact Or.inl ⟨Fin.elim0, fun i => i.elim0⟩
  | succ m ih =>
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      have hex : ∃ k, ∃ i, r i = k := ⟨r i₀, i₀, rfl⟩
      obtain ⟨a, ha⟩ := Nat.find_spec hex
      have hmin (i : ι) : r a ≤ r i := ha.symm ▸ Nat.find_min' hex ⟨i, rfl⟩
      let I := {i : ι // r a < l i}
      rcases ih (ι := I) (l ∘ Subtype.val) (r ∘ Subtype.val) (fun i => h i.val) with
        ⟨f, hf⟩ | ⟨Z, hZ, hhit⟩
      · refine Or.inl ⟨Fin.cons a (Subtype.val ∘ f), ?_⟩
        intro i j hij
        refine Fin.cases ?_ (fun i => ?_) i hij
        · refine Fin.cases ?_ (fun j _ => ?_) j
          · exact fun h => (lt_irrefl _ h).elim
          · rw [Fin.cons_zero, Fin.cons_succ]
            exact (f j).property
        · intro hij
          refine Fin.cases ?_ (fun j hij => ?_) j hij
          · exact fun he => (Nat.not_lt_zero _ he).elim
          · rw [Fin.cons_succ, Fin.cons_succ]
            exact hf i j (Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ hij))
      · refine Or.inr ⟨insert (r a) Z, ?_, ?_⟩
        · exact lt_of_le_of_lt (Finset.card_insert_le (r a) Z) (Nat.succ_lt_succ hZ)
        · intro i
          by_cases hi : l i ≤ r a
          · exact ⟨r a, Finset.mem_insert_self _ _, hi, hmin i⟩
          · obtain ⟨j, hj, hl, hr⟩ := hhit ⟨i, lt_of_not_ge hi⟩
            exact ⟨j, Finset.mem_insert_of_mem hj, hl, hr⟩
    · exact Or.inr ⟨∅, by simp, fun i => (hne ⟨i⟩).elim⟩

end Paper2.ExtKNTW18
