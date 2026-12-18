import PaperFour

namespace PaperFour.OddCycle7
open C21 C21.Graph Finset
open scoped Classical
theorem odd_cycle_7 : ∀ (V : Type) (F : SimpleGraph V) (z : ℕ → V), Function.Injective (fun i : Fin 7 => z i.val) → (∀ i j : ℕ, i < j → j < 7 → (F.Adj (z i) (z j) ↔ i+1 = j ∨ (i = 0 ∧ j+1 = 7))) → (∃ t : Fin 7 → V, Function.Injective t ∧ ∀ i j, F.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i) := by
  intro V F z hinj hadj
  have hsucc (a b : Fin 7) :
      a + 1 = b ↔ a.val + 1 = b.val ∨ (a.val + 1 = 7 ∧ b.val = 0) := by
    have hmod : a + 1 = b ↔ (a.val + 1) % 7 = b.val := by
      constructor
      · intro h
        have hv := congrArg Fin.val h
        change (a.val + 1) % 7 = b.val at hv
        exact hv
      · intro h
        apply Fin.ext
        change (a.val + 1) % 7 = b.val
        exact h
    rw [hmod]
    have ha := a.isLt
    have hb := b.isLt
    by_cases h : a.val + 1 < 7
    · rw [Nat.mod_eq_of_lt h]
      omega
    · have heq : a.val + 1 = 7 := by omega
      have hzero : (7 : ℕ) % 7 = 0 := rfl
      rw [heq, hzero]
      omega
  have hforward (i j : Fin 7) (hij : i.val < j.val) :
      F.Adj (z i.val) (z j.val) ↔ i + 1 = j ∨ j + 1 = i := by
    rw [hadj i.val j.val hij j.isLt]
    simp only [hsucc]
    omega
  refine ⟨fun i => z i.val, hinj, ?_⟩
  intro i j
  change F.Adj (z i.val) (z j.val) ↔ i + 1 = j ∨ j + 1 = i
  by_cases hij : i.val < j.val
  · exact hforward i j hij
  by_cases hji : j.val < i.val
  · calc
      F.Adj (z i.val) (z j.val) ↔ F.Adj (z j.val) (z i.val) :=
        ⟨fun h => h.symm, fun h => h.symm⟩
      _ ↔ j + 1 = i ∨ i + 1 = j := hforward j i hji
      _ ↔ i + 1 = j ∨ j + 1 = i := or_comm
  · have hv : i.val = j.val := by omega
    have heq : i = j := Fin.ext hv
    subst j
    have hi : i + 1 ≠ i := by
      intro h
      have hs := (hsucc i i).mp h
      omega
    simp [hi]

end PaperFour.OddCycle7

#print axioms PaperFour.OddCycle7.odd_cycle_7
