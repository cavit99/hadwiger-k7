import PaperFour

namespace PaperFour.OddCycle5
open C21 C21.Graph Finset
open scoped Classical
theorem odd_cycle_5 : ∀ (V : Type) (F : SimpleGraph V) (z : ℕ → V), Function.Injective (fun i : Fin 5 => z i.val) → (∀ i j : ℕ, i < j → j < 5 → (F.Adj (z i) (z j) ↔ i+1 = j ∨ (i = 0 ∧ j+1 = 5))) → (∃ t : Fin 5 → V, Function.Injective t ∧ ∀ i j, F.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i) := by
  intro V F z hz hadj
  have hadd (a b : Fin 5) : a + 1 = b ↔ (a.val + 1) % 5 = b.val := by
    constructor
    · intro h
      exact congrArg Fin.val h
    · intro h
      exact Fin.ext h
  have hdiag (a : Fin 5) : a + 1 ≠ a := by
    intro h
    have hm := (hadd a a).mp h
    have ha := a.isLt
    omega
  have hforward (a b : Fin 5) (hab : a.val < b.val) :
      F.Adj (z a.val) (z b.val) ↔ a + 1 = b ∨ b + 1 = a := by
    calc
      F.Adj (z a.val) (z b.val) ↔
          a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val + 1 = 5) :=
        hadj a.val b.val hab b.isLt
      _ ↔ (a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val := by
        have ha := a.isLt
        have hb := b.isLt
        omega
      _ ↔ a + 1 = b ∨ b + 1 = a :=
        or_congr (hadd a b).symm (hadd b a).symm
  refine ⟨fun i => z i.val, hz, ?_⟩
  intro i j
  change F.Adj (z i.val) (z j.val) ↔ i + 1 = j ∨ j + 1 = i
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact hforward i j hij
  · have heq : i = j := Fin.ext hij
    rw [← heq]
    constructor
    · intro e
      exact (e.ne rfl).elim
    · intro h
      exact ((h.elim (hdiag i) (hdiag i)) : False).elim
  · calc
      F.Adj (z i.val) (z j.val) ↔ F.Adj (z j.val) (z i.val) :=
        ⟨fun e => e.symm, fun e => e.symm⟩
      _ ↔ j + 1 = i ∨ i + 1 = j := hforward j i hji
      _ ↔ i + 1 = j ∨ j + 1 = i := or_comm

end PaperFour.OddCycle5

#print axioms PaperFour.OddCycle5.odd_cycle_5
