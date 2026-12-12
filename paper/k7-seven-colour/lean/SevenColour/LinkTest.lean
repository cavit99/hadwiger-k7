import SevenColour.Incidence

namespace SevenColour
abbrev Label := Fin 9
abbrev Arc (m : ℕ) (x y : Label) := m.testBit (9 * x.val + y.val) = true
def row (m : ℕ) (x : Label) := Finset.univ.filter (Arc m x)
abbrev Other (b v c x : Label) := x ≠ b ∧ x ≠ v ∧ x ≠ c
abbrev Test (m : ℕ) (b : Label) :=
  (row m b).card = 2 ∧ ∀ v c : Label, v ≠ c → Arc m b v → Arc m b c →
    Arc m v c ∧ (3 ≤ (row m v).card →
      (∃ d a : Label, Other b v c d ∧ Other b v c a ∧
        Arc m v d ∧ ¬Arc m v a ∧ d ≠ a ∧ ¬Arc m d a) ∧
      (∃ i j : Label, Other b v c i ∧ Other b v c j ∧
        ¬Arc m v i ∧ ¬Arc m c i ∧ ¬Arc m v j ∧ ¬Arc m c j ∧
        i ≠ j ∧ ¬Arc m i j))

instance (m : ℕ) (b : Label) : Decidable (Test m b) := by
  unfold Test Other Arc
  infer_instance

def checkLink (m : ℕ) : Bool :=
  decide ((∀ b : Label, 2 ≤ (row m b).card) ∧ Test m 0 ∧ Test m 1 ∧ Test m 2)

end SevenColour
