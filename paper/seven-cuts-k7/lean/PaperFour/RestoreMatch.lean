import PaperFour.ResidualSide
import PaperFour.Glue

namespace PaperFour.RestoreMatch
open C21 C21.Graph Finset
open scoped Classical
theorem restore_match : ∀ (G : Graph) (q : ℕ) (A B R : Finset (Fin G.n)) (c g t : Fin G.n → Fin q) (s : Fin q),
    SevenColour.CriticalAt q G → G.Separated A B → Disjoint R B →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y) → (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) →
    (∀ x ∉ A, x ∉ B → x ∈ R → c x = s ∧ t x = g x) →
    (∀ x ∉ A, x ∉ B → x ∉ R → c x = g x) →
    (∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → t x = t y) →
    (∀ x ∈ R, ∀ y ∉ R, y ∉ B → G.graph.Adj x y → s ≠ c y ∧ t x ≠ c y) → False := by
  intro G q A B R c g t s hcrit hsep hRB hc hg hIn hNot ht hBdry
  have hRR : ∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → c x ≠ c y := by
    intro x hx y hy hadj
    exact hc x ((disjoint_left.mp hRB) hx) y ((disjoint_left.mp hRB) hy) hadj
  have hOutC : ∀ x ∉ R, x ∉ B → ∀ y ∉ R, y ∉ B → G.graph.Adj x y → c x ≠ c y := by
    intro x _ hxB y _ hyB hadj
    exact hc x hxB y hyB hadj
  have hCross : ∀ x ∈ R, ∀ y ∉ R, y ∉ B → G.graph.Adj x y → c x ≠ c y ∧ s ≠ c y ∧ t x ≠ c y := by
    intro x hx y hy hyB hadj
    have hxB : x ∉ B := (disjoint_left.mp hRB) hx
    have hs := hBdry x hx y hy hyB hadj
    exact ⟨hc x hxB y hyB hadj, hs.1, hs.2⟩
  obtain ⟨d, hdB, hdR, hdOut⟩ :=
    PaperFour.ResidualSide.swap_on_side G B q R c c t s hRB hRR hOutC ht hCross
  have hEq : ∀ x, x ∉ A → x ∉ B → d x = g x := by
    intro x hxA hxB
    by_cases hx : x ∈ R
    · have hpair := hIn x hxA hxB hx
      rw [hdR x hx hpair.1, hpair.2]
    · rw [hdOut x hx, hNot x hxA hxB hx]
  have hiff : ∀ x ∉ A, x ∉ B → ∀ y ∉ A, y ∉ B → (d x = d y ↔ g x = g y) := by
    intro x hxA hxB y hyA hyB
    rw [hEq x hxA hxB, hEq y hyA hyB]
  exact hcrit.1 (PaperFour.Glue.partition_glue G q A B d g hsep hdB hg hiff)

end PaperFour.RestoreMatch

#print axioms PaperFour.RestoreMatch.restore_match
