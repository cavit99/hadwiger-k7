module

public import Paper2.Surfaces.Templates

/-! Disjointness in the lifted lattice charts of Lemma 3.1. -/

@[expose] public section

namespace Paper2.Surfaces

open Set

/-- In the `(e,e-f)` basis, the two ends of a non-adjacent jump have first
coordinates zero and at least two. The line through the intermediate first
coordinate misses both outward rays. -/
theorem jump_ray_disjoint (a b : ℤ) (h : 2 ≤ a + b) :
    Disjoint
      {p : ℤ × ℤ | (p.1 ≤ 0 ∧ p.2 = 0) ∨ (a + b ≤ p.1 ∧ p.2 = -b)}
      {p : ℤ × ℤ | p.1 = 1} := by
  refine Set.disjoint_left.2 ?_
  rintro ⟨x, y⟩ (⟨hx, _⟩ | ⟨hx, _⟩) he <;> change x = 1 at he <;> omega

/-- The four outward rays of the double split, in the order (p,a,q,b). -/
def doubleSplitRay (i : Fin 4) (k : ℤ) : ℤ × ℤ :=
  ![(0, 1 + k), (-1 - k, 1 + k), (1 + k, -1 - k), (2 + k, -1)] i

theorem doubleSplitRay_nonintersecting :
    ∀ i j : Fin 4, i ≠ j → ∀ k l : ℤ, 0 ≤ k → 0 ≤ l →
      doubleSplitRay i k ≠ doubleSplitRay j l := by
  intro i j hij k l hk hl he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  fin_cases i <;> fin_cases j <;> simp [doubleSplitRay] at hx hy hij <;> omega

theorem doubleSplitRay_misses_split_vertices :
    ∀ i : Fin 4, ∀ k : ℤ, 0 ≤ k →
      doubleSplitRay i k ≠ (0, 0) ∧ doubleSplitRay i k ≠ (1, 0) := by
  intro i k hk
  constructor <;> intro he <;> have hy := congrArg Prod.snd he <;>
    fin_cases i <;> simp [doubleSplitRay] at hy <;> omega

end Paper2.Surfaces
