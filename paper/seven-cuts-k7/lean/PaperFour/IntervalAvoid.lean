import PaperFour

namespace PaperFour.IntervalAvoid
open C21 C21.Graph Finset
open scoped Classical
theorem mandatory_fixed : ∀ (G : Graph) (H : Finset (Fin G.n)) (x y : Fin G.n) (f : Fin G.n → Fin 6) (a b c : Fin 6),
    b ≠ c → Within G.graph (fun z => z ∈ H ∧ (f z = a ∨ f z = b)) x y →
    Within G.graph (fun z => z ∈ H ∧ (f z = a ∨ f z = c)) x y →
    ∀ t, ¬ Within G.graph (fun z => z ∈ H ∧ z ≠ t) x y → f t = a := by
  intro G H x y f a b c hbc hab hac t ht
  by_cases hfa : f t = a
  · exact hfa
  · exfalso
    by_cases hfb : f t = b
    · apply ht
      refine Within.mono ?_ hac
      intro z hz
      refine ⟨hz.1, ?_⟩
      intro hzt
      rw [hzt] at hz
      rcases hz.2 with hza | hzc
      · exact hfa hza
      · exact hbc (hfb.symm.trans hzc)
    · apply ht
      refine Within.mono ?_ hab
      intro z hz
      refine ⟨hz.1, ?_⟩
      intro hzt
      rw [hzt] at hz
      rcases hz.2 with hza | hzb
      · exact hfa hza
      · exact hfb hzb

end PaperFour.IntervalAvoid

#print axioms PaperFour.IntervalAvoid.mandatory_fixed
