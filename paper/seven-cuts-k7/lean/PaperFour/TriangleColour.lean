import PaperFour

namespace PaperFour.TriangleColour
open C21 C21.Graph Finset
open scoped Classical
theorem triangle_colour : ∀ (G : Graph) (y z : Fin G.n), (∃ f : Fin G.n → Fin 4, ∀ a, a ≠ y → a ≠ z → ∀ b, b ≠ y → b ≠ z → G.graph.Adj a b → f a ≠ f b) → G.graph.Colorable 6 := by
  intro G y z h
  obtain ⟨f, hf⟩ := h
  let g : Fin G.n → Fin 6 := fun v =>
    if v = y then ⟨4, by decide⟩
    else if v = z then ⟨5, by decide⟩
    else ⟨(f v).val, Nat.lt_trans (f v).isLt (by decide : 4 < 6)⟩
  have g4 {v : Fin G.n} (hy : v = y) : (g v).val = 4 := by
    simp only [g, if_pos hy]
  have g5 {v : Fin G.n} (hy : v ≠ y) (hz : v = z) : (g v).val = 5 := by
    simp only [g, if_neg hy, if_pos hz]
  have gf {v : Fin G.n} (hy : v ≠ y) (hz : v ≠ z) :
      (g v).val = (f v).val := by
    simp only [g, if_neg hy, if_neg hz]
  refine ⟨⟨g, ?_⟩⟩
  intro a b hab
  change g a ≠ g b
  intro he
  have hval := congrArg Fin.val he
  have habne : a ≠ b := by
    intro e
    subst b
    simpa using hab
  have ha : (f a).val < 4 := (f a).isLt
  have hb : (f b).val < 4 := (f b).isLt
  by_cases hay : a = y <;> by_cases haz : a = z <;>
    by_cases hby : b = y <;> by_cases hbz : b = z
  all_goals
    first
    | exact habne (hay.trans hby.symm)
    | exact habne (haz.trans hbz.symm)
    | first
      | rw [g4 hay] at hval
      | rw [g5 hay haz] at hval
      | rw [gf hay haz] at hval
      first
      | rw [g4 hby] at hval
      | rw [g5 hby hbz] at hval
      | rw [gf hby hbz] at hval
      first
      | exact hf a hay haz b hby hbz hab (Fin.ext hval)
      | omega

end PaperFour.TriangleColour

#print axioms PaperFour.TriangleColour.triangle_colour
