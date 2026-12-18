import PaperFour.Interval

namespace PaperFour.IntervalSide
open C21 C21.Graph Finset
open scoped Classical
def sideGraph (G : Graph) (B : Finset (Fin G.n)) : Graph :=
  { n := G.n
    graph :=
      { Adj := fun x y => G.graph.Adj x y ∧ x ∉ B ∧ y ∉ B
        symm := by
          constructor
          intro x y h
          exact ⟨G.graph.symm.symm x y h.1, h.2.2, h.2.1⟩
        loopless := by
          constructor
          intro x h
          exact G.graph.loopless.irrefl x h.1 } }
theorem within_sideGraph {G : Graph} {B : Finset (Fin G.n)} {P : Fin G.n → Prop}
    {a x : Fin G.n} (p : Within (sideGraph G B).graph P a x) :
    Within G.graph P a x := by
  induction p with
  | refl h => exact .refl h
  | step q adj hz ih => exact .step ih adj.1 hz
theorem side_glue_intervals : ∀ (G : Graph) (B : Finset (Fin G.n)) (R : Finset (Fin G.n)) (b : Fin G.n → Fin 6)
    (fixed : Fin G.n → Prop),
    Disjoint R B → (∀ x ∉ R, x ∉ B → ∀ y ∉ R, y ∉ B → G.graph.Adj x y → b x ≠ b y) →
    (∀ a ∈ R, ∃ f : Fin G.n → Fin 6,
      ∀ x, Within G.graph (fun v => v ∈ R) a x →
        (fixed x → f x = b x) ∧
        ∀ y ∉ B, G.graph.Adj x y → f x ≠ (if y ∈ R then f y else b y)) →
    ∃ d : Fin G.n → Fin 6, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → d x ≠ d y) ∧
      ∀ x, (x ∉ R ∨ fixed x) → d x = b x := by
  intro G B R b fixed _ hOut hLoc
  have hOutH : ∀ x ∉ R, ∀ y ∉ R, (sideGraph G B).graph.Adj x y → b x ≠ b y := by
    intro x hx y hy hAdj
    rcases hAdj with ⟨hG, hxB, hyB⟩
    exact hOut x hx hxB y hy hyB hG
  obtain ⟨d, hAdjD, hFixD⟩ := Interval.glue_intervals (sideGraph G B) R b fixed hOutH (by
    intro a ha
    obtain ⟨f, hf⟩ := hLoc a ha
    refine ⟨f, ?_⟩
    intro x hx
    obtain ⟨hFix, hNeq⟩ := hf x (within_sideGraph hx)
    refine ⟨hFix, ?_⟩
    intro y hAdj
    rcases hAdj with ⟨hG, -, hyB⟩
    exact hNeq y hyB hG)
  refine ⟨d, ?_, hFixD⟩
  intro x hx y hy hG
  exact hAdjD x y ⟨hG, hx, hy⟩

end PaperFour.IntervalSide

#print axioms PaperFour.IntervalSide.side_glue_intervals
