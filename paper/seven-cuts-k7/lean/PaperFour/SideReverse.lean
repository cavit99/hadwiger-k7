import PaperFour.Reverse

namespace PaperFour.SideReverse
open C21 C21.Graph Finset
open scoped Classical
abbrev sideAdj (G : Graph) (B : Finset (Fin G.n)) (x y : Fin G.n) : Prop :=
  G.graph.Adj x y ∧ x ∉ B ∧ y ∉ B

def sideGraph (G : Graph) (B : Finset (Fin G.n)) : Graph :=
  { n := G.n
    graph := SimpleGraph.mk
      (Adj := fun x y => sideAdj G B x y)
      (symm := by
        constructor
        intro x y h
        exact ⟨G.graph.symm.symm x y h.1, h.2.2, h.2.1⟩)
      (loopless := by
        constructor
        intro x h
        exact G.graph.loopless.irrefl x h.1) }
theorem within_side_of_outside {G : Graph} {B : Finset (Fin G.n)} {P : Fin G.n → Prop}
    {x y : Fin G.n} (h : Within G.graph (fun v => v ∉ B ∧ P v) x y) :
    Within (sideGraph G B).graph P x y := by
  induction h with
  | refl hv => exact Within.refl hv.2
  | step q adj hz ih =>
    exact Within.step ih ⟨adj, (Within.finish q).1, hz.1⟩ hz.2

theorem within_outside_of_side {G : Graph} {B : Finset (Fin G.n)} {P : Fin G.n → Prop}
    {x y : Fin G.n} (hx : x ∉ B) (h : Within (sideGraph G B).graph P x y) :
    Within G.graph (fun v => v ∉ B ∧ P v) x y := by
  induction h with
  | refl hP => exact Within.refl ⟨hx, hP⟩
  | step q adj hP ih =>
    obtain ⟨hxy, -, hzB⟩ := adj
    exact Within.step ih hxy ⟨hzB, hP⟩

theorem not_side_within_of_not_outside {G : Graph} {B : Finset (Fin G.n)}
    {P : Fin G.n → Prop} {W : Finset (Fin G.n)} (hWB : Disjoint W B)
    (h : ¬ ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun v => v ∉ B ∧ P v) x y) :
    ¬ ∀ x ∈ W, ∀ y ∈ W, Within (sideGraph G B).graph P x y := by
  intro hall
  exact h fun x hx y hy =>
    within_outside_of_side ((disjoint_left.mp hWB) hx) (hall x hx y hy)
theorem reverse_on_side : ∀ (G : Graph) (B : Finset (Fin G.n)) (q : ℕ) (c : Fin G.n → Fin q) (i j : Fin q)
    (W : Finset (Fin G.n)), i ≠ j → W.card = 3 → Disjoint W B →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y) → (∀ t ∈ W, c t = i) →
    (¬ ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun v => v ∉ B ∧ (c v = i ∨ c v = j)) x y) →
    ∃ (d : Fin G.n → Fin q) (z : Fin G.n), z ∈ W ∧ d z = j ∧
      (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ W, x ≠ z → d x = i) ∧ (∀ x, c x ≠ i → c x ≠ j → d x = c x) ∧
      ∀ e : Fin G.n → Fin q, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → e x ≠ e y) →
        (∀ x, e x = i ↔ d x = i) → (∀ x, e x = j ↔ d x = j) →
        ∃ f : Fin G.n → Fin q, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) ∧
          (∀ x ∈ W, f x = i) ∧ ∀ x, e x ≠ i → e x ≠ j → f x = e x := by
  intro G B q c i j W hij hcard hWB hc hW hsep
  let H := sideGraph G B
  let cH : H.graph.Coloring (Fin q) :=
    SimpleGraph.Coloring.mk c (by
      intro x y hxy
      exact hc x hxy.2.1 y hxy.2.2 hxy.1)
  obtain ⟨dH, z, hz, hdz, hdW, hfix, hull⟩ :=
    PaperFour.Reverse.reversible_isolation H q cH i j W hij hcard hW
      (not_side_within_of_not_outside hWB hsep)
  refine ⟨⇑dH, z, hz, hdz, ?_, hdW, hfix, ?_⟩
  · intro x hx y hy hxy
    exact dH.valid ⟨hxy, hx, hy⟩
  · intro e he hei hej
    let eH : H.graph.Coloring (Fin q) :=
      SimpleGraph.Coloring.mk e (by
        intro x y hxy
        exact he x hxy.2.1 y hxy.2.2 hxy.1)
    obtain ⟨fH, hfW, hf⟩ := hull eH hei hej
    refine ⟨⇑fH, ?_, hfW, hf⟩
    intro x hx y hy hxy
    exact fH.valid ⟨hxy, hx, hy⟩

end PaperFour.SideReverse

#print axioms PaperFour.SideReverse.reverse_on_side
