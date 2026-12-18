import PaperFour.Residual

namespace PaperFour.ResidualSide
open C21 C21.Graph Finset
open scoped Classical
theorem swap_on_side : ∀ (G : Graph) (B : Finset (Fin G.n)) (q : ℕ) (R : Finset (Fin G.n)) (c b t : Fin G.n → Fin q) (s : Fin q),
    Disjoint R B → (∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → c x ≠ c y) →
    (∀ x ∉ R, x ∉ B → ∀ y ∉ R, y ∉ B → G.graph.Adj x y → b x ≠ b y) →
    (∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → t x = t y) →
    (∀ x ∈ R, ∀ y ∉ R, y ∉ B → G.graph.Adj x y → c x ≠ b y ∧ s ≠ b y ∧ t x ≠ b y) →
    ∃ d : Fin G.n → Fin q, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ R, c x = s → d x = t x) ∧ (∀ x ∉ R, d x = b x) := by
  intro G B q R c b t s hRB hc hb ht hcut
  have hRout : ∀ x : Fin G.n, x ∈ R → x ∉ B := fun x hx => (Finset.disjoint_left.mp hRB) hx
  let Hgraph : SimpleGraph (Fin G.n) := by
    refine ⟨fun x y => G.graph.Adj x y ∧ x ∉ B ∧ y ∉ B, ?_, ?_⟩
    · constructor
      intro x y h
      exact ⟨G.graph.symm.symm x y h.1, h.2.2, h.2.1⟩
    · constructor
      intro x h
      exact G.graph.loopless.irrefl x h.1
  let H : Graph := { n := G.n, graph := Hgraph }
  have h1 : ∀ x ∈ R, ∀ y ∈ R, H.graph.Adj x y → c x ≠ c y := by
    intro x hx y hy hxy
    exact hc x hx y hy hxy.1
  have h2 : ∀ x ∉ R, ∀ y ∉ R, H.graph.Adj x y → b x ≠ b y := by
    intro x hx y hy hxy
    exact hb x hx hxy.2.1 y hy hxy.2.2 hxy.1
  have h3 : ∀ x ∈ R, ∀ y ∈ R, H.graph.Adj x y → t x = t y := by
    intro x hx y hy hxy
    exact ht x hx y hy hxy.1
  have h4 : ∀ x ∈ R, ∀ y ∉ R, H.graph.Adj x y → c x ≠ b y ∧ s ≠ b y ∧ t x ≠ b y := by
    intro x hx y hy hxy
    have hside : x ∉ B ∧ y ∉ B := ⟨hRout x hx, hxy.2.2⟩
    exact hcut x hx y hy hside.2 hxy.1
  have hex := Residual.residual_swap H q R c b t s h1 h2 h3 h4
  rcases hex with ⟨d, hd, hswap, hout⟩
  refine ⟨d, ?_, hswap, hout⟩
  intro x hx y hy hxy
  exact hd x y ⟨hxy, hx, hy⟩

end PaperFour.ResidualSide

#print axioms PaperFour.ResidualSide.swap_on_side
