module

public import Paper2.Surfaces.Drawings
public import GraphMinor.GM14.Defs

/-! The rooted-minor theorem used in the projective packing argument. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface GM14 Set SimpleGraph

/-- Dvořák and Thomas, *List-coloring apex-minor-free graphs*,
arXiv:1401.1399v2, §2.4, Theorem 27, p. 32. The partial
injective root map is an embedding of its domain into the host vertices. -/
def DT2014RootedMinor : Prop :=
  ∀ {U : Type} [Finite U] (H : SimpleGraph U) (s : SurfaceKind) [T2Space s.Space],
    Nonempty (SimpleDrawing s H) →
    ∃ threshold : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      (D : SimpleDrawing s G) {θ : ℕ}
      {T : Set (Hypergraph s.Space (Set s.Space) × Hypergraph s.Space (Set s.Space))}
      {d : Set s.Space → Set s.Space → ℕ},
      HasTangleMetric D.drawing θ T d → threshold ≤ θ →
      ∀ (X : Set U) (f : X ↪ V),
        (∀ x y : X, x ≠ y → threshold ≤ d {(D.vertex (f x)).val} {(D.vertex (f y)).val}) →
        ∃ M : MinorModel H G, ∀ x : X, f x ∈ M.bag x.val

end Paper2.Surfaces
