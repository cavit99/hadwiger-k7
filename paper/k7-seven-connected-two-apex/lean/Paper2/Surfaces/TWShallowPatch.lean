module

public import Paper2.Surfaces.TWPatchTransport

/-! A shallow cell of a disc decomposition is also a literal crop. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface Set SimpleGraph

/-- A crop with at most three boundary vertices needs no separator. -/
theorem TWDecomposition.exists_shallow_patch {V : Type} [Finite V]
    {s : SurfaceKind} [T2Space s.Space] {G : SimpleGraph V}
    (D : TWDecomposition s.Space G) {Γ : Set s.Space} (hΓ : IsClosedDisc Γ)
    (hSmall : (D.boundary Γ).ncard ≤ 3) {k : ℕ} :
    ∃ P : FittedVortexCrop D Γ k, P.cut.drop = ∅ := by
  obtain ⟨P,hDrop⟩ := D.drawing.exists_shallow_patch hΓ (k := k) hSmall
  exact ⟨⟨P.cut,P.inside_eq,P.rim_eq,P.order_bound,P.cells,P.drawing,
    P.in_disk,P.on_rim,P.rim_position,P.edges_inside⟩,hDrop⟩

end Paper2.Surfaces
