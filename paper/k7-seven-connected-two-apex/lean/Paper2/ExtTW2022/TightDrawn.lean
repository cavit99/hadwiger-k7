module

public import Paper2.Surfaces.TWRendition

public section

namespace Paper2.Surfaces.TWCylindricalRendition

open GraphMinor GraphMinor.GM09 Set SimpleGraph Surface

/-- Tightness with the inner society induced on all vertices drawn in the noose disc. -/
@[expose] def IsTightDrawn {S V : Type} [TopologicalSpace S] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (R : TWCylindricalRendition (S := S) G Ω) (θ : ℕ) : Prop :=
  (∃ Z : Set V, Z.ncard ≤ θ ∧ ∀ ⦃x y⦄,
    x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
    ∀ p : G.Walk x y, p.IsPath → (twWalkVertices p ∩ Z).Nonempty) ∨
  ∃ Δ : Set S, IsClosedDisc Δ ∧ R.vortex ⊆ Δ ∧ Δ ⊆ R.rendition.disk ∧
    discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes ∧
    θ ≤ (R.rendition.dec.boundary Δ).ncard ∧
    Nonempty (TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex)
      (R.rendition.dec.boundary Δ).ncard) ∧
    ∃ Ψ : CyclicPerm (R.rendition.dec.discVertices Δ),
      Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ ∧
      GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ) ∧
      twDepthAtMost (G.induce (R.rendition.dec.discVertices Δ)) Ψ (3 * θ)

end Paper2.Surfaces.TWCylindricalRendition
