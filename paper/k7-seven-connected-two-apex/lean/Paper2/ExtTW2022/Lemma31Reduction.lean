module

public import Paper2.ExtTW2022.TightCrossPacking
public import Paper2.ExtTW2022.CleanNooseCut

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- In the large linkage case, a depth bound on the graph drawn in the
tight noose gives the claimed vortex-free shore or a packing of rim
crosses meeting every cycle. The lifted paths preserve the supports
of the inner crosses in their consecutive rim intervals. -/
theorem vortexFreeSide_or_rim_cross_packing_of_drawn_noose {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) (R : TWCylindricalRendition (S := S) G Ω)
    (hClean : HasCleanCells R) {n : ℕ} (N : R.Nest n)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk)
    (hVor : R.vortex ⊆ Δ) (hBd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    (L : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) (R.rendition.dec.boundary Δ).ncard)
    {Ψ : CyclicPerm (R.rendition.dec.discVertices Δ)}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {θ : ℕ} (hθ : 0 < θ)
    (hDepth : twDepthAtMost (G.induce (R.rendition.dec.discVertices Δ)) Ψ (3 * θ)) (r : ℕ) :
    TWVortexFreeSide S G Ω (12 * θ * r) ∨
    ∃ K : TWLinkage G Ω.bar Ω.bar ((r + 1) + (r + 1)), ∃ O : RimLinearOrder Ψ,
      ∃ C : Fin (r + 1) → OrderedCross (G.induce (R.rendition.dec.discVertices Δ)) Ψ.bar O.rank,
      (∀ i, Ω.Crosses (K.first (Fin.castAdd (r + 1) i)) (K.last (Fin.castAdd (r + 1) i))
        (K.first (Fin.natAdd (r + 1) i)) (K.last (Fin.natAdd (r + 1) i))) ∧
      (∀ j i, (twWalkVertices (K.path j) ∩ (N.cycle i).vertices).Nonempty) ∧
      (∀ i, (twWalkVertices (K.path (Fin.castAdd (r + 1) i)) ∪
        twWalkVertices (K.path (Fin.natAdd (r + 1) i))) ∩ R.rendition.dec.discVertices Δ =
        Subtype.val '' (C i).vertices) ∧
      ∀ ⦃i j⦄, i < j → ∀ ⦃x y⦄, x ∈ (C i).vertices → x ∈ Ψ.bar →
        y ∈ (C j).vertices → y ∈ Ψ.bar → O.rank x < O.rank y := by
  rcases tight_inner_crosses_or_small_deletion hS R hClean N hΔ hSub hVor hBd L
    Subset.rfl hBar hOrder hDepth hθ r with ⟨Z,hZ,hNo⟩ | hK
  · exact Or.inl (vortexFreeSide_of_crossFree_drawn_inner_cut hS R hClean hΔ hSub hVor
      (hBd.trans (image_subset_range _ _)) hBar hOrder hZ hNo)
  · exact Or.inr hK

end Paper2.ExtTW2022
