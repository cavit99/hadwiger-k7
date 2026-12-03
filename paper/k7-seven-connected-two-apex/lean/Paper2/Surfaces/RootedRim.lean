module

public import GraphMinor.GM14.Defs
import GraphMinor.GM14.Section7b
import GraphMinor.GM10.Section12

/-! Freeness of the five chosen rim contacts after clearing the inner
zone, using Graph Minors XIV (7.8) on all six disjoint tails. -/

public section

namespace Paper2.Surfaces

open GraphMinor GM10 GM14 Surface Set

/-- The first five of six disjoint tails through nested zones are free
after clearing the innermost disc. The outer disc may be a smaller
zone, provided it contains all atoms at distance below six. -/
theorem free_five_rim_contacts_after_clearing {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] (hX : IsClosedSurface X)
    {H C₀ C₁ : Drawing X} {θ lam₀ lam₁ : ℕ}
    {T T' : Set (Hypergraph X (Set X) × Hypergraph X (Set X))}
    {d d' : Set X → Set X → ℕ} {z Δ₀ Δ₁ : Set X}
    {C : Fin 3 → Drawing X} {Δ : Fin 3 → Set X}
    {P : Fin 6 → Drawing X} {v u : Fin 6 → X}
    (hθ : 6 + 4*lam₀ + 2 + lam₁ ≤ θ) (hMetric : HasTangleMetric H θ T d)
    (hClear : IsClearedTangle H T d θ lam₀ (Δ₀ \ subBd Δ₀) T' d')
    (hC₀ : C₀.IsCircuit) (hC₀s : C₀.IsSubdrawing H)
    (hDisc₀ : IsClosedDisc Δ₀) (hRim₀ : subBd Δ₀ = C₀.U)
    (hC₁ : C₁.IsCircuit) (hC₁s : C₁.IsSubdrawing H)
    (hDisc₁ : IsClosedDisc Δ₁) (hRim₁ : subBd Δ₁ = C₁.U)
    (hNest : Δ₀ ⊆ Δ₁ \ subBd Δ₁)
    (hZone₀ : IsLambdaZoneAround H d lam₀ z (Δ₀ \ subBd Δ₀))
    (hZone₁ : IsLambdaZoneAround H d lam₁ z (Δ₁ \ subBd Δ₁))
    (hBall : ∀ x ∈ H.A, d z x < 6 → x ⊆ Δ₁ \ subBd Δ₁)
    (hC : ∀ i, (C i).IsCircuit ∧ (C i).IsSubdrawing H ∧ IsClosedDisc (Δ i) ∧
      subBd (Δ i) = (C i).U ∧ Δ₀ ⊆ Δ i ∧ Δ i ⊆ Δ₁)
    (hCdis : Pairwise fun i j => Disjoint (C i).V (C j).V)
    (hTail : ∀ i, (P i).IsPathBetween (v i) (u i) ∧ (P i).IsSubdrawing H ∧
      v i ∈ C₀.V ∧ u i ∈ C₁.V ∧ Disjoint (P i).U (Δ₀ \ subBd Δ₀))
    (hTailDis : Pairwise fun i j => Disjoint (P i).V (P j).V) :
    IsFreeSet (clearedSubdrawing H (Δ₀ \ subBd Δ₀)).toHypergraph T'
      (θ - 4*lam₀ - 2) (range fun i : Fin 5 => v i.castSucc) := by
  have hRadius : lam₁ ≤ θ - 6 - 4*lam₀ - 2 := by omega
  have hOuter : IsLambdaZoneAround H d (θ - 6 - 4*lam₀ - 2) z (Δ₁ \ subBd Δ₁) :=
    { hZone₁ with
      dist_le := fun x hx hsub => (hZone₁.dist_le x hx hsub).trans hRadius
      two_le_of_edge := fun hx => (hZone₁.two_le_of_edge hx).trans hRadius }
  have hFree := theorem_7_8_proof hX inferInstance (beta := 6) (by decide) (by decide)
    (by omega) hMetric hClear hC₁ hC₁s hDisc₁ hRim₁ hC₀ hC₀s hDisc₀ hRim₀
    ⟨hZone₀.z_subset, hNest⟩ hOuter hZone₀ hBall hC hCdis hTail hTailDis
  refine IsFreeSet.subset hClear.hasMetric.1.2.1 hFree ?_
  rintro x ⟨i, hi⟩
  exact ⟨i.castSucc, hi⟩

end Paper2.Surfaces
