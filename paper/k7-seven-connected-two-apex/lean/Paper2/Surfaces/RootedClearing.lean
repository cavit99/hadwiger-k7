module

public import Paper2.Surfaces.RootedContactLinkage
public import Paper2.Surfaces.RootedRim
import GraphMinor.GM14.Section3
import GraphMinor.GM14.DiscSlope

/-! Rooted linkage in a projective drawing after clearing a circular zone. -/

public section

namespace Paper2.Surfaces

open GraphMinor GM10 GM14 Surface Set SimpleGraph

/-- Five free contacts on the cleared rim give a rooted minor on the far
side. Disjoint interior prefixes attach it to the original starts and
keep the unused sixth start outside the model. -/
theorem rooted_five_after_clearing (LT2019_5_8 : GM19.GM12Theorem32Statement.{0}) :
    ∃ threshold : ℕ, ∀ {V : Type} {F : SimpleGraph V}
      (D : SimpleDrawing .projective F)
      {θ lam : ℕ} {T T' : Set (Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space) ×
        Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space))}
      {d d' : Set SurfaceKind.projective.Space → Set SurfaceKind.projective.Space → ℕ}
      {z B : Set SurfaceKind.projective.Space},
      threshold + 4 * lam + 2 ≤ θ →
      IsClosedDisc B →
      IsLambdaZoneAround D.drawing d lam z (B \ subBd B) →
      IsClearedTangle D.drawing T d θ lam (B \ subBd B) T' d' →
      ∀ (root : Fin 5 ↪ V), (∀ i, (D.vertex (root i)).val ∈ subBd B) →
        IsFreeSet (clearedSubdrawing D.drawing (B \ subBd B)).toHypergraph T'
          (θ - 4 * lam - 2) (range fun i => (D.vertex (root i)).val) →
        ∀ {start : Fin 5 → V} (lead : ∀ i, F.Walk (start i) (root i)),
          (Pairwise fun i j => Disjoint {x | x ∈ (lead i).support} {x | x ∈ (lead j).support}) →
          (∀ i x, x ∈ (lead i).support → x ≠ root i → (D.vertex x).val ∈ B \ subBd B) →
          ∀ sixth : V, (D.vertex sixth).val ∈ B \ subBd B →
            (∀ i, sixth ∉ (lead i).support) →
            ∃ M : MinorModel (clique 5) F, ∀ i, start i ∈ M.bag i ∧ sixth ∉ M.bag i := by
  obtain ⟨threshold, hLink⟩ := rooted_five_of_free_projective_rim LT2019_5_8
  refine ⟨threshold, ?_⟩
  intro V F D θ lam T T' d d' z B hθ hB hZone hClear root hRoot hFree
    start lead hDisj hInterior sixth hSixth hAvoid
  let Γ := clearedSubdrawing D.drawing (B \ subBd B)
  have hΓ := clearedSubdrawing_isSubdrawing D.drawing (B \ subBd B)
  have hU : Γ.U = D.drawing.U \ (B \ subBd B) := clearedSubdrawing_U hZone
  have hRim : subBd B = discBd B :=
    GM14.IsClosedDisc.subBd_eq_discBd ProjectiveCharts.projective_isClosedSurface hB
  have hInside : Γ.U ∩ B ⊆ discBd B := by
    intro x hx
    exact hRim.subset (Classical.not_not.mp (fun h => (hU.subset hx.1).2 ⟨hx.2,h⟩))
  obtain ⟨M,hM⟩ := hLink D hΓ (by omega) hClear.hasMetric B root
    hB hInside (fun i => hRim ▸ hRoot i) hFree
  have hOutside (i) (x) (hx : x ∈ M.bag i) : (D.vertex x).val ∉ B \ subBd B :=
    (hU.subset (Γ.V_subset_U ((hM i).2 x hx))).2
  apply rooted_five_of_prefixes M lead (fun i => (hM i).1) hDisj ?_ sixth
    (fun i => ⟨fun hx => hOutside i sixth hx hSixth,hAvoid i⟩)
  intro i j hij
  refine Set.disjoint_left.mpr fun x hx hxM => ?_
  have heq : x = root i := by
    by_contra hn
    exact hOutside j x hxM (hInterior i x hx hn)
  exact Set.disjoint_left.mp (M.disjoint hij) (hM i).1 (heq ▸ hxM)

end Paper2.Surfaces
