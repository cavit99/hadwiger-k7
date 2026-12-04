module

public import Paper2.HighTangle.WheelCopiesDrawing
public import Paper2.HighTangle.CleanDiscMetric

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.Surface

attribute [local instance] wheelCopyOrder

private def wheelRootIndex (p : ℕ) : Fin (p * 12) ≃ Fin p × (Fin 6 × Fin 2) :=
  (show Fin (p * 12) ≃ Fin p × Fin 12 from finProdFinEquiv.symm).trans
    (Equiv.prodCongr (Equiv.refl _) (@finProdFinEquiv 6 2).symm)

private def wheelRootVertices (p : ℕ) : Fin (p * 12) ↪ Fin p × Fin 93 :=
  (wheelRootIndex p).toEmbedding.trans ⟨fun x =>
    (x.1, wheelCentreInclusion (wheelForkLeaf x.2.1 x.2.2)), by
    intro x y he
    change (x.1, wheelCentreInclusion (wheelForkLeaf x.2.1 x.2.2)) =
      (y.1, wheelCentreInclusion (wheelForkLeaf y.2.1 y.2.2)) at he
    have hFirst := congrArg (Prod.fst : Fin p × Fin 93 → Fin p) he
    have hSecond := congrArg (Prod.snd : Fin p × Fin 93 → Fin 93) he
    exact Prod.ext hFirst (wheelForkLeaf_injective (wheelCentreInclusion.injective hSecond))⟩

/-- One respectful threshold plants all requested copies, including the
designated leaf at each of the twelve roots in every copy. -/
theorem plant_wheel_copies (dt : DT2014_27) (p : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      (D : SurfaceGraphDrawing SphereSpace G) {θ : ℕ}
      {T : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
      {dist : Set SphereSpace → Set SphereSpace → ℕ}, GM14.HasTangleMetric D.drawing θ T dist →
      d ≤ θ → ∀ supply : Fin 2 → Set V,
        (∀ a, p * 12 ≤ (supply a).ncard) →
        (∀ a, Separated (fun u v => dist {D.vertexPoint u} {D.vertexPoint v}) (2 * d + 1) (supply a)) →
        ∃ S : TemplateSubdivision (wheelCopies p) G,
          ∀ i j a, S.vertex (i, wheelCentreInclusion (wheelForkLeaf j a)) ∈ supply a := by
  obtain ⟨L⟩ := wheelCopies_sphere sphereSpace_isSphere p
  obtain ⟨d, hd, plant⟩ := plant_subcubic_from_dispersed_supplies dt sphereSpace_isClosedSurface L
    wheelCopies_subcubic
  refine ⟨d, hd, ?_⟩
  intro V _ G D θ T dist hm ho supply hn hs
  let R := wheelRootIndex p
  let supply' (k : Fin (p * 12)) := supply (R k).2.2
  have hl (k : Fin (p * 12)) : degree (wheelCopies p) (wheelRootVertices p k) ≤ 1 :=
    (wheelCopy_leaf_degree (R k).1 (R k).2.1 (R k).2.2).le
  have hd' := vertex_tangle_distance sphereSpace_isClosedSurface hm
  obtain ⟨S, hS⟩ := plant D hm ho
    (fun x => hd'.1 (D.vertex x)) (fun x y => hd'.2.1 (D.vertex x) (D.vertex y))
    (fun x y z => hd'.2.2 (D.vertex x) (D.vertex y) (D.vertex z)) (wheelRootVertices p) supply' hl
    (fun k => hn (R k).2.2) (fun k => hs (R k).2.2)
  refine ⟨S, fun i j a => ?_⟩
  let k := R.symm (i, j, a)
  have he : R k = (i, j, a) := R.apply_symm_apply _
  have h := hS k
  change S.vertex ((R k).1, wheelCentreInclusion (wheelForkLeaf (R k).2.1 (R k).2.2)) ∈ supply (R k).2.2 at h
  simpa only [he] using h

end Paper2.HighTangle
