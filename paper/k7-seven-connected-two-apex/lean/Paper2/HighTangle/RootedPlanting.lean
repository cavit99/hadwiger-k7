module

public import Paper2.HighTangle.Dispersion
public import GraphMinor.GM14.Defs

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Set SimpleGraph Surface

/-- A drawing with its original vertex and edge labels. -/
structure SurfaceGraphDrawing (S : Type) [TopologicalSpace S] {V : Type} (G : SimpleGraph V) where
  drawing : Drawing S
  vertex : V ≃ drawing.V
  edge : G.edgeSet ≃ drawing.E
  incident : ∀ v e, (vertex v).val ∈ closure (edge e).val ↔ v ∈ e.val

/-- Dvořák–Thomas, Theorem 27 of *List-coloring apex-minor-free graphs*
(arXiv:1401.1399v2, p. 32). A partial injection has its domain indexed by
`Fin k`. The separation condition uses the metric of the respectful
tangle on the geometric vertex atoms. -/
def DT2014_27 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S], IsClosedSurface S →
    ∀ {U : Type} [Finite U] {H : SimpleGraph U}, SurfaceGraphDrawing S H →
      ∃ d : ℕ, 1 ≤ d ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V} (D : SurfaceGraphDrawing S G)
        {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
        {dist : Set S → Set S → ℕ}, GM14.HasTangleMetric D.drawing θ T dist →
        d ≤ θ → ∀ {k : ℕ} (leaves : Fin k ↪ U) (roots : Fin k ↪ V),
        Pairwise (fun i j => d ≤ dist {(D.vertex (roots i)).val} {(D.vertex (roots j)).val}) →
        ∃ M : MinorModel H G, ∀ i, roots i ∈ M.bag (leaves i)

/-- Select the roots from their respective dispersed neighbour sets and
plant the prescribed rooted minor, using Dvořák–Thomas Theorem 27. -/
theorem plant_from_dispersed_supplies (dt : DT2014_27)
    {S : Type} [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S)
    {U : Type} [Finite U] {H : SimpleGraph U} (template : SurfaceGraphDrawing S H) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V} (D : SurfaceGraphDrawing S G)
      {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
      {dist : Set S → Set S → ℕ}, GM14.HasTangleMetric D.drawing θ T dist →
      d ≤ θ → let δ := fun x y => dist {(D.vertex x).val} {(D.vertex y).val}
      (∀ x, δ x x = 0) → (∀ x y, δ x y = δ y x) →
      (∀ x y z, δ x z ≤ δ x y + δ y z) →
      ∀ {k : ℕ} (leaves : Fin k ↪ U) (supply : Fin k → Set V),
        (∀ i, k ≤ (supply i).ncard) → (∀ i, Separated δ (2 * d + 1) (supply i)) →
        ∃ (M : MinorModel H G) (roots : Fin k ↪ V),
          ∀ i, roots i ∈ M.bag (leaves i) ∧ roots i ∈ supply i := by
  obtain ⟨d, hd, hplant⟩ := dt hS template
  refine ⟨d, hd, ?_⟩
  intro V _ G D θ T dist hmetric hθ δ hself hsymm htri k leaves supply hsize hsep
  obtain ⟨roots, hin, hfar⟩ := choose_dispersed_roots δ d hd hself hsymm htri supply hsize hsep
  obtain ⟨M, hM⟩ := hplant D hmetric hθ leaves roots hfar
  exact ⟨M, roots, fun i => ⟨hM i, hin i⟩⟩

end Paper2.HighTangle
