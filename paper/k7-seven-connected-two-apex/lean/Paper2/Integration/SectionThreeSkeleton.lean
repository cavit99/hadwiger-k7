module

public import Paper2.Integration.Arrangements
public import Paper2.Surfaces.External
public import GraphMinor.GM16.SpanTransport

@[expose] public section

namespace Paper2.Integration

open GraphMinor GM07 GM10 GM11 GM12 GM14 GM16 Surface Surfaces Set SimpleGraph

section HomeomorphicDrawings

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

def drawingVertexImage (ψ : X ≃ₜ Z) (D : Drawing X) :
    D.V ≃ (mapDrawingHomeo ψ D).V :=
  (ψ.toEquiv.image D.V).trans (Equiv.subtypeEquivRight fun _ => Iff.rfl)

noncomputable def drawingEdgeImage (ψ : X ≃ₜ Z) (D : Drawing X) :
    D.E ≃ (mapDrawingHomeo ψ D).E :=
  (Equiv.Set.image (image ψ) D.E (image_injective.mpr ψ.injective)).trans
    (Equiv.subtypeEquivRight fun _ => by rw [mapDrawingHomeo_edges])

theorem drawingVertexImage_val (ψ : X ≃ₜ Z) (D : Drawing X) (x : D.V) :
    (drawingVertexImage ψ D x).val = ψ x.val := rfl

theorem drawingEdgeImage_val (ψ : X ≃ₜ Z) (D : Drawing X) (e : D.E) :
    (drawingEdgeImage ψ D e).val = ψ '' e.val := rfl

theorem drawingImage_incident (ψ : X ≃ₜ Z) (D : Drawing X) (x : D.V) (e : D.E) :
    (drawingVertexImage ψ D x).val ∈ closure (drawingEdgeImage ψ D e).val ↔
      x.val ∈ closure e.val := by
  rw [drawingVertexImage_val, drawingEdgeImage_val, ← ψ.image_closure]
  exact ψ.injective.mem_set_image

end HomeomorphicDrawings

section Skeleton

/-- Keep the original skeleton's vertices, edge identities and host branch
sets while moving the drawing to the surface used in Section 3. -/
noncomputable def CappedArrangement.sectionThreeSkeleton {V : Type} [Finite V]
    {G : SimpleGraph V} {η T} (A : CappedArrangement G η T) (s : SurfaceKind)
    (ψ : @Homeomorph A.Space s.Space A.topology _) : ArrangementSkeleton G := by
  letI := A.topology
  letI := A.hausdorff
  letI : T2Space s.Space := ψ.symm.isEmbedding.t2Space
  classical
  choose left right hne hend using A.edgeEnds
  let C : LooplessMultigraph A.drawing.V A.drawing.E := ⟨left, right, hne⟩
  let D : MultigraphDrawing s C :=
    { drawing := mapDrawingHomeo ψ A.drawing
      vertex := drawingVertexImage ψ A.drawing
      edge := drawingEdgeImage ψ A.drawing
      incident := by
        intro x e
        rw [drawingImage_incident]
        have hmem : x.val ∈ closure e.val ↔ x.val ∈ closure e.val ∩ A.drawing.V :=
          ⟨fun h => ⟨h, x.property⟩, fun h => h.1⟩
        rw [hmem, hend e]
        simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff]
        rfl }
  let M := A.minorAfterDeletingApices
  refine {
    surface := s
    apices := A.apices
    Vertex := A.drawing.V
    Edge := A.drawing.E
    graph := C
    drawing := D
    cellular := isTwoCell_map ψ A.metric.1.1
    respectful := ⟨A.order, mapT ψ A.orientation, ?_, isRespectful_map ψ A.metric.1.2.2⟩
    minor := ⟨M.bag, M.connected, M.disjoint, ?_⟩ }
  · change IsTangle (mapDrawingHomeo ψ A.drawing).toHypergraph A.order (mapT ψ A.orientation)
    rw [toHypergraph_map]
    exact isTangle_mapT ψ A.metric.1.2.1
  · intro u v h
    change u ≠ v ∧ ((∃ e, left e = u ∧ right e = v) ∨
      (∃ e, left e = v ∧ right e = u)) at h
    rcases h with ⟨hne', ⟨e, he₁, he₂⟩ | ⟨e, he₁, he₂⟩⟩
    · apply M.contact
      exact ⟨hne', e.val, e.property, u.property, v.property, by rw [hend e, he₁, he₂]⟩
    · apply M.contact
      exact ⟨hne', e.val, e.property, u.property, v.property, by rw [hend e, he₁, he₂, pair_comm]⟩

theorem dt2014_28_skeleton_of_models
    (models : ∀ {X : Type} [TopologicalSpace X],
      (∃ b ≤ 2, Nonempty (X ≃ₜ SurfaceModel 0 b 0)) →
      ∃ s : SurfaceKind, Nonempty (X ≃ₜ s.Space)) :
    ∀ φ : ℕ → ℕ, Monotone φ → (∀ a, 1 ≤ φ a) →
      ∃ Θ α : ℕ, α < Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V)
        (T : Surfaces.HostTangle G), Θ ≤ T.order → ¬ HasK7Minor G →
        ∃ C : ArrangementSkeleton G, C.apices.ncard ≤ α ∧ φ C.apices.ncard ≤ C.respectful.order := by
  intro φ _ _
  obtain ⟨_, _, h⟩ := exists_cappedArrangement
  obtain ⟨Θ, α, hα, h⟩ := h φ
  refine ⟨Θ, α, hα, ?_⟩
  intro V _ G T hΘ hf
  obtain ⟨A, _, _, hA, hφ, _⟩ := h G T.order T.orientation T.tangle hΘ hf
  let : TopologicalSpace A.Space := A.topology
  obtain ⟨s, ⟨ψ⟩⟩ := models A.surfaceModel
  exact ⟨A.sectionThreeSkeleton s ψ, hA, hφ⟩

end Skeleton

end Paper2.Integration
