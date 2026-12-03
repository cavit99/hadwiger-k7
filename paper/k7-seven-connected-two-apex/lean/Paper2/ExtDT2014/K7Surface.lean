module

public import Paper2.ExtDT2014.PortrayalArrangement
public import Paper2.ExtDT2014.SurfaceMinor
public import Paper2.ExtDT2014.TorusModel
import GraphMinor.GM16.FiniteLineGraphDrawing
import GraphMinor.Surface.HoleDisc

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM17 GraphMinor.Surface

/-- A portrayal on a surface excluding a seven-clique drawing can be capped on the sphere,
the projective plane, or the Klein bottle. -/
theorem exists_capped_K7_portrayal {V E : Type} {G : Hypergraph V E}
    (π : Portrayal G)
    (hno : ¬ CanBeDrawn π.S (asHypergraph (⊤ : SimpleGraph (Fin 7)))) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : GM19.IsCappedSurface π.S S),
      ∃ b ≤ 2, Nonempty (S ≃ₜ SurfaceModel 0 b 0) := by
  obtain ⟨S, _, cap, hno'⟩ := exists_cappedPortrayal π (asHypergraph_isGraph _) hno
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace S := cap.connected
  exact ⟨S, inferInstance, cap, closed_surface_K7_restriction cap.isClosedSurface hno'⟩

private theorem exists_graphDrawing_of_canBeDrawn {S W : Type} [TopologicalSpace S]
    [T2Space S] [Finite W] {H : SimpleGraph W} (h : CanBeDrawn S (asHypergraph H)) :
    Nonempty (GraphDrawing (Graph.ofSimpleGraph H) S) := by
  obtain ⟨f, L, hf, hL, _, hmeet, hvertex⟩ := h
  have hL' (e : Sym2 W) (he : e ∈ H.edgeSet) (u v : W)
      (huv : (Graph.ofSimpleGraph H).IsLink e u v) :
      IsLineWithEnds (L e) (f u) (f v) := by
    obtain ⟨rfl, hab⟩ := (Graph.ofSimpleGraph_isLink H e u v).mp huv
    exact hL _ he u v ⟨v, rfl, he⟩ ⟨u, Sym2.eq_swap, he⟩ hab.ne
  obtain ⟨D, _⟩ := GM16.exists_graphDrawing_of_finite_lines (Graph.ofSimpleGraph H)
    (by change (univ : Set W).Finite; exact finite_univ) (Set.toFinite _)
    f hf L (fun e v huv => by
      obtain ⟨rfl, hab⟩ := (Graph.ofSimpleGraph_isLink H e v v).mp huv
      exact hab.ne rfl)
    hL' (fun e he v hv h => by
      obtain ⟨w, rfl, he'⟩ := hvertex e he v hv h
      exact (Graph.ofSimpleGraph_isLink H _ v w).mpr ⟨rfl, H.mem_edgeSet.mp he'⟩ |>.inc_left)
    hmeet
  exact ⟨D⟩

/-- On a fixed closed connected surface outside the three permitted models,
sufficient face-width forces a seven-clique minor. -/
theorem hasK7Minor_of_large_faceWidth {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hS : IsClosedSurface S) (hmodels : ¬ ∃ b ≤ 2, Nonempty (S ≃ₜ SurfaceModel 0 b 0)) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ D : Drawing S, HasFaceWidthAtLeast D r →
      IsMinor (⊤ : SimpleGraph (Fin 7)) D.toGraph.toSimpleGraph := by
  let : T2Space S := hS.2.1
  have hdraw : CanBeDrawn S (asHypergraph (⊤ : SimpleGraph (Fin 7))) := by
    by_contra h
    exact hmodels (closed_surface_K7_restriction hS h)
  obtain ⟨D⟩ := exists_graphDrawing_of_canBeDrawn hdraw
  have hns : ¬ IsSphere S := fun h =>
    hmodels ⟨0, by decide, ⟨h.some.trans isSphere_model.some.symm⟩⟩
  exact DT2014_23 hS hns _ D

end Paper2.ExtDT2014
