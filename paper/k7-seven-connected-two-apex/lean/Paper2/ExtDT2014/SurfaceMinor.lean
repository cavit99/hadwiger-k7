module

public import Paper2.ExtDT2014.DrawingMinor
public import Paper2.ExtDT2014.FaceWidth
import GraphMinor.GM07.Section9CoreProved
import GraphMinor.GM07.CuffStep
import GraphMinor.Surface.Classification
import GraphMinor.Surface.HoleDisc

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
variable [ConnectedSpace S]

private theorem exists_closedSurfaceModel (hS : IsClosedSurface S) (hns : ¬ IsSphere S) :
    ∃ a b : ℕ, 1 ≤ a + b ∧ Nonempty (S ≃ₜ SurfaceModel a b 0) := by
  obtain ⟨a, b, c, he⟩ := classification S hS.isSurface inferInstance
  have hcount := GraphMinor.GM07.ncard_cuffs_of_homeomorph_surfaceModel he
  have hcuffs : cuffs S = ∅ := eq_empty_iff_forall_notMem.mpr fun C hC => by
    obtain ⟨x, hx, _⟩ := hC
    rw [closedSurface_bd_eq_empty hS] at hx
    exact hx
  have hc : c = 0 := by simpa [hcuffs] using hcount.symm
  rw [hc] at he
  refine ⟨a, b, ?_, he⟩
  by_contra! hab
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst a
  subst b
  exact hns ⟨he.some.trans isSphere_model.some⟩

/-- Dvořák–Thomas Theorem 23 in the directed drawing representation of
Robertson–Seymour VII (9.2). -/
theorem surfaceDigraph_minor_of_faceWidth (hS : IsClosedSurface S) (hns : ¬ IsSphere S)
    (H : GraphMinor.GM07.SurfaceDigraph S) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ G : GraphMinor.GM07.SurfaceDigraph S, HasFaceWidthAtLeast G.G r →
      GraphMinor.GM07.IsDigraphMinor H G := by
  let : T2Space S := hS.2.1
  obtain ⟨a, b, hab, he⟩ := exists_closedSurfaceModel hS hns
  obtain ⟨n, hn⟩ := GraphMinor.GM07.theorem_9_2_proof hS.isSurface a b hab he H
  refine ⟨max 1 n, le_max_left _ _, fun G hG => hn G ?_⟩
  exact (le_max_right _ _).trans (le_alpha_of_faceWidth hS hns hG)

/-- Dvořák–Thomas Theorem 23. A finite simple graph drawn on a connected
closed non-spherical surface is a minor of every drawing there of
sufficient face-width, including loopless multigraph drawings. The conclusion
uses the underlying simple graph of the host on its actual vertices. -/
theorem DT2014_23 (hS : IsClosedSurface S) (hns : ¬ IsSphere S)
    {W : Type} (F : SimpleGraph W) (D : GraphDrawing (Graph.ofSimpleGraph F) S) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ G : Drawing S, HasFaceWidthAtLeast G r →
      IsMinor F G.toGraph.toSimpleGraph := by
  obtain ⟨r, hr, h⟩ := surfaceDigraph_minor_of_faceWidth hS hns (orientDrawing D.drawing)
  refine ⟨r, hr, fun G hG => ?_⟩
  exact isMinor_of_directed_drawing_minor D.iso (h (orientDrawing G) hG).2

/-- Theorem 23 for a host with its own vertex and edge labels. -/
theorem DT2014_23_labelled (hS : IsClosedSurface S) (hns : ¬ IsSphere S)
    {W : Type} (F : SimpleGraph W) (D : GraphDrawing (Graph.ofSimpleGraph F) S) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {V E : Type} (G : Graph V E) (C : GraphDrawing G S),
      HasFaceWidthAtLeast C.drawing r → IsMinor F G.toSimpleGraph := by
  obtain ⟨r, hr, h⟩ := DT2014_23 hS hns F D
  exact ⟨r, hr, fun _ C hC => isMinor_of_hostIso (simpleIsoOfGraphIso C.iso).symm (h _ hC)⟩

end Paper2.ExtDT2014
