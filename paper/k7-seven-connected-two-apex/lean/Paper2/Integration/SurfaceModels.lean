module

public import Paper2.Integration.SurfaceDrawings
public import Paper2.Surfaces.ProjectiveCoreRootInput
public import Paper2.Surfaces.KleinSurfaceTopology
public import Paper2.Surfaces.ProjectiveCharts
public import Paper2.ExtBridges.KleinQuotient
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM19.FragmentSides
import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section

namespace Paper2.Integration

open GraphMinor Surface SimpleGraph Set Surfaces

theorem sphereKind_isSphere : IsSphere SurfaceKind.sphere.Space :=
  ⟨(onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := EuclideanPlane) (by simp)).symm⟩

theorem surfaceKind_closed (s : SurfaceKind) : IsClosedSurface s.Space := by
  cases s with
  | sphere => exact (GM11.IsSphere.isClosedSurface sphereKind_isSphere).1
  | projective => exact ProjectiveCharts.projective_isClosedSurface
  | klein => exact klein_isClosedSurface

theorem surfaceKind_connected (s : SurfaceKind) : ConnectedSpace s.Space := by
  cases s with
  | sphere => exact (GM11.IsSphere.isClosedSurface sphereKind_isSphere).2
  | projective =>
    exact inferInstanceAs (ConnectedSpace (Quotient (Relation.EqvGen.setoid projectiveSide)))
  | klein =>
    exact inferInstanceAs (ConnectedSpace (Quotient (Relation.EqvGen.setoid Surfaces.kleinSide)))

theorem sphereKind_model : Nonempty (SurfaceKind.sphere.Space ≃ₜ SurfaceModel 0 0 0) :=
  GM19.nonempty_homeomorph_of_isSphere sphereKind_isSphere

theorem kleinKind_model : Nonempty (SurfaceKind.klein.Space ≃ₜ SurfaceModel 0 2 0) :=
  ExtBridges.kleinQuotient_model

def surfaceGraphDrawing {s : SurfaceKind} {V : Type} {G : SimpleGraph V}
    (D : SimpleDrawing s G) : HighTangle.SurfaceGraphDrawing s.Space G :=
  ⟨D.drawing, D.vertex, D.edge, D.incident⟩

theorem dt2014RootedMinor : Surfaces.DT2014RootedMinor := by
  intro U _ H s _ hDraw
  obtain ⟨D⟩ := hDraw
  obtain ⟨r, _, h⟩ := dt2014_27 (surfaceKind_closed s) (surfaceGraphDrawing D)
  refine ⟨r, ?_⟩
  intro V _ G C θ T d hm hr X f hfar
  let := Fintype.ofFinite X
  let e := (Fintype.equivFin X).symm
  let leaves : Fin (Fintype.card X) ↪ U :=
    ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  let roots : Fin (Fintype.card X) ↪ V :=
    ⟨f ∘ e, f.injective.comp e.injective⟩
  obtain ⟨M, hM⟩ := h (surfaceGraphDrawing C) hm hr leaves roots
    (fun _ _ hij => hfar _ _ (e.injective.ne hij))
  refine ⟨M, fun x => ?_⟩
  have hx := hM (e.symm x)
  change f (e (e.symm x)) ∈ M.bag (e (e.symm x)).val at hx
  rwa [e.apply_symm_apply] at hx

end Paper2.Integration
