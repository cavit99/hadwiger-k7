module

public import Paper2.Surfaces.DrawingRelabel
public import Paper2.Surfaces.ProjectiveGridTangle
import Paper2.Surfaces.PlanarK33
public import GraphMinor.Surface.TopologyStatements
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! A projective triangulation whose surviving regions retain a complete
bipartite minor, with the finite vertex labels used by Theorem 3.7. -/

@[expose] public section

namespace Paper2.Surfaces.ProjectiveSquareMesh

open GraphMinor Surface Set SimpleGraph

private def induceComapIso {U V : Type} (e : U ≃ V) (G : SimpleGraph V) (S : Set V) :
    (G.comap e).induce (e ⁻¹' S) ≃g G.induce S where
  toEquiv :=
    { toFun := fun v => ⟨e v.val,v.property⟩
      invFun := fun w => ⟨e.symm w.val,by simp⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.val) }
  map_rel_iff' := Iff.rfl

/-- For every deletion budget, a finite projective triangulation has
nested connected regions, each of which contains a complete bipartite
minor with two classes of size three. -/
theorem exists_triangulation_with_persistent_k33 (b : ℕ) :
    ∃ (n : ℕ) (F : SimpleGraph (Fin n)) (D : SimpleDrawing .projective F),
      Triangulates D ∧ ∃ P : PersistentRegions F b,
        ∀ Z, Z.ncard ≤ b →
          IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (F.induce (P.region Z)) := by
  classical
  let j := 6 * (4*b + 1) + 1
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hb : 2*b < j+2 := by dsimp [j]; omega
  let P := cleanCrossRegions (show 1 ≤ j by omega) hb
  let : Fintype (Vertex j) := Fintype.ofFinite (Vertex j)
  let e := (Fintype.equivFin (Vertex j)).symm
  let F := (graph j).comap e
  let r : F ≃g graph j := ⟨e,Iff.rfl⟩
  have image_card (Z : Set (Fin (Fintype.card (Vertex j)))) : (e '' Z).ncard = Z.ncard :=
    ncard_image_of_injective Z e.injective
  let R : PersistentRegions F b :=
    { region := fun Z => e ⁻¹' P.region (e '' Z)
      connected := fun Z hZ => (induceComapIso e (graph j) _).connected_iff.mpr
        (P.connected (e '' Z) ((image_card Z).trans_le hZ))
      avoids := fun Z => Set.disjoint_left.mpr fun v hv hZ =>
        Set.disjoint_left.mp (P.avoids (e '' Z)) hv ⟨v,hZ,rfl⟩
      nested := fun hZZ' hZ' => preimage_mono
        (P.nested (image_mono hZZ') ((image_card _).trans_le hZ')) }
  refine ⟨_, F, (drawing (by omega)).relabel r, (triangulates hj).relabel r, R, ?_⟩
  intro Z hZ
  have hbound : 6 * (4*(e '' Z).ncard + 1) < j+1 := by
    rw [image_card]
    dsimp [j]
    omega
  let i := induceComapIso e (graph j) (P.region (e '' Z))
  exact (cleanCross_hasK33Minor (by omega) (e '' Z) hbound).trans
    ⟨MinorModel.ofHom i.symm.toHom i.symm.injective⟩

/-- For each deletion budget the concrete projective mesh retains a
unique non-planar component. -/
theorem exists_triangulation_with_unique_nonplanar_component (b : ℕ) :
    ∃ (j : ℕ) (D : SimpleDrawing .projective (graph j)),
      Triangulates D ∧ UniqueNonplanarAfter (graph j) b := by
  let j := 6 * (4*b + 1) + 1
  have hj : 2 ≤ j := by dsimp [j]; omega
  refine ⟨j, drawing (by omega), triangulates hj, ?_⟩
  apply uniqueNonplanarAfter_of_cleanCross (by omega : 1 ≤ j) (by dsimp [j]; omega)
  intro Z hZ
  exact not_planar_of_k33_minor
    (cleanCross_hasK33Minor (by omega : 1 ≤ j) Z (by dsimp [j]; omega))

/-- The projective quotient is nonspherical, witnessed by the finite
mesh drawing and its complete bipartite minor. -/
theorem projective_not_isSphere : ¬ GraphMinor.Surface.IsSphere SurfaceKind.projective.Space := by
  rintro ⟨e⟩
  obtain ⟨n, F, D, _, R, hMinor⟩ := exists_triangulation_with_persistent_k33 0
  let f : SurfaceKind.projective.Space ≃ₜ SurfaceKind.sphere.Space :=
    e.trans (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := EuclideanPlane) (by simp))
  let i := (SimpleGraph.Embedding.induce (G := F) (R.region ∅)).toHom
  exact not_planar_of_k33_minor ((hMinor ∅ (by simp)).trans
    ⟨MinorModel.ofHom i Subtype.val_injective⟩) (D.isPlanar_of_sphere_homeomorph f)

end Paper2.Surfaces.ProjectiveSquareMesh
