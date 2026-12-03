module

public import Paper2.ExtNT2016.FaceCycleOrder
public import Paper2.ExtNT2016.BoundaryWalk
public import Paper2.ExtNT2016.FreeCellMinor
public import Paper2.ExtNT2016.FreeRim
public import Paper2.ExtNT2016.JumpMinor
public import Paper2.ExtNT2016.RigidReduction
import Paper2.ExtNT2016.Reduction
import GraphMinor.GM11.PerimeterPull

/-! The obstruction reduction on a rigid full cast. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set Topology SimpleGraph OrdinaryPinwheel GraphMinor Surface

variable {V : Type} {G : SimpleGraph V}

/-- A reduced cross with feet in the cyclic order of a ladder face. -/
structure LadderCross (T : LadderSubdivision G) (F : LadderFace) where
  q : Fin 4 → Fin (F.boundaryList T).length
  order : StrictMono q
  first : OffLadderPath T ((F.boundaryList T).get (q 0)) ((F.boundaryList T).get (q 2))
  second : OffLadderPath T ((F.boundaryList T).get (q 1)) ((F.boundaryList T).get (q 3))
  disjoint : Disjoint {x | x ∈ first.walk.support} {x | x ∈ second.walk.support}

def LadderCross.FreeOnCell {T : LadderSubdivision G} {c : Fin 104} (X : LadderCross T (.cell c)) : Prop :=
  (∀ j k : Fin 4, (k = 0 ∨ k = 1) →
    ¬ (((LadderFace.cell c).boundaryList T).get (X.q k) ∈ (T.path (cellStep c j).1).support ∧
      ((LadderFace.cell c).boundaryList T).get (X.q (k + 2)) ∈ (T.path (cellStep c j).1).support)) ∧
  (∀ j, ¬ (∀ k, ((LadderFace.cell c).boundaryList T).get (X.q k) ∈
    (T.path (cellStep c j).1).support ∨ ((LadderFace.cell c).boundaryList T).get (X.q k) ∈
    (T.path (cellStep c (j + 1)).1).support))

def LadderCross.FreeOnRim {T : LadderSubdivision G} {s : Fin 2} (X : LadderCross T (.rim s)) : Prop :=
  (∀ (e : Fin 104) (i : Fin 4), i.val < 2 →
    ¬ (((LadderFace.rim s).boundaryList T).get (X.q i) ∈ (T.path (.rim s e)).support ∧
      ((LadderFace.rim s).boundaryList T).get (X.q (i + 2)) ∈ (T.path (.rim s e)).support)) ∧
  (∀ e : Fin 104, ¬ ∀ i,
    ((LadderFace.rim s).boundaryList T).get (X.q i) ∈ (T.path (.rim s e)).support ∨
    ((LadderFace.rim s).boundaryList T).get (X.q i) ∈ (T.path (.rim s (e + 1))).support)

theorem FaceAllocation.exists_ladderCross_in_patch [Finite V] {S : LadderSubdivision G}
    (A : FaceAllocation S) {F : LadderFace} {P Q : Graph V (Sym2 V)}
    (h : (A.patchSociety F).IsCross P Q) :
    ∃ X : LadderCross S F, {x | x ∈ X.first.walk.support} ⊆ A.patchVerts F ∧
      {x | x ∈ X.second.walk.support} ⊆ A.patchVerts F := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, p, q, hd, hp, hq⟩ := A.exists_ordered_offLadder_cross_in_patch F h
  let loc : Fin 4 → Fin (F.boundaryList S).length := ![a, b, c, d]
  refine ⟨⟨loc, Fin.strictMono_iff_lt_succ.mpr ?_, p, q, hd⟩, hp, hq⟩
  intro j
  fin_cases j
  · exact hab
  · exact hbc
  · exact hcd

theorem FaceAllocation.exists_ladderCross [Finite V] {S : LadderSubdivision G}
    (A : FaceAllocation S) {F : LadderFace} {P Q : Graph V (Sym2 V)}
    (h : (A.patchSociety F).IsCross P Q) : Nonempty (LadderCross S F) := by
  obtain ⟨X, _, _⟩ := A.exists_ladderCross_in_patch h
  exact ⟨X⟩

/-- The actual replacement paths supply the boundary orders of the
spherical ladder drawing. -/
theorem exists_ladder_face_drawing [Finite V] (S : LadderSubdivision G) :
    Nonempty (LadderFaceDrawing S (OnePoint EuclideanPlane)) :=
  exists_polar_ladder_face_drawing S (fun F a => F.boundary_consecutive_adj S a)

/-- Rural patches on the original subdivided ladder give planarity. -/
theorem planar_of_rural_allocated_faces [Finite V] {S : LadderSubdivision G}
    (A : FaceAllocation S) (h : ∀ F, (A.patchSociety F).IsRuralSociety) : IsPlanar G := by
  obtain ⟨D⟩ := exists_ladder_face_drawing S
  have hSphere : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  exact planar_of_rural_ladder_patches (GM11.IsSphere.isClosedSurface hSphere).1 hSphere D A h

/-- In the nonplanar, seven-clique-minor-free case, a rigid feasible
ladder has a local triad or a non-free cross on a cell or ring. -/
theorem exists_rigid_ladder_obstruction [Finite V] {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs) (hc : IsKConnected 6 G) (hfree : ¬ HasK7Minor G)
    (hnp : ¬ IsPlanar (delete G (range hubs))) :
    ∃ (S' : LadderSubdivision G) (N : FeasibleMould S' hubs),
      RigidLadder S' hubs ∧ (∀ i a, FullLink S'.carrier (range hubs) (N.link i a)) ∧
      let T := ladderOffHubs S' hubs N
      (∃ C : LadderComponent T, LocalTriadFeet T (componentAttachments T C)) ∨
        (∃ c, ∃ X : LadderCross T (.cell c), ¬ X.FreeOnCell) ∨
        ∃ s, ∃ X : LadderCross T (.rim s), ¬ X.FreeOnRim := by
  obtain ⟨S', _, ⟨N, hN⟩, hRigid⟩ := exists_fullCast_rigid_ladder M hc hfree
  refine ⟨S', N, hRigid, hN, ?_⟩
  let T := ladderOffHubs S' hubs N
  obtain ⟨D⟩ := exists_ladder_face_drawing T
  have hSphere : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  rcases planar_or_ladder_obstruction (GM11.IsSphere.isClosedSurface hSphere).1 hSphere D
      (fourConnected_delete_hubs hc hubs) with hp | hj | ht | ⟨A, F, P, Q, hX⟩
  · exact (hnp hp).elim
  · exact (hfree (hasK7Minor_of_jump_off_hubs N hj)).elim
  · exact Or.inl ht
  · obtain ⟨X⟩ := A.exists_ladderCross hX
    let hS : S'.carrier.verts ⊆ (range hubs)ᶜ := fun _ hx hy =>
      Set.disjoint_left.mp N.outside hy hx
    cases F with
    | rim s =>
      refine Or.inr (Or.inr ⟨s, X, fun h => hfree ?_⟩)
      exact hasK7Minor_of_free_rim_cross_off_hubs N s hS (ladderOffHubs_eq_restrict S' hubs N hS)
        X.q X.order X.first X.second X.disjoint h.1 h.2
    | cell c =>
      refine Or.inr (Or.inl ⟨c, X, fun h => hfree ?_⟩)
      exact hasK7Minor_of_free_cell_cross_off_hubs N c hS (ladderOffHubs_eq_restrict S' hubs N hS)
        X.q X.order X.first X.second X.disjoint h.1 h.2

end Paper2.ExtNT2016
