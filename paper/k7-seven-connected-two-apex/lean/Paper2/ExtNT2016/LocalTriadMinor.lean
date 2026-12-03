module

public import Paper2.ExtNT2016.StarLocalEscape
public import Paper2.ExtNT2016.LadderObstructions
import Paper2.ExtNT2016.Reduction
import GraphMinor.GM11.PerimeterPull

@[expose] public section

namespace Paper2.ExtNT2016

open Set Topology SimpleGraph OrdinaryPinwheel GraphMinor Surface

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A local triad in the hub-deleted graph closes the full-cast case. -/
theorem hasK7Minor_of_localTriad_off_hubs [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hc : IsKConnected 6 G)
    (hT : ∃ C : LadderComponent (ladderOffHubs S hubs M),
      LocalTriadFeet (ladderOffHubs S hubs M) (componentAttachments (ladderOffHubs S hubs M) C)) :
    HasK7Minor G := by
  by_cases hj : LadderJump (ladderOffHubs S hubs M)
  · exact hasK7Minor_of_jump_off_hubs M hj
  let h : S.carrier.verts ⊆ (range hubs)ᶜ := fun _ hx hy => Set.disjoint_left.mp M.outside hy hx
  rw [ladderOffHubs_eq_restrict S hubs M h] at hj hT
  obtain ⟨C, s, i, x, y, z, hx, hy, hz, hxs, hys, hzs, hface⟩ := hT
  let D := (exteriorIso S h).connectedComponentEquiv C
  have hco (a : V) (ha : a ∈ componentFeet S (componentVerts D))
      (b : V) (hb : b ∈ componentFeet S (componentVerts D)) : Cofacial S a b := by
    let a' : ↥(range hubs)ᶜ := ⟨a, h ha.1⟩
    let b' : ↥(range hubs)ᶜ := ⟨b, h hb.1⟩
    have ha' := (mappedComponent_attachment S h C a').mpr ha
    have hb' := (mappedComponent_attachment S h C b').mpr hb
    by_contra hn
    apply hj
    refine ⟨a', b', ?_, Or.inr ⟨C, ha', hb'⟩⟩
    rintro ⟨F, haF, hbF⟩
    exact hn ⟨F, (boundary_restrict h F a').mp haF, (boundary_restrict h F b').mp hbF⟩
  apply hasK7Minor_of_localTriad M hM hc D hco
  refine ⟨s, i, x.val, y.val, z.val, (mappedComponent_attachment S h C x).mp hx,
    (mappedComponent_attachment S h C y).mp hy, (mappedComponent_attachment S h C z).mp hz,
    (restrictLadder_mem_support S h _ x).mp hxs, (restrictLadder_mem_support S h _ y).mp hys,
    (restrictLadder_mem_support S h _ z).mp hzs, ?_⟩
  rintro F ⟨hxF, hyF, hzF⟩
  exact hface F ⟨(boundary_restrict h F x).mpr hxF,
    (boundary_restrict h F y).mpr hyF, (boundary_restrict h F z).mpr hzF⟩

/-- A counterexample to the full-cast assertion has a non-free
cross contained in an allocated face of a rigid ladder. -/
theorem exists_allocated_nonfree_cross_of_counterexample [Finite V] (M : FeasibleMould S hubs)
    (hc : IsKConnected 6 G) (hfree : ¬ HasK7Minor G)
    (hnp : ¬ IsPlanar (delete G (range hubs))) :
    ∃ (S' : LadderSubdivision G) (N : FeasibleMould S' hubs),
      RigidLadder S' hubs ∧ (∀ i a, FullLink S'.carrier (range hubs) (N.link i a)) ∧
      let T := ladderOffHubs S' hubs N
      ∃ (A : FaceAllocation T) (F : LadderFace) (X : LadderCross T F),
        {x | x ∈ X.first.walk.support} ⊆ A.patchVerts F ∧
        {x | x ∈ X.second.walk.support} ⊆ A.patchVerts F ∧
        ¬ (match F with | .cell _ => X.FreeOnCell | .rim _ => X.FreeOnRim) := by
  obtain ⟨S', _, ⟨N, hN⟩, hR⟩ := exists_fullCast_rigid_ladder M hc hfree
  refine ⟨S', N, hR, hN, ?_⟩
  let T := ladderOffHubs S' hubs N
  obtain ⟨D⟩ := exists_ladder_face_drawing T
  have hSphere : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  rcases planar_or_ladder_obstruction (GM11.IsSphere.isClosedSurface hSphere).1 hSphere
      D (fourConnected_delete_hubs hc hubs) with hp | hj | ht | ⟨A, F, P, Q, hX⟩
  · exact (hnp hp).elim
  · exact (hfree (hasK7Minor_of_jump_off_hubs N hj)).elim
  · exact (hfree (hasK7Minor_of_localTriad_off_hubs N hN hc ht)).elim
  · obtain ⟨X, hp, hq⟩ := A.exists_ladderCross_in_patch hX
    refine ⟨A, F, X, hp, hq, ?_⟩
    let hS : S'.carrier.verts ⊆ (range hubs)ᶜ := fun _ hx hy => Set.disjoint_left.mp N.outside hy hx
    cases F with
    | rim s =>
      intro h
      exact hfree (hasK7Minor_of_free_rim_cross_off_hubs N s hS (ladderOffHubs_eq_restrict S' hubs N hS)
        X.q X.order X.first X.second X.disjoint h.1 h.2)
    | cell c =>
      intro h
      exact hfree (hasK7Minor_of_free_cell_cross_off_hubs N c hS (ladderOffHubs_eq_restrict S' hubs N hS)
        X.q X.order X.first X.second X.disjoint h.1 h.2)

end Paper2.ExtNT2016
