module

public import Paper2.ExtNT2016.AdjacentCrossReduction
public import Paper2.ExtNT2016.LocalTriadMinor

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A full-cast counterexample has an allocated face cross with both
feet of one path on the same segment. The weakly free case is excluded
even when the four feet are in two adjacent segments. -/
theorem exists_allocated_same_segment_cross_of_counterexample [Finite V] (M : FeasibleMould S hubs)
    (hc : IsKConnected 6 G) (hfree : ¬ HasK7Minor G)
    (hnp : ¬ IsPlanar (delete G (range hubs))) :
    ∃ (S' : LadderSubdivision G) (N : FeasibleMould S' hubs),
      RigidLadder S' hubs ∧ (∀ i a, FullLink S'.carrier (range hubs) (N.link i a)) ∧
      ∃ hS : S'.carrier.verts ⊆ (range hubs)ᶜ,
        let T := restrictLadder S' hS
        ∃ (A : FaceAllocation T) (F : LadderFace) (X : LadderCross T F) (e : LadderEdge),
          {x | x ∈ X.first.walk.support} ⊆ A.patchVerts F ∧
          {x | x ∈ X.second.walk.support} ⊆ A.patchVerts F ∧
          (((F.boundaryList T).get (X.q 0) ∈ segmentVerts T e ∧
            (F.boundaryList T).get (X.q 2) ∈ segmentVerts T e) ∨
           ((F.boundaryList T).get (X.q 1) ∈ segmentVerts T e ∧
            (F.boundaryList T).get (X.q 3) ∈ segmentVerts T e)) := by
  classical
  obtain ⟨S', N, hR, hN, hCross⟩ := exists_allocated_nonfree_cross_of_counterexample M hc hfree hnp
  let hS : S'.carrier.verts ⊆ (range hubs)ᶜ := fun _ hx hh => Set.disjoint_left.mp N.outside hh hx
  dsimp only at hCross
  rw [ladderOffHubs_eq_restrict S' hubs N hS] at hCross
  obtain ⟨A, F, X, hP, hQ, _⟩ := hCross
  let T := restrictLadder S' hS
  let foot (j : Fin 4) := (F.boundaryList T).get (X.q j)
  refine ⟨S', N, hR, hN, hS, A, F, X, ?_⟩
  by_cases h : ∃ e, (foot 0 ∈ segmentVerts T e ∧ foot 2 ∈ segmentVerts T e) ∨
      (foot 1 ∈ segmentVerts T e ∧ foot 3 ∈ segmentVerts T e)
  · obtain ⟨e, he⟩ := h
    exact ⟨e, hP, hQ, he⟩
  · exact (hfree (hasK7Minor_of_weakly_free_patch_cross N hN hc hS A X (fun _ hx => hP hx) (fun _ hx => hQ hx)
      (fun e he => h ⟨e, Or.inl he⟩) (fun e he => h ⟨e, Or.inr he⟩))).elim

end Paper2.ExtNT2016
