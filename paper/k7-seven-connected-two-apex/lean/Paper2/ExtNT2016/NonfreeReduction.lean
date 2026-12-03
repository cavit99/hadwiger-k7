module

public import Paper2.ExtNT2016.AdjacentCrossReduction
public import Paper2.ExtNT2016.LocalTriadMinor
public import Paper2.ExtNT2016.SameSegmentNormalize
public import Paper2.ExtNT2016.SameSegmentShelter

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

/-- After normalising a cross on a rigid full cast, a counterexample
has either a tripod based on one segment or the adjacent escape of
the same-segment splice. -/
theorem exists_tripod_or_adjacent_escape_of_counterexample [Finite V] (M : FeasibleMould S hubs)
    (hc : IsKConnected 6 G) (hfree : ¬ HasK7Minor G)
    (hnp : ¬ IsPlanar (delete G (range hubs))) :
    ∃ (S' : LadderSubdivision G) (N : FeasibleMould S' hubs),
      RigidLadder S' hubs ∧ (∀ i a, FullLink S'.carrier (range hubs) (N.link i a)) ∧
      ∃ hS : S'.carrier.verts ⊆ (range hubs)ᶜ,
        let T := restrictLadder S' hS
        ∃ (A : FaceAllocation T) (F : LadderFace) (e : LadderEdge), F.uses e ∧
          ((∃ (rev : Bool) (o : Fin (F.boundaryList T).length) (d : ↥(range hubs)ᶜ)
            (W : SameSegmentTripod T e rev d),
            let p := directedPath T (e, rev)
            (∀ j ≤ p.length, (F.boundaryList T).get (cycleAdvance o j) = p.getVert j) ∧
            (∀ j, (F.boundaryList T).get j ∈ segmentVerts T e ↔ cycleOffset o j ≤ p.length) ∧
            d ∈ F.boundary T ∧ {x | x ∈ W.first.walk.support} ⊆ A.patchVerts F ∧
              {x | x ∈ W.second.walk.support} ⊆ A.patchVerts F) ∨
          (∃ (rev : Bool) (o : Fin (F.boundaryList T).length) (Y : SameSegmentCyclicCross T F o),
            let p := directedPath T (e, rev)
            (∀ j ≤ p.length, (F.boundaryList T).get (cycleAdvance o j) = p.getVert j) ∧
            (∀ j, (F.boundaryList T).get j ∈ segmentVerts T e ↔ cycleOffset o j ≤ p.length) ∧
            Y.inPatch A ∧ Y.foot 0 ∈ segmentVerts T e ∧ Y.foot 1 ∈ segmentVerts T e ∧
            Y.foot 2 ∈ segmentVerts T e ∧ Y.foot 3 ∉ segmentVerts T e ∧
            Nonempty (SameSegmentAdjacentEscape Y A e))) := by
  obtain ⟨S', N, hR, hN, hS, A, F, X, e, hP, hQ, hBad⟩ :=
    exists_allocated_same_segment_cross_of_counterexample M hc hfree hnp
  let T := restrictLadder S' hS
  have hr := rigid_bridges_off_hubs N hR
  dsimp only at hr
  rw [ladderOffHubs_eq_restrict S' hubs N hS] at hr
  rcases sameSegment_allocated_obstruction X A hP hQ e hBad hr.1 hr.2 with
      ⟨o, Y, hY, hWeak⟩ | ⟨rev, o, Y, hGet, hI, hY, h₀, h₁, h₂, h₃, hObs⟩
  · obtain ⟨Z, hz₁, hz₂, hZ₁, hZ₂⟩ := Y.exists_ladderCross A hY hWeak
    exact (hfree (hasK7Minor_of_weakly_free_patch_cross N hN hc hS A Z hz₁ hz₂ hZ₁ hZ₂)).elim
  · have hFoot (j : Fin 4) : Y.foot j ∈ F.boundary T :=
      (F.mem_boundaryList T _).mp (List.get_mem _ _)
    have hq : Function.Injective Y.q := fun _ _ h => Y.order.injective (congrArg (cycleOffset o) h)
    have hInj := (List.nodup_iff_injective_get.mp (F.boundaryList_nodup T)).comp hq
    have hUse := face_uses_edge_of_two_feet T F e (hInj.ne (by decide : (0 : Fin 4) ≠ 2))
      (hFoot 0) (hFoot 2) h₀ h₂
    refine ⟨S', N, hR, hN, hS, A, F, e, hUse, ?_⟩
    rcases hObs with ⟨⟨R⟩⟩ | hE
    · obtain ⟨W, _, _, _, h₁, h₂⟩ :=
        exists_sameSegment_tripod_from_cyclic_cross Y A hY e rev hGet hI h₀ h₁ h₂ h₃ R
      exact Or.inl ⟨rev, o, _, W, hGet, hI, hFoot 3, h₁, h₂⟩
    · exact Or.inr ⟨rev, o, Y, hGet, hI, hY, h₀, h₁, h₂, h₃, hE⟩

end Paper2.ExtNT2016
