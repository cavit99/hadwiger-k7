module

public import Paper2.ExtNT2016.SameSegmentSplice
public import Paper2.ExtNT2016.AdjacentFreeCross

/-! The order of the same-segment feet is read from the actual face,
including when the segment straddles the list seam. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {F : LadderFace}

private theorem rotate_allocated_cross (X : LadderCross S F) (A : FaceAllocation S)
    (hP : {x | x ∈ X.first.walk.support} ⊆ A.patchVerts F)
    (hQ : {x | x ∈ X.second.walk.support} ⊆ A.patchVerts F)
    (o : Fin (F.boundaryList S).length) (k : Fin 4)
    (hk : StrictMono fun i => cycleOffset o (X.q (i + k))) :
    ∃ Y : SameSegmentCyclicCross S F o, Y.q = (fun i => X.q (i + k)) ∧ Y.inPatch A := by
  let P := SameSegmentCyclicCross.reversePath X.first
  let Q := SameSegmentCyclicCross.reversePath X.second
  have hp : {x | x ∈ P.walk.support} = {x | x ∈ X.first.walk.support} :=
    SameSegmentCyclicCross.reversePath_support X.first
  have hq : {x | x ∈ Q.walk.support} = {x | x ∈ X.second.walk.support} :=
    SameSegmentCyclicCross.reversePath_support X.second
  fin_cases k
  · exact ⟨⟨_, hk, X.first, X.second, X.disjoint⟩, rfl, hP, hQ⟩
  · exact ⟨⟨_, hk, X.second, P, hp.symm ▸ X.disjoint.symm⟩, rfl, hQ, hp.symm ▸ hP⟩
  · exact ⟨⟨_, hk, P, Q, hp.symm ▸ hq.symm ▸ X.disjoint⟩, rfl, hp.symm ▸ hP, hq.symm ▸ hQ⟩
  · exact ⟨⟨_, hk, Q, X.first, hq.symm ▸ X.disjoint.symm⟩, rfl, hq.symm ▸ hQ, hP⟩

/-- An allocated weakly free cyclic cross can be sorted in the
original boundary list while preserving both patch paths. -/
theorem SameSegmentCyclicCross.exists_ladderCross {o : Fin (F.boundaryList S).length}
    (X : SameSegmentCyclicCross S F o) (A : FaceAllocation S) (hPatch : X.inPatch A)
    (hweak : X.WeaklyFree) :
    ∃ Y : LadderCross S F, (∀ z ∈ Y.first.walk.support, z ∈ A.patchVerts F) ∧
      (∀ z ∈ Y.second.walk.support, z ∈ A.patchVerts F) ∧
      (∀ e, ¬ ((F.boundaryList S).get (Y.q 0) ∈ segmentVerts S e ∧
        (F.boundaryList S).get (Y.q 2) ∈ segmentVerts S e)) ∧
      (∀ e, ¬ ((F.boundaryList S).get (Y.q 1) ∈ segmentVerts S e ∧
        (F.boundaryList S).get (Y.q 3) ∈ segmentVerts S e)) := by
  obtain ⟨k, hk⟩ := exists_rotate_to_increasing o X.q X.order
  let P := SameSegmentCyclicCross.reversePath X.first
  let Q := SameSegmentCyclicCross.reversePath X.second
  have hp : {x | x ∈ P.walk.support} = {x | x ∈ X.first.walk.support} :=
    SameSegmentCyclicCross.reversePath_support X.first
  have hq : {x | x ∈ Q.walk.support} = {x | x ∈ X.second.walk.support} :=
    SameSegmentCyclicCross.reversePath_support X.second
  have hP : ∀ z ∈ P.walk.support, z ∈ A.patchVerts F := fun _ hz => hPatch.1 (hp ▸ hz)
  have hQ : ∀ z ∈ Q.walk.support, z ∈ A.patchVerts F := fun _ hz => hPatch.2 (hq ▸ hz)
  fin_cases k
  · exact ⟨⟨_, hk, X.first, X.second, X.disjoint⟩, fun _ h => hPatch.1 h,
      fun _ h => hPatch.2 h, hweak.1, hweak.2⟩
  · exact ⟨⟨_, hk, X.second, P, hp.symm ▸ X.disjoint.symm⟩,
      fun _ h => hPatch.2 h, hP, hweak.2, fun e h => hweak.1 e h.symm⟩
  · exact ⟨⟨_, hk, P, Q, hp.symm ▸ hq.symm ▸ X.disjoint⟩,
      hP, hQ, fun e h => hweak.1 e h.symm, fun e h => hweak.2 e h.symm⟩
  · exact ⟨⟨_, hk, Q, X.first, hq.symm ▸ X.disjoint.symm⟩,
      hQ, fun _ h => hPatch.1 h, fun e h => hweak.2 e h.symm, hweak.1⟩

/-- An allocated cross with an opposite pair on one segment can be
put in the cyclic order starting at that segment. After the rigid
escape when necessary, exactly the first three feet lie there. -/
theorem exists_sameSegment_three_feet (X : LadderCross S F) (A : FaceAllocation S)
    (hP : {x | x ∈ X.first.walk.support} ⊆ A.patchVerts F)
    (hQ : {x | x ∈ X.second.walk.support} ⊆ A.patchVerts F)
    (e : LadderEdge)
    (hbad : (((F.boundaryList S).get (X.q 0) ∈ segmentVerts S e) ∧
      ((F.boundaryList S).get (X.q 2) ∈ segmentVerts S e)) ∨
      (((F.boundaryList S).get (X.q 1) ∈ segmentVerts S e) ∧
      ((F.boundaryList S).get (X.q 3) ∈ segmentVerts S e)))
    (hr : ∀ C : LadderComponent S, RigidFeet S (componentAttachments S C))
    (hchord : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S {u, v}) :
    ∃ (rev : Bool) (o : Fin (F.boundaryList S).length) (Y : SameSegmentCyclicCross S F o),
      let p := directedPath S (e, rev)
      (∀ j ≤ p.length, (F.boundaryList S).get (cycleAdvance o j) = p.getVert j) ∧
      (∀ j, (F.boundaryList S).get j ∈ segmentVerts S e ↔ cycleOffset o j ≤ p.length) ∧
      Y.inPatch A ∧ Y.foot 0 ∈ segmentVerts S e ∧ Y.foot 1 ∈ segmentVerts S e ∧
        Y.foot 2 ∈ segmentVerts S e ∧ Y.foot 3 ∉ segmentVerts S e := by
  classical
  let foot (i : Fin 4) := (F.boundaryList S).get (X.q i)
  have hi : Function.Injective foot :=
    (List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)).comp X.order.injective
  have hF (i : Fin 4) : foot i ∈ F.boundary S :=
    (F.mem_boundaryList S _).mp (List.get_mem _ _)
  have he : F.uses e := by
    rcases hbad with ⟨h₀, h₂⟩ | ⟨h₁, h₃⟩
    · exact face_uses_edge_of_two_feet S F e (hi.ne (by decide : (0 : Fin 4) ≠ 2))
        (hF 0) (hF 2) h₀ h₂
    · exact face_uses_edge_of_two_feet S F e (hi.ne (by decide : (1 : Fin 4) ≠ 3))
        (hF 1) (hF 3) h₁ h₃
  obtain ⟨rev, o, _, hGet, hInterval⟩ := exists_face_segment_interval S F e he
  obtain ⟨k, hk⟩ := exists_rotate_to_cycleOffset_increasing o X.q X.order
  obtain ⟨Y, hY, hPatch⟩ := rotate_allocated_cross X A hP hQ o k hk
  have pair : (Y.foot 0 ∈ segmentVerts S e ∧ Y.foot 2 ∈ segmentVerts S e) ∨
      (Y.foot 1 ∈ segmentVerts S e ∧ Y.foot 3 ∈ segmentVerts S e) := by
    simp only [SameSegmentCyclicCross.foot, hY]
    fin_cases k
    · exact hbad
    · exact hbad.elim (fun h => Or.inr h.symm) Or.inl
    · exact hbad.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    · exact hbad.elim Or.inr (fun h => Or.inl h.symm)
  have down {i j : Fin 4} (hij : i ≤ j) (h : Y.foot j ∈ segmentVerts S e) :
      Y.foot i ∈ segmentVerts S e := (hInterval (Y.q i)).mpr
    ((Y.order.monotone hij).trans ((hInterval (Y.q j)).mp h))
  have h₂ : Y.foot 2 ∈ segmentVerts S e :=
    pair.elim And.right (fun h => down (by decide) h.2)
  have h₀ : Y.foot 0 ∈ segmentVerts S e := down (by decide) h₂
  have h₁ : Y.foot 1 ∈ segmentVerts S e := down (by decide) h₂
  by_cases h₃ : Y.foot 3 ∈ segmentVerts S e
  · obtain ⟨Y', hY'⟩ := sameSegment_splice_four_feet Y A hPatch e (directedPath S (e, rev)).length
      hInterval (by intro i; fin_cases i <;> assumption) hr (fun _ _ h => hchord h)
    exact ⟨rev, o, Y', hGet, hInterval, hY'⟩
  · exact ⟨rev, o, Y, hGet, hInterval, hPatch, h₀, h₁, h₂, h₃⟩

/-- Starting with an allocated cross and an opposite pair on one
segment, the bridge and the cyclic order give a weakly free cross,
a tripod based on the offending segment, or its adjacent escape. -/
theorem sameSegment_allocated_obstruction (X : LadderCross S F) (A : FaceAllocation S)
    (hP : {x | x ∈ X.first.walk.support} ⊆ A.patchVerts F)
    (hQ : {x | x ∈ X.second.walk.support} ⊆ A.patchVerts F)
    (e : LadderEdge)
    (hbad : (((F.boundaryList S).get (X.q 0) ∈ segmentVerts S e) ∧
      ((F.boundaryList S).get (X.q 2) ∈ segmentVerts S e)) ∨
      (((F.boundaryList S).get (X.q 1) ∈ segmentVerts S e) ∧
      ((F.boundaryList S).get (X.q 3) ∈ segmentVerts S e)))
    (hr : ∀ C : LadderComponent S, RigidFeet S (componentAttachments S C))
    (hchord : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S {u, v}) :
    (∃ (o : Fin (F.boundaryList S).length) (Y : SameSegmentCyclicCross S F o),
      Y.inPatch A ∧ Y.WeaklyFree) ∨
      ∃ (rev : Bool) (o : Fin (F.boundaryList S).length) (Y : SameSegmentCyclicCross S F o),
        let p := directedPath S (e, rev)
        (∀ j ≤ p.length, (F.boundaryList S).get (cycleAdvance o j) = p.getVert j) ∧
        (∀ j, (F.boundaryList S).get j ∈ segmentVerts S e ↔ cycleOffset o j ≤ p.length) ∧
        Y.inPatch A ∧ Y.foot 0 ∈ segmentVerts S e ∧ Y.foot 1 ∈ segmentVerts S e ∧
          Y.foot 2 ∈ segmentVerts S e ∧ Y.foot 3 ∉ segmentVerts S e ∧
          (Nonempty (SameSegmentTripodLink Y.first Y.second) ∨ Nonempty (SameSegmentAdjacentEscape Y A e)) := by
  obtain ⟨rev, o, Y, hGet, hInterval, hPatch, h₀, h₁, h₂, h₃⟩ :=
    exists_sameSegment_three_feet X A hP hQ e hbad hr (fun _ _ h => hchord h)
  rcases sameSegment_splice_three_feet Y A hPatch e rev hGet hInterval h₀ h₁ h₂ h₃
    hr (fun _ _ h => hchord h) with h | h | h
  · exact Or.inr ⟨rev, o, Y, hGet, hInterval, hPatch, h₀, h₁, h₂, h₃, Or.inl h⟩
  · obtain ⟨Z, hZ⟩ := h
    exact Or.inl ⟨o, Z, hZ⟩
  · exact Or.inr ⟨rev, o, Y, hGet, hInterval, hPatch, h₀, h₁, h₂, h₃, Or.inr h⟩

end Paper2.ExtNT2016
