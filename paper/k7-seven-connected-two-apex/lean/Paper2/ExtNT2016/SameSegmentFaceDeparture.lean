module

public import Paper2.ExtNT2016.SameSegmentDepartureCore
public import Paper2.ExtNT2016.AdjacentIntervalOrientation

/-! A same-face exit gives either a weakly free cross or the connected
interior needed for the adjacent exception. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- A departure path from a sheltered rank to another vertex on the
same face is either part of a weakly free cross, or part of the adjacent
pattern with three distinct exterior contacts. -/
theorem SameSegmentTripod.same_face_departure {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) {F : LadderFace} (A : FaceAllocation S)
    (o j t : Fin (F.boundaryList S).length)
    (hGet : ∀ k ≤ (directedPath S (e, rev)).length,
      (F.boundaryList S).get (cycleAdvance o k) = (directedPath S (e, rev)).getVert k)
    (hInterval : ∀ q, (F.boundaryList S).get q ∈ segmentVerts S e ↔
      cycleOffset o q ≤ (directedPath S (e, rev)).length)
    (hlen : (directedPath S (e, rev)).length < (F.boundaryList S).length)
    (hjOff : (F.boundaryList S).get j ∉ segmentVerts S e) (ht : (F.boundaryList S).get t = d)
    (htj : t ≠ j)
    {k : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.shelters k.val)
    (Q : OffLadderPath S ((directedPath S (e, rev)).getVert k.val) ((F.boundaryList S).get j))
    (hPQ : Disjoint {w | w ∈ T.first.walk.support} {w | w ∈ Q.walk.support})
    (hLQ : Disjoint {w | w ∈ T.link.walk.support ∨ w ∈ T.leg.support} {w | w ∈ Q.walk.support})
    (hPpatch : {w | w ∈ T.first.walk.support} ⊆ A.patchVerts F)
    (hQpatch : {w | w ∈ Q.walk.support} ⊆ A.patchVerts F) :
    (∃ Y : SameSegmentCyclicCross S F o, Y.inPatch A ∧ Y.WeaklyFree) ∨
      ∃ (X : SameSegmentCyclicCross S F o) (f : LadderEdge) (C : LadderComponent S) (D : Set V),
        X.inPatch A ∧ X.foot 0 ∈ segmentVerts S e ∧ X.foot 1 ∈ segmentVerts S e ∧
        X.foot 2 ∈ segmentVerts S e ∧ X.foot 3 ∉ segmentVerts S e ∧
        f ≠ e ∧ (F.boundaryList S).get t ∈ segmentVerts S f ∧
        ((X.foot 0 ∈ segmentVerts S f ∧ cycleOffset o t < cycleOffset o (X.q 3)) ∨
          (X.foot 2 ∈ segmentVerts S f ∧ cycleOffset o (X.q 3) < cycleOffset o t)) ∧
        A.componentFace C = F ∧ (G.induce D).Connected ∧ D ⊆ componentVerts C ∧
        Disjoint D {z | z ∈ X.second.walk.support} ∧
        (∃ y ∈ D, G.Adj (X.foot 0) y) ∧ (∃ y ∈ D, G.Adj (X.foot 2) y) ∧
        ∃ y ∈ D, G.Adj ((F.boundaryList S).get t) y := by
  have hj : (directedPath S (e, rev)).length < cycleOffset o j :=
    lt_of_not_ge fun h => hjOff ((hInterval j).mpr h)
  obtain ⟨X, hq₀, hq₁, hq₂, hq₃, hP, hQ⟩ := T.exists_cyclic_cross_of_departure o j hGet hlen hj hk Q hPQ
  have hXpatch : X.inPatch A := by
    constructor
    · rw [hP]
      exact hPpatch
    · rw [hQ]
      exact hQpatch
  have hf₀ : X.foot 0 = (directedPath S (e, rev)).getVert T.left.val := by
    change (F.boundaryList S).get (X.q 0) = _
    rw [hq₀]
    exact hGet _ (Nat.le_of_lt_succ T.left.isLt)
  have hf₁ : X.foot 1 = (directedPath S (e, rev)).getVert k.val := by
    change (F.boundaryList S).get (X.q 1) = _
    rw [hq₁]
    exact hGet _ (Nat.le_of_lt_succ k.isLt)
  have hf₂ : X.foot 2 = (directedPath S (e, rev)).getVert T.right.val := by
    change (F.boundaryList S).get (X.q 2) = _
    rw [hq₂]
    exact hGet _ (Nat.le_of_lt_succ T.right.isLt)
  have hf₃ : X.foot 3 = (F.boundaryList S).get j := congrArg (F.boundaryList S).get hq₃
  have h₀ : X.foot 0 ∈ segmentVerts S e := hf₀.symm ▸ directedPath_getVert_mem_segment S (e, rev) _
  have h₁ : X.foot 1 ∈ segmentVerts S e := hf₁.symm ▸ directedPath_getVert_mem_segment S (e, rev) _
  have h₂ : X.foot 2 ∈ segmentVerts S e := hf₂.symm ▸ directedPath_getVert_mem_segment S (e, rev) _
  have h₃ : X.foot 3 ∉ segmentVerts S e := hf₃.symm ▸ hjOff
  have htOff : (F.boundaryList S).get t ∉ segmentVerts S e := ht.symm ▸ T.outside_foot
  have hxt : t ≠ X.q 3 := hq₃.symm ▸ htj
  obtain ⟨W, hW, hWO, hWmeet, hWL⟩ := T.leg_departure_path
  let R := W.copy rfl ht.symm
  have hR : R.IsPath := (Walk.isPath_copy W rfl ht.symm).mpr hW
  have hRW : R.support = W.support := Walk.support_copy _ _ _
  have hRO (z : V) (hz : z ∈ R.support) (hzt : z ≠ (F.boundaryList S).get t) : z ∉ S.carrier.verts :=
    hWO z (hRW ▸ hz) (hzt ∘ fun he => he.trans ht.symm)
  have hMeet (z : V) (hz : z ∈ R.support) (hzP : z ∈ X.first.walk.support) : z = T.link.start :=
    hWmeet z (hRW ▸ hz) (hP ▸ hzP)
  have hx₀ : T.link.start ≠ X.foot 0 := by rw [hf₀]; exact T.link.on_first.2.1
  have hx₂ : T.link.start ≠ X.foot 2 := by rw [hf₂]; exact T.link.on_first.2.2
  have hx : T.link.start ∈ walkInterior X.first.walk := ⟨hP.symm ▸ T.link.on_first.1, hx₀, hx₂⟩
  have hRQ : Disjoint {z | z ∈ R.support} {z | z ∈ X.second.walk.support} := by
    rw [hQ]
    exact hLQ.mono_left (fun z hz => hWL z (hRW ▸ hz))
  obtain ⟨C, D, hFace, hConn, hDC, hDQ, hDa, hDc, hDt, hRP⟩ :=
    sameSegment_departure_core X A hXpatch hx R hR hRO hRQ
  rcases sameSegment_face_departure_splice X A hXpatch e rev hGet hInterval h₂ h₃ t htOff hxt hx
      R hR hRO hRP hMeet hRQ with hweak | ⟨f, hfe, hOn, hside⟩
  · exact Or.inl hweak
  · exact Or.inr ⟨X, f, C, D, hXpatch, h₀, h₁, h₂, h₃, hfe, hOn, hside, hFace, hConn, hDC, hDQ, hDa, hDc, hDt⟩

end Paper2.ExtNT2016
