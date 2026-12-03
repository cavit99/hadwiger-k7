module

public import Paper2.ExtNT2016.SameSegmentShelter

/-! The cyclic order for a tripod departure that returns to the same face. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

def SameSegmentCyclicCross.copyOffLadderPath {a b a' b' : V} (P : OffLadderPath S a b)
    (ha : a = a') (hb : b = b') : OffLadderPath S a' b' := ha ▸ hb ▸ P

theorem SameSegmentCyclicCross.copyOffLadderPath_support {a b a' b' : V} (P : OffLadderPath S a b)
    (ha : a = a') (hb : b = b') :
    (copyOffLadderPath P ha hb).walk.support = P.walk.support := by
  cases ha
  cases hb
  rfl

/-- The fixed leg contains no ladder vertex except its end. -/
theorem SameSegmentTripod.leg_off_carrier {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) {z : V} (hz : z ∈ T.leg.support) (hzd : z ≠ d) :
    z ∉ S.carrier.verts := by
  classical
  have hQ : z ∈ T.second.walk.support :=
    T.second.walk.support_dropUntil_subset_support T.link_finish_mem_second hz
  apply T.second.internal_off z hQ _ hzd
  intro h
  have hr := T.shelterCore_meets_leg (Or.inr (Or.inl (show z ∈ T.secondPrefix.support by
    rw [h]; exact T.secondPrefix.start_mem_support))) hz
  rcases T.link.on_second with hᵢ | he
  · exact hᵢ.2.1 (hr.symm.trans h)
  · exact hzd (hr.trans he)

/-- The old link followed by the leg is a path to the outward foot.
It meets the outer path only at the link's initial vertex. -/
theorem SameSegmentTripod.leg_departure_path {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) :
    ∃ P : G.Walk T.link.start d, P.IsPath ∧
      (∀ z ∈ P.support, z ≠ d → z ∉ S.carrier.verts) ∧
      (∀ z ∈ P.support, z ∈ T.first.walk.support → z = T.link.start) ∧
      (∀ z ∈ P.support, z ∈ T.link.walk.support ∨ z ∈ T.leg.support) := by
  classical
  let L := T.leg
  have hL : L.IsPath := T.second.isPath.dropUntil T.link_finish_mem_second
  have hLQ {z : V} (hz : z ∈ L.support) : z ∈ T.second.walk.support :=
    T.second.walk.support_dropUntil_subset_support T.link_finish_mem_second hz
  let P := T.link.walk.append L
  have hP : P.IsPath := by
    apply (Walk.isPath_append _ _).mpr
    refine ⟨T.link.isPath, hL.tail, fun z hz hzL => ?_⟩
    have he := T.link.second_contact z hz (hLQ (List.mem_of_mem_tail hzL))
    have hnd := hL.support_nodup
    rw [← L.cons_tail_support, List.nodup_cons] at hnd
    exact hnd.1 (he ▸ hzL)
  refine ⟨P, hP, ?_, ?_, fun z hz => (Walk.mem_support_append_iff _ _).mp hz⟩
  · intro z hz hzd
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · by_cases he : z = T.link.finish
      · exact T.leg_off_carrier (by rw [he]; exact L.start_mem_support) hzd
      · exact T.link.avoids_carrier z h he
    · exact T.leg_off_carrier h hzd
  · intro z hz hzP
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · exact T.link.first_contact z h hzP
    · exact (Set.disjoint_left.mp T.disjoint hzP (hLQ h)).elim

/-- The old outer path and an escape from a strictly sheltered
segment position to the same face form a cyclic cross. -/
theorem SameSegmentTripod.exists_cyclic_cross_of_departure
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d)
    {F : LadderFace} (o j : Fin (F.boundaryList S).length)
    (hGet : ∀ k ≤ (directedPath S (e, rev)).length,
      (F.boundaryList S).get (cycleAdvance o k) = (directedPath S (e, rev)).getVert k)
    (hlen : (directedPath S (e, rev)).length < (F.boundaryList S).length)
    (hj : (directedPath S (e, rev)).length < cycleOffset o j)
    {k : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.shelters k.val)
    (Q : OffLadderPath S ((directedPath S (e, rev)).getVert k.val) ((F.boundaryList S).get j))
    (hPQ : Disjoint {w | w ∈ T.first.walk.support} {w | w ∈ Q.walk.support}) :
    ∃ X : SameSegmentCyclicCross S F o,
      X.q 0 = cycleAdvance o T.left.val ∧ X.q 1 = cycleAdvance o k.val ∧
      X.q 2 = cycleAdvance o T.right.val ∧ X.q 3 = j ∧
      X.first.walk.support = T.first.walk.support ∧ X.second.walk.support = Q.walk.support := by
  let q : Fin 4 → Fin (F.boundaryList S).length :=
    ![cycleAdvance o T.left.val, cycleAdvance o k.val, cycleAdvance o T.right.val, j]
  have hleft : T.left.val ≤ (directedPath S (e, rev)).length := Nat.le_of_lt_succ T.left.isLt
  have hmid : k.val ≤ (directedPath S (e, rev)).length := Nat.le_of_lt_succ k.isLt
  have hright : T.right.val ≤ (directedPath S (e, rev)).length := Nat.le_of_lt_succ T.right.isLt
  have hq : StrictMono (fun i => cycleOffset o (q i)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · change cycleOffset o (cycleAdvance o T.left.val) < cycleOffset o (cycleAdvance o k.val)
      rw [cycleOffset_advance o (hleft.trans_lt hlen), cycleOffset_advance o (hmid.trans_lt hlen)]
      exact hk.1
    · change cycleOffset o (cycleAdvance o k.val) < cycleOffset o (cycleAdvance o T.right.val)
      rw [cycleOffset_advance o (hmid.trans_lt hlen), cycleOffset_advance o (hright.trans_lt hlen)]
      exact hk.2
    · change cycleOffset o (cycleAdvance o T.right.val) < cycleOffset o j
      rw [cycleOffset_advance o (hright.trans_lt hlen)]
      exact hright.trans_lt hj
  let P' := SameSegmentCyclicCross.copyOffLadderPath T.first (hGet _ hleft).symm (hGet _ hright).symm
  let Q' := SameSegmentCyclicCross.copyOffLadderPath Q (hGet _ hmid).symm rfl
  have hP' : P'.walk.support = T.first.walk.support := SameSegmentCyclicCross.copyOffLadderPath_support _ _ _
  have hQ' : Q'.walk.support = Q.walk.support := SameSegmentCyclicCross.copyOffLadderPath_support _ _ _
  have hD : Disjoint {w | w ∈ P'.walk.support} {w | w ∈ Q'.walk.support} := by
    rw [hP', hQ']
    exact hPQ
  exact ⟨⟨q, hq, P', Q', hD⟩, rfl, rfl, rfl, rfl, hP', hQ'⟩

/-- Splicing the outer path toward the old leg end produces a weakly
free cross, unless the corresponding extreme and the leg end share
another segment. This step only uses disjoint paths in the face. -/
theorem sameSegment_face_departure_splice {F : LadderFace} {o : Fin (F.boundaryList S).length}
    (X : SameSegmentCyclicCross S F o) (A : FaceAllocation S) (hPatch : X.inPatch A)
    (e : LadderEdge) (rev : Bool)
    (hGet : ∀ k ≤ (directedPath S (e, rev)).length,
      (F.boundaryList S).get (cycleAdvance o k) = (directedPath S (e, rev)).getVert k)
    (hInterval : ∀ q, (F.boundaryList S).get q ∈ segmentVerts S e ↔
      cycleOffset o q ≤ (directedPath S (e, rev)).length)
    (hc : X.foot 2 ∈ segmentVerts S e) (hyOff : X.foot 3 ∉ segmentVerts S e)
    (j : Fin (F.boundaryList S).length) (hjOff : (F.boundaryList S).get j ∉ segmentVerts S e)
    (hjy : j ≠ X.q 3) {x : V} (hx : x ∈ walkInterior X.first.walk)
    (R : G.Walk x ((F.boundaryList S).get j)) (hR : R.IsPath)
    (hRO : ∀ z ∈ R.support, z ≠ (F.boundaryList S).get j → z ∉ S.carrier.verts)
    (hRP : {z | z ∈ R.support} ⊆ A.patchVerts F)
    (hMeet : ∀ z ∈ R.support, z ∈ X.first.walk.support → z = x)
    (hRQ : Disjoint {z | z ∈ R.support} {z | z ∈ X.second.walk.support}) :
    (∃ Y : SameSegmentCyclicCross S F o, Y.inPatch A ∧ Y.WeaklyFree) ∨
      ∃ f : LadderEdge, f ≠ e ∧ (F.boundaryList S).get j ∈ segmentVerts S f ∧
        ((X.foot 0 ∈ segmentVerts S f ∧ cycleOffset o j < cycleOffset o (X.q 3)) ∨
          (X.foot 2 ∈ segmentVerts S f ∧ cycleOffset o (X.q 3) < cycleOffset o j)) := by
  classical
  let c (i : Fin 4) := cycleOffset o (X.q i)
  let p := directedPath S (e, rev)
  have h01 : c 0 < c 1 := X.order (show (0 : Fin 4) < 1 by decide)
  have h12 : c 1 < c 2 := X.order (show (1 : Fin 4) < 2 by decide)
  have h23 : c 2 < c 3 := X.order (show (2 : Fin 4) < 3 by decide)
  have h₂ : c 2 ≤ p.length := (hInterval (X.q 2)).mp hc
  have hjp : p.length < cycleOffset o j := lt_of_not_ge fun h => hjOff ((hInterval j).mpr h)
  have h₁ : c 1 < p.length := h12.trans_le h₂
  have hbI : X.foot 1 ∈ S.interior e := by
    have h := hGet (c 1) h₁.le
    rw [show cycleAdvance o (c 1) = X.q 1 from cycleAdvance_offset _ _] at h
    have h' : X.foot 1 = p.getVert (c 1) := h
    exact h'.symm ▸ segment_middle_interior S e rev ((Nat.zero_le (c 0)).trans_lt h01) h₁
  have hQweak (f : LadderEdge) : ¬ (X.foot 1 ∈ segmentVerts S f ∧ X.foot 3 ∈ segmentVerts S f) := by
    rintro ⟨hb, hy⟩
    by_cases he : e = f
    · exact hyOff (he.symm ▸ hy)
    · exact (end_of_common_segments S he hbI.1 hb).elim hbI.2.1 hbI.2.2
  have hjS : (F.boundaryList S).get j ∈ S.carrier.verts :=
    F.boundary_subset S ((F.mem_boundaryList S _).mp (List.get_mem _ j))
  have hjy' : cycleOffset o j ≠ c 3 := by
    intro he
    exact hjy ((cycleAdvance_offset o j).symm.trans
      ((congrArg (cycleAdvance o) he).trans (cycleAdvance_offset o (X.q 3))))
  rcases lt_or_gt_of_ne hjy' with hjy | hyj
  · by_cases hweak : ∀ f, ¬ (X.foot 0 ∈ segmentVerts S f ∧ (F.boundaryList S).get j ∈ segmentVerts S f)
    · obtain ⟨P, hP⟩ := splice_initial_path X.first hx hjS R hR hRO hMeet
      let q : Fin 4 → Fin (F.boundaryList S).length := ![X.q 0, X.q 1, j, X.q 3]
      have hq : StrictMono fun i => cycleOffset o (q i) := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i
        · exact h01
        · exact h₁.trans hjp
        · exact hjy
      have hPQ : Disjoint ({z | z ∈ X.first.walk.support} ∪ {z | z ∈ R.support})
          {z | z ∈ X.second.walk.support} := disjoint_union_left.mpr ⟨X.disjoint, hRQ⟩
      let Y : SameSegmentCyclicCross S F o := ⟨q, hq, P, X.second, hPQ.mono_left hP⟩
      exact Or.inl ⟨Y, ⟨hP.trans (union_subset hPatch.1 hRP), hPatch.2⟩, hweak, hQweak⟩
    · push Not at hweak
      obtain ⟨f, ha, hd⟩ := hweak
      exact Or.inr ⟨f, fun he => hjOff (he ▸ hd), hd, Or.inl ⟨ha, hjy⟩⟩
  · by_cases hweak : ∀ f, ¬ (X.foot 2 ∈ segmentVerts S f ∧ (F.boundaryList S).get j ∈ segmentVerts S f)
    · let P := SameSegmentCyclicCross.reversePath X.first
      have he : {z | z ∈ P.walk.support} = {z | z ∈ X.first.walk.support} :=
        SameSegmentCyclicCross.reversePath_support X.first
      have hx' : x ∈ walkInterior P.walk :=
        ⟨show x ∈ ({z | z ∈ P.walk.support} : Set V) from he.symm ▸ hx.1, hx.2.2, hx.2.1⟩
      obtain ⟨T, hT⟩ := splice_initial_path P hx' hjS R hR hRO
        (fun z hz hzP => hMeet z hz (show z ∈ ({z | z ∈ X.first.walk.support} : Set V) from he ▸ hzP))
      rw [he] at hT
      let q : Fin 4 → Fin (F.boundaryList S).length := ![X.q 1, X.q 2, X.q 3, j]
      have hq : StrictMono fun i => cycleOffset o (q i) := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i
        · exact h12
        · exact h23
        · exact hyj
      have hPQ : Disjoint ({z | z ∈ X.first.walk.support} ∪ {z | z ∈ R.support})
          {z | z ∈ X.second.walk.support} := disjoint_union_left.mpr ⟨X.disjoint, hRQ⟩
      let Y : SameSegmentCyclicCross S F o := ⟨q, hq, X.second, T, (hPQ.mono_left hT).symm⟩
      exact Or.inl ⟨Y, ⟨hPatch.2, hT.trans (union_subset hPatch.1 hRP)⟩, hQweak, hweak⟩
    · push Not at hweak
      obtain ⟨f, hc, hd⟩ := hweak
      exact Or.inr ⟨f, fun he => hjOff (he ▸ hd), hd, Or.inr ⟨hc, hyj⟩⟩

end Paper2.ExtNT2016
