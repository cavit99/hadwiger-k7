module

public import Paper2.ExtNT2016.SameSegmentFaceExit

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- Either orientation of the old outer path can supply an alternate
approach to the fixed leg, through the old link. -/
theorem SameSegmentTripod.exists_alternate_inner_path {e : LadderEdge} {rev : Bool} {d a c : V}
    (T : SameSegmentTripod S e rev d) (P : OffLadderPath S a c)
    (ha : a ∈ segmentVerts S e)
    (hPs : {w | w ∈ P.walk.support} = {w | w ∈ T.first.walk.support})
    (hx : T.link.start ∈ walkInterior P.walk) :
    ∃ Q : OffLadderPath S a d, ∃ A : G.Walk a T.link.finish,
      A.append T.leg = Q.walk ∧ (T.link.finish ∈ walkInterior Q.walk ∨ T.link.finish = d) ∧
      {w | w ∈ Q.walk.support} ⊆
        {w | w ∈ T.first.walk.support ∨ w ∈ T.link.walk.support ∨ w ∈ T.leg.support} := by
  classical
  let I := P.walk.takeUntil T.link.start hx.1
  let A := I.append T.link.walk
  let L := T.leg
  let W := A.append L
  have hI : I.IsPath := P.isPath.takeUntil hx.1
  have hIP (w : V) (hw : w ∈ I.support) : w ∈ P.walk.support := P.walk.support_takeUntil_subset_support hx.1 hw
  have hOld (w : V) (hw : w ∈ I.support) : w ∈ T.first.walk.support :=
    (Set.ext_iff.mp hPs w).mp (hIP w hw)
  have hcI : c ∉ I.support := Walk.endpoint_notMem_support_takeUntil P.isPath hx.1 hx.2.2.symm
  have hL : L.IsPath := T.second.isPath.dropUntil T.link_finish_mem_second
  have hLQ (w : V) (hw : w ∈ L.support) : w ∈ T.second.walk.support :=
    T.second.walk.support_dropUntil_subset_support T.link_finish_mem_second hw
  have hA : A.IsPath := by
    apply (Walk.isPath_append _ _).mpr
    refine ⟨hI, T.link.isPath.tail, fun w hwI hwLink => ?_⟩
    have he := T.link.first_contact w (List.mem_of_mem_tail hwLink) (hOld w hwI)
    have hN := T.link.isPath.support_nodup
    rw [← T.link.walk.cons_tail_support, List.nodup_cons] at hN
    exact hN.1 (he ▸ hwLink)
  have hW : W.IsPath := by
    apply (Walk.isPath_append _ _).mpr
    refine ⟨hA, hL.tail, fun w hw hwL => ?_⟩
    rcases (Walk.mem_support_append_iff I T.link.walk).mp hw with hwI | hwLink
    · exact Set.disjoint_left.mp T.disjoint (hOld w hwI) (hLQ w (List.mem_of_mem_tail hwL))
    · have he := T.link.second_contact w hwLink (hLQ w (List.mem_of_mem_tail hwL))
      have hN := hL.support_nodup
      rw [← L.cons_tail_support, List.nodup_cons] at hN
      exact hN.1 (he ▸ hwL)
  have had : a ≠ d := fun h => T.outside_foot (h ▸ ha)
  have hOff (w : V) (hw : w ∈ W.support) (hwa : w ≠ a) (hwd : w ≠ d) : w ∉ S.carrier.verts := by
    rcases (Walk.mem_support_append_iff A L).mp hw with hwA | hwL
    · rcases (Walk.mem_support_append_iff I T.link.walk).mp hwA with hwI | hwLink
      · exact P.internal_off w (hIP w hwI) hwa (fun he => hcI (he ▸ hwI))
      · by_cases he : w = T.link.finish
        · exact T.leg_off_carrier (by rw [he]; exact L.start_mem_support) hwd
        · exact T.link.avoids_carrier w hwLink he
    · exact T.leg_off_carrier hwL hwd
  have hLong : 1 < W.length := by
    change 1 < ((I.append T.link.walk).append L).length
    rw [Walk.length_append, Walk.length_append]
    have hIpos : 0 < I.length := Walk.not_nil_iff_lt_length.mp (fun hn => hx.2.1 hn.eq.symm)
    have hJpos : 0 < T.link.walk.length := Walk.not_nil_iff_lt_length.mp T.link.nontrivial
    omega
  let Q : OffLadderPath S a d :=
    ⟨W, hW, P.start_mem, T.second.end_mem, fun hn => had hn.eq, hOff, fun he => (hLong.ne' he).elim⟩
  refine ⟨Q, A, rfl, ?_, ?_⟩
  · by_cases hr : T.link.finish = d
    · exact Or.inr hr
    · have hra : T.link.finish ≠ a := fun he => T.leg_off_carrier L.start_mem_support hr (he.symm ▸ P.start_mem)
      exact Or.inl ⟨(Walk.mem_support_append_iff A L).mpr (Or.inl A.end_mem_support), hra, hr⟩
  · intro w hw
    rcases (Walk.mem_support_append_iff A L).mp hw with hwA | hwL
    · rcases (Walk.mem_support_append_iff I T.link.walk).mp hwA with hwI | hwLink
      · exact Or.inl (hOld w hwI)
      · exact Or.inr (Or.inl hwLink)
    · exact Or.inr (Or.inr hwL)

end Paper2.ExtNT2016
