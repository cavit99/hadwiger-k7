module

public import Paper2.ExtNT2016.SameSegmentDisjointEscape
public import Paper2.ExtNT2016.SameSegmentAlternateInner
public import Paper2.ExtNT2016.AdjacentIntervalOrientation

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

private theorem disjoint_from_old_inner_path {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) {D : Set V}
    (hDCore : Disjoint D T.shelterCore) (hDLeg : Disjoint D {w | w ∈ T.leg.support}) :
    Disjoint D {w | w ∈ T.second.walk.support} := by
  classical
  have hEq := T.second.walk.take_spec T.link_finish_mem_second
  change T.secondPrefix.append T.leg = T.second.walk at hEq
  apply Set.disjoint_left.mpr
  intro w hw hwQ
  have hw' : w ∈ (T.secondPrefix.append T.leg).support := by rw [hEq]; exact hwQ
  rcases (Walk.mem_support_append_iff T.secondPrefix T.leg).mp hw' with hP | hL
  · exact Set.disjoint_left.mp hDCore hw (Or.inr (Or.inl hP))
  · exact Set.disjoint_left.mp hDLeg hw hL

private theorem disjoint_from_alternate_inner_path {e : LadderEdge} {rev : Bool} {d a : V}
    (T : SameSegmentTripod S e rev d) {D : Set V}
    (hDCore : Disjoint D T.shelterCore) (hDLeg : Disjoint D {w | w ∈ T.leg.support})
    (Q : OffLadderPath S a d)
    (hQ : {w | w ∈ Q.walk.support} ⊆
        {w | w ∈ T.first.walk.support ∨ w ∈ T.link.walk.support ∨ w ∈ T.leg.support}) :
    Disjoint D {w | w ∈ Q.walk.support} := by
  apply Set.disjoint_left.mpr
  intro w hw hwQ
  rcases hQ hwQ with hP | hJ | hL
  · exact Set.disjoint_left.mp hDCore hw (Or.inl hP)
  · exact Set.disjoint_left.mp hDCore hw (Or.inr (Or.inr hJ))
  · exact Set.disjoint_left.mp hDLeg hw hL

/-- An enclosing departure to the right whose exterior meets the old
leg root extends the sheltered interval and preserves the leg. -/
theorem SameSegmentTripod.reattach_right_of_fixed_leg_core
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d)
    {k j : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.shelters k.val) (hj : T.right < j)
    (P : OffLadderPath S ((directedPath S (e, rev)).getVert k.val)
      ((directedPath S (e, rev)).getVert j.val))
    (D : Set V) (hD : (G.induce D).Connected) (hDO : D ⊆ S.carrier.vertsᶜ)
    (hP : (walkInterior P.walk).Nonempty) (hPD : walkInterior P.walk ⊆ D)
    (hRoot : ∃ a ∈ D, G.Adj T.link.finish a)
    (hDCore : Disjoint D T.shelterCore) (hDLeg : Disjoint D {w | w ∈ T.leg.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.left = k ∧ U.right = j ∧ U.leg.support = T.leg.support := by
  classical
  by_cases hk' : k < T.middle
  · obtain ⟨U, hl, _, hr, _, hL⟩ := exists_sameSegment_fixed_leg_of_connected_core e rev hk'
      (T.right_lt.trans hj) T.outside_foot P T.second T.secondPrefix T.leg
      (T.second.walk.take_spec T.link_finish_mem_second) T.link.on_second D hD hDO hP hPD hRoot
      (disjoint_from_old_inner_path T hDCore hDLeg)
    exact ⟨U, hl, hr, hL⟩
  · let R := SameSegmentCyclicCross.reversePath T.first
    have hEq : {w | w ∈ R.walk.support} = {w | w ∈ T.first.walk.support} :=
      SameSegmentCyclicCross.reversePath_support T.first
    have hx : T.link.start ∈ walkInterior R.walk :=
      ⟨(Set.ext_iff.mp hEq _).mpr T.link.on_first.1, T.link.on_first.2.2, T.link.on_first.2.1⟩
    obtain ⟨Q, A, hAL, hQr, hQS⟩ := T.exists_alternate_inner_path R
      (directedPath_getVert_mem_segment S (e, rev) T.right.val) hEq hx
    obtain ⟨U, hl, _, hr, _, hL⟩ := exists_sameSegment_fixed_leg_of_connected_core e rev
      (show k < T.right from hk.2) hj T.outside_foot P Q A T.leg hAL hQr D hD hDO hP hPD hRoot
      (disjoint_from_alternate_inner_path T hDCore hDLeg Q hQS)
    exact ⟨U, hl, hr, hL⟩

/-- An enclosing departure to the left whose exterior meets the old
leg root extends the sheltered interval and preserves the leg. -/
theorem SameSegmentTripod.reattach_left_of_fixed_leg_core
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d)
    {k j : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.shelters k.val) (hj : j < T.left)
    (P : OffLadderPath S ((directedPath S (e, rev)).getVert j.val)
      ((directedPath S (e, rev)).getVert k.val))
    (D : Set V) (hD : (G.induce D).Connected) (hDO : D ⊆ S.carrier.vertsᶜ)
    (hP : (walkInterior P.walk).Nonempty) (hPD : walkInterior P.walk ⊆ D)
    (hRoot : ∃ a ∈ D, G.Adj T.link.finish a)
    (hDCore : Disjoint D T.shelterCore) (hDLeg : Disjoint D {w | w ∈ T.leg.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.left = j ∧ U.right = k ∧ U.leg.support = T.leg.support := by
  classical
  by_cases hk' : T.middle < k
  · obtain ⟨U, hl, _, hr, _, hL⟩ := exists_sameSegment_fixed_leg_of_connected_core e rev
      (hj.trans T.left_lt) hk' T.outside_foot P T.second T.secondPrefix T.leg
      (T.second.walk.take_spec T.link_finish_mem_second) T.link.on_second D hD hDO hP hPD hRoot
      (disjoint_from_old_inner_path T hDCore hDLeg)
    exact ⟨U, hl, hr, hL⟩
  · obtain ⟨Q, A, hAL, hQr, hQS⟩ := T.exists_alternate_inner_path T.first
      (directedPath_getVert_mem_segment S (e, rev) T.left.val) rfl T.link.on_first
    obtain ⟨U, hl, _, hr, _, hL⟩ := exists_sameSegment_fixed_leg_of_connected_core e rev
      hj (show T.left < k from hk.1) T.outside_foot P Q A T.leg hAL hQr D hD hDO hP hPD hRoot
      (disjoint_from_alternate_inner_path T hDCore hDLeg Q hQS)
    exact ⟨U, hl, hr, hL⟩

/-- If the departing component touches the fixed outward foot and
avoids the entire tripod, the rightward surgery yields a trivial leg. -/
theorem SameSegmentTripod.reattach_right_of_component_away_from_tripod
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d)
    {k j : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.shelters k.val) (hj : T.right < j)
    (P : OffLadderPath S ((directedPath S (e, rev)).getVert k.val)
      ((directedPath S (e, rev)).getVert j.val))
    (C : LadderComponent S) (hP : (walkInterior P.walk).Nonempty)
    (hPC : walkInterior P.walk ⊆ componentVerts C) (hdC : d ∈ componentAttachments S C)
    (hCCore : Disjoint (componentVerts C) T.shelterCore)
    (hCLeg : Disjoint (componentVerts C) {w | w ∈ T.leg.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.left = k ∧ U.right = j ∧ U.leg.Nil := by
  let R := SameSegmentCyclicCross.reversePath T.first
  have hEq : {w | w ∈ R.walk.support} = {w | w ∈ T.first.walk.support} :=
    SameSegmentCyclicCross.reversePath_support T.first
  have hx : T.link.start ∈ walkInterior R.walk :=
    ⟨(Set.ext_iff.mp hEq _).mpr T.link.on_first.1, T.link.on_first.2.2, T.link.on_first.2.1⟩
  obtain ⟨Q, _, _, _, hQS⟩ := T.exists_alternate_inner_path R
    (directedPath_getVert_mem_segment S (e, rev) T.right.val) hEq hx
  exact T.reattach_right_of_disjoint_component hk hj P C hP hPC hdC
    (disjoint_from_old_inner_path T hCCore hCLeg) Q
    (disjoint_from_alternate_inner_path T hCCore hCLeg Q hQS)

/-- The symmetric trivial-leg surgery for a leftward departure. -/
theorem SameSegmentTripod.reattach_left_of_component_away_from_tripod
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d)
    {k j : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.shelters k.val) (hj : j < T.left)
    (P : OffLadderPath S ((directedPath S (e, rev)).getVert j.val)
      ((directedPath S (e, rev)).getVert k.val))
    (C : LadderComponent S) (hP : (walkInterior P.walk).Nonempty)
    (hPC : walkInterior P.walk ⊆ componentVerts C) (hdC : d ∈ componentAttachments S C)
    (hCCore : Disjoint (componentVerts C) T.shelterCore)
    (hCLeg : Disjoint (componentVerts C) {w | w ∈ T.leg.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.left = j ∧ U.right = k ∧ U.leg.Nil := by
  obtain ⟨Q, _, _, _, hQS⟩ := T.exists_alternate_inner_path T.first
    (directedPath_getVert_mem_segment S (e, rev) T.left.val) rfl T.link.on_first
  exact T.reattach_left_of_disjoint_component hk hj P C hP hPC hdC
    (disjoint_from_old_inner_path T hCCore hCLeg) Q
    (disjoint_from_alternate_inner_path T hCCore hCLeg Q hQS)

end Paper2.ExtNT2016
