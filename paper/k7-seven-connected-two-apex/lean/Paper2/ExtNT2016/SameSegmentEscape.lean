module

public import Paper2.ExtNT2016.SameSegmentPatch
public import Paper2.ExtNT2016.SameSegmentOutward
public import Paper2.ExtNT2016.SameSegmentLegExit
public import Paper2.ExtNT2016.SameSegmentReflection
import Paper2.ExtNT2016.AdjacentIntervalOrientation

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- A shortest leg cannot be the destination of the connector
out of its sheltered interval. The connector reaches the old ladder. -/
theorem exists_shelter_ladder_connector [Finite V] (hG : IsKConnected 4 G)
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d)
    (hmin : ∀ U : SameSegmentTripod S e rev d, T.leg.length ≤ U.leg.length) :
    ∃ lo hi, lo < T.middle.val ∧ T.middle.val < hi ∧ hi ≤ (directedPath S (e, rev)).length ∧
      ¬ sameSegmentSheltered T lo ∧ ¬ sameSegmentSheltered T hi ∧
      (∀ j, lo < j → j < hi → sameSegmentSheltered T j) ∧
      let p := directedPath S (e, rev)
      let X := sameSegmentShelterRegion T lo hi
      let K : Set V := {p.getVert lo, p.getVert hi, T.link.finish}
      ∃ x ∈ X \ K, ∃ y ∈ S.carrier.verts \ X, ∃ R : G.Walk x y, R.IsPath ∧
        (∀ z ∈ R.support, z ∉ K) ∧
        (∀ z ∈ R.support, z ≠ x → z ≠ y → z ∉ X ∪ S.carrier.verts) ∧
        ∀ z ∈ R.support, z ∉ T.leg.support := by
  classical
  obtain ⟨lo, hi, hLo, hHi, hLen, hLo', hHi', hBlock, x, hx, y, hy, R, hR, hCut, hInt⟩ :=
    exists_sameSegment_shelter_connector hG T
  let p := directedPath S (e, rev)
  let X := sameSegmentShelterRegion T lo hi
  let K : Set V := {p.getVert lo, p.getVert hi, T.link.finish}
  have hRoot (U : SameSegmentTripod S e rev d) (hL : U.leg.support = T.leg.support) :
      ∀ z ∈ R.support, z ≠ U.link.finish := by
    intro z hz h
    apply hCut z hz
    exact Or.inr (Or.inr (h.trans (T.same_leg_start U hL)))
  have hxLo : x ≠ p.getVert lo := fun h => hCut x R.start_mem_support (Or.inl h)
  have hxHi : x ≠ p.getVert hi := fun h => hCut x R.start_mem_support (Or.inr (Or.inl h))
  have hxRoot : x ≠ T.link.finish := hRoot T rfl x R.start_mem_support
  have hOff : walkInterior R ⊆ S.carrier.vertsᶜ := fun _ ⟨hz, hzx, hzy⟩ h =>
    hInt _ hz hzx hzy (Or.inr (Or.inl h))
  have hCore (U : SameSegmentTripod S e rev d) (hU : U.shelterCore ⊆ X) :
      ∀ z ∈ R.support, z ≠ x → z ∉ U.shelterCore := by
    intro z hz hzx hzU
    by_cases hzy : z = y
    · exact hy.1.2 (hzy ▸ hU hzU)
    · exact hInt z hz hzx hzy (Or.inl (hU hzU))
  have hLeg (U : SameSegmentTripod S e rev d) (hL : U.leg.support = T.leg.support)
      (hxL : x ∉ U.leg.support) :
      ∀ z ∈ R.support, z ≠ y → z ∉ U.leg.support := by
    intro z hz hzy hzL
    by_cases hzx : z = x
    · exact hxL (hzx ▸ hzL)
    · exact hInt z hz hzx hzy (Or.inr (Or.inr (hL ▸ hzL)))
  have hBound (U : SameSegmentTripod S e rev d) (hL : U.leg.support = T.leg.support)
      {j : ℕ} (hj₀ : lo < j) (hj₁ : j < hi) (hSpan : U.shelters j) : U.shelterCore ⊆ X :=
    fun _ hz => Or.inr ⟨U, hL, ⟨j, hj₀, hj₁, hSpan⟩, hz⟩
  have hLegLen (U : SameSegmentTripod S e rev d) (hL : U.leg.support = T.leg.support) :
      U.leg.length = T.leg.length := by
    have h := congrArg List.length hL
    rw [Walk.length_support, Walk.length_support] at h
    omega
  have hData : (∀ z ∈ R.support, z ∉ T.leg.support) := by
    by_cases hxS : x ∈ S.carrier.verts
    · obtain ⟨U, hL, j, hSpan, hj, hj₀, hj₁⟩ :=
        sameSegment_shelter_carrier_location_in_block T hLo' hHi' hBlock hx.1 hxS hxLo hxHi hxRoot
      have hU := hBound U hL hj₀ hj₁ hSpan
      have hxLeg : x ∉ U.leg.support := by
        intro h
        have hp : x ∈ U.second.walk.support :=
          U.second.walk.support_dropUntil_subset_support U.link_finish_mem_second h
        have hab : x ≠ d := by
          intro he
          apply U.outside_foot
          exact (hj.trans he) ▸ directedPath_getVert_mem_segment S (e, rev) j
        by_cases he : x = p.getVert U.middle.val
        · have hxCore : x ∈ U.shelterCore := Or.inr (Or.inl (he.symm ▸ U.secondPrefix.start_mem_support))
          exact hRoot U hL x R.start_mem_support (U.shelterCore_meets_leg hxCore h)
        · exact U.second.internal_off x hp he hab hxS
      intro z hz hzL
      by_cases hzy : z = y
      · have hyL : y ∈ U.leg.support := hL.symm ▸ (hzy ▸ hzL)
        let k : Fin (p.length + 1) := ⟨j, Nat.lt_succ_of_le
          (hSpan.2.le.trans (Nat.le_of_lt_succ U.right.isLt))⟩
        let Q : G.Walk (p.getVert k.val) y := R.copy hj.symm rfl
        have hs : Q.support = R.support := Walk.support_copy _ _ _
        have hQI : Q.IsPath := (Walk.isPath_def _).mpr (hs.symm ▸ hR.support_nodup)
        have hQOff : walkInterior Q ⊆ S.carrier.vertsᶜ :=
          fun w ⟨hm, hw, hwy⟩ => hOff ⟨hs ▸ hm, fun he => hw (he.trans hj.symm), hwy⟩
        obtain ⟨W, hW, _, _⟩ := U.exists_shorter_leg_of_segment_contact hSpan hyL
          (hRoot U hL y R.end_mem_support) Q hQI hQOff
          (fun w hw hn => hCore U hU w (hs ▸ hw) (fun he => hn (he.trans hj.symm)))
          (fun w hw hn => hLeg U hL hxLeg w (hs ▸ hw) hn)
        exact hW.not_ge ((hLegLen U hL).symm ▸ hmin W)
      · exact hLeg U hL hxLeg z hz hzy (hL.symm ▸ hzL)
    · have hx' := hx.1
      rcases hx' with ⟨j, _, _, he⟩ | ⟨U, hL, ⟨j, hj₀, hj₁, hSpan⟩, hxU⟩
      · exact (hxS (he ▸ segment_subset S e (directedPath_getVert_mem_segment S (e, rev) j))).elim
      · have hU := hBound U hL hj₀ hj₁ hSpan
        have hxLeg : x ∉ U.leg.support :=
          fun h => hRoot U hL x R.start_mem_support (U.shelterCore_meets_leg hxU h)
        intro z hz hzL
        by_cases hzy : z = y
        · have hyL : y ∈ U.leg.support := hL.symm ▸ (hzy ▸ hzL)
          have hshort : ∃ W : SameSegmentTripod S e rev d, W.leg.length < U.leg.length := by
            by_cases hP : x ∈ U.secondPrefix.support
            · obtain ⟨W, hW, _, _⟩ := U.exists_shorter_leg_of_inner_contact hP
                (hRoot U hL x R.start_mem_support) hxS hyL (hRoot U hL y R.end_mem_support)
                R hR hOff (hCore U hU) (hLeg U hL hxLeg)
              exact ⟨W, hW⟩
            · have hxO : x ∈ walkInterior U.first.walk ∨ x ∈ U.link.walk.dropLast.support := by
                rcases hxU with h | h | h
                · exact Or.inl ⟨h, fun he => hxS (he.symm ▸ U.first.start_mem),
                    fun he => hxS (he.symm ▸ U.first.end_mem)⟩
                · exact (hP h).elim
                · exact Or.inr (by
                    rw [← U.link.walk.support_dropLast_concat U.link.nontrivial, List.mem_append,
                      List.mem_singleton] at h
                    exact h.resolve_right (hRoot U hL x R.start_mem_support))
              have hRn : ¬ R.Nil := fun he => hxLeg (he.eq.symm ▸ hyL)
              have hPrefix {w : V} (hw : w ∈ R.dropLast.support) : w ∈ R.support ∧ w ≠ y := by
                have he := R.support_dropLast_concat hRn
                exact ⟨he ▸ List.mem_append_left _ hw, fun h =>
                  List.disjoint_of_nodup_append (he.symm ▸ hR.support_nodup) hw (List.mem_singleton.mpr h)⟩
              apply U.shorten_leg_of_outer_contact hxO hyL (hRoot U hL y R.end_mem_support) R
              · intro w hw hS
                obtain ⟨h, hyw⟩ := hPrefix hw
                by_cases he : w = x
                · exact hxS (he ▸ hS)
                · exact hOff ⟨h, he, hyw⟩ hS
              · apply Set.disjoint_left.mpr
                intro w hw hSecond
                obtain ⟨hm, hwy⟩ := hPrefix hw
                have hf := U.second.walk.take_spec U.link_finish_mem_second
                change w ∈ U.second.walk.support at hSecond
                rw [← hf, Walk.mem_support_append_iff] at hSecond
                rcases hSecond with hp | hl
                · by_cases he : w = x
                  · exact hP (he ▸ hp)
                  · exact hCore U hU w hm he (Or.inr (Or.inl hp))
                · exact hLeg U hL hxLeg w hm hwy hl
          obtain ⟨W, hW⟩ := hshort
          exact hW.not_ge ((hLegLen U hL).symm ▸ hmin W)
        · exact hLeg U hL hxLeg z hz hzy (hL.symm ▸ hzL)
  refine ⟨lo, hi, hLo, hHi, hLen, hLo', hHi', hBlock, x, hx, y, ?_, R, hR, hCut, ?_, hData⟩
  · exact ⟨hy.1.1.resolve_right (hData y R.end_mem_support), hy.1.2⟩
  · exact fun z hz hzx hzy h => hInt z hz hzx hzy (h.imp id Or.inl)

/-- An escape beginning in an exterior core cannot end on the
sheltered segment. A reattachment would extend the sheltered interval. -/
theorem shelter_exterior_start_away_from_segment {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) {lo hi : ℕ}
    (hLo : ¬ sameSegmentSheltered T lo) (hHi : ¬ sameSegmentSheltered T hi)
    {x y : V} (hx : x ∈ sameSegmentShelterRegion T lo hi) (hxS : x ∉ S.carrier.verts)
    (hxL : x ≠ T.link.finish) (hy : y ∈ S.carrier.verts \ sameSegmentShelterRegion T lo hi)
    (R : G.Walk x y) (hR : R.IsPath)
    (hInt : walkInterior R ⊆ (sameSegmentShelterRegion T lo hi ∪ S.carrier.verts)ᶜ)
    (hRL : ∀ z ∈ R.support, z ∉ T.leg.support) : y ∉ segmentVerts S e := by
  classical
  let p := directedPath S (e, rev)
  let X := sameSegmentShelterRegion T lo hi
  intro hyE
  have hyP : y ∈ p.support := by
    cases rev
    · exact hyE
    · change y ∈ (S.path e).reverse.support
      rw [Walk.support_reverse, List.mem_reverse]
      exact hyE
  obtain ⟨k, hk, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hyP
  let k' : Fin (p.length + 1) := ⟨k, Nat.lt_succ_of_le hkle⟩
  rcases hx with ⟨j, _, _, hj⟩ | ⟨U, hLeg, ⟨j, hj₀, hj₁, hj⟩, hxU⟩
  · exact hxS (hj ▸ segment_subset S e (directedPath_getVert_mem_segment S (e, rev) j))
  have hU : U.shelterCore ⊆ X := fun _ h => Or.inr ⟨U, hLeg, ⟨j, hj₀, hj₁, hj⟩, h⟩
  have hUL : lo ≤ U.left.val := by
    by_contra! h
    exact hLo ⟨U, hLeg, h, hj₀.trans hj.2⟩
  have hUR : U.right.val ≤ hi := by
    by_contra! h
    exact hHi ⟨U, hLeg, hj.1.trans hj₁, h⟩
  have hRn : ¬ R.Nil := fun h => hxS (h.eq.symm ▸ hy.1)
  let Q : G.Walk x (p.getVert k) := R.copy rfl hk.symm
  have hQn : ¬ Q.Nil := fun h => hRn ((Walk.nil_copy rfl hk.symm).mp h)
  have hqs : Q.dropLast.support = R.dropLast.support := by
    rw [Walk.support_dropLast hQn, Walk.support_dropLast hRn]
    exact congrArg List.dropLast (Walk.support_copy _ _ _)
  have hPre {z : V} (hz : z ∈ Q.dropLast.support) : z ∈ R.support ∧ z ≠ y := by
    have he := R.support_dropLast_concat hRn
    have hz' : z ∈ R.dropLast.support := hqs ▸ hz
    exact ⟨he ▸ List.mem_append_left _ hz', fun h =>
      List.disjoint_of_nodup_append (he.symm ▸ hR.support_nodup) hz' (List.mem_singleton.mpr h)⟩
  have hQO (z : V) (hz : z ∈ Q.dropLast.support) : z ∉ S.carrier.verts := by
    obtain ⟨hz, hzy⟩ := hPre hz
    by_cases hzx : z = x
    · exact hzx.symm ▸ hxS
    · exact fun hzS => hInt ⟨hz, hzx, hzy⟩ (Or.inr hzS)
  have hQA (z : V) (hz : z ∈ Q.dropLast.support) (hzx : z ≠ x) :
      z ∉ U.shelterCore ∪ {v | v ∈ U.leg.support} := by
    obtain ⟨hm, hzy⟩ := hPre hz
    exact fun h => h.elim (fun h' => hInt ⟨hm, hzx, hzy⟩ (Or.inl (hU h')))
      (fun h' => hRL z hm (hLeg ▸ h'))
  have hxRoot : x ≠ U.link.finish := fun h => hxL (h.trans (T.same_leg_start U hLeg))
  by_cases h : lo ≤ k
  · have hHi' : hi < k := lt_of_not_ge (fun h' => hy.2 (Or.inl ⟨k, h, h', hk⟩))
    obtain ⟨W, hW, hWL, hWR⟩ := U.reattach_right_of_core_contact (show U.right < k' from hUR.trans_lt hHi')
      hxU hxS hxRoot Q hQO hQA
    have hwl : W.left.val < hi := (show W.left.val ≤ U.middle.val from hWL).trans_lt
      ((show U.middle.val < U.right.val from U.right_lt).trans_le hUR)
    exact hHi ⟨W, hW.trans hLeg, hwl, hWR.symm ▸ hHi'⟩
  · have hLo' : k < lo := lt_of_not_ge h
    obtain ⟨W, hW, hWL, hWR⟩ := U.reattach_left_of_core_contact (show k' < U.left from hLo'.trans_le hUL)
      hxU hxS hxRoot Q hQO hQA
    have hwr : lo < W.right.val := (hUL.trans_lt (show U.left.val < U.middle.val from U.left_lt)).trans_le hWR
    exact hLo ⟨W, hW.trans hLeg, hWL.symm ▸ hLo', hwr⟩

end Paper2.ExtNT2016
