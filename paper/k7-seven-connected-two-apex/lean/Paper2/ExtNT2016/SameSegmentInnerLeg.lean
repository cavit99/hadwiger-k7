module

public import Paper2.ExtNT2016.SameSegmentShelter

/-! An escape from the second path before the leg can replace
the approach to that leg. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- Truncating the old inner path at an exterior contact and then
following the escape produces a new approach, disjoint from the first
path, the link, and the old leg except at the chosen new leg point. -/
theorem SameSegmentTripod.exists_replacement_prefix_of_inner_contact
    {e : LadderEdge} {rev : Bool} {d x y : V} (T : SameSegmentTripod S e rev d)
    (hx : x ∈ T.secondPrefix.support) (hxr : x ≠ T.link.finish) (hxS : x ∉ S.carrier.verts)
    (R : G.Walk x y) (hR : R.IsPath) (hOff : walkInterior R ⊆ S.carrier.vertsᶜ)
    (hCore : ∀ w ∈ R.support, w ≠ x → w ∉ T.shelterCore)
    (hLeg : ∀ w ∈ R.support, w ≠ y → w ∉ T.leg.support) :
    ∃ W : G.Walk ((directedPath S (e, rev)).getVert T.middle.val) y,
      W.IsPath ∧ walkInterior W ⊆ S.carrier.vertsᶜ ∧
      Disjoint {w | w ∈ W.support} {w | w ∈ T.first.walk.support} ∧
      Disjoint {w | w ∈ W.support} {w | w ∈ T.link.walk.support} ∧
      (∀ w ∈ W.support, w ≠ y → w ∉ T.leg.support) := by
  classical
  let J := T.secondPrefix.takeUntil x hx
  have hP : T.secondPrefix.IsPath := T.second.isPath.takeUntil T.link_finish_mem_second
  have hJ : J.IsPath := hP.takeUntil hx
  have hrJ : T.link.finish ∉ J.support := Walk.endpoint_notMem_support_takeUntil hP hx hxr.symm
  have hJP (w : V) (hw : w ∈ J.support) : w ∈ T.secondPrefix.support :=
    T.secondPrefix.support_takeUntil_subset_support hx hw
  have hJQ (w : V) (hw : w ∈ J.support) : w ∈ T.second.walk.support :=
    T.second.walk.support_takeUntil_subset_support T.link_finish_mem_second (hJP w hw)
  have hxQ := hJQ x J.end_mem_support
  have hdJ : d ∉ J.support := by
    intro hd
    by_cases he : d = T.link.finish
    · exact hrJ (he ▸ hd)
    · exact Walk.endpoint_notMem_support_takeUntil T.second.isPath T.link_finish_mem_second he (hJP d hd)
  let W := J.append R
  have hW : W.IsPath := by
    apply (Walk.isPath_append J R).mpr
    refine ⟨hJ, hR.tail, fun w hwJ hwR => ?_⟩
    have he : w = x := not_ne_iff.mp fun hn => hCore w (List.mem_of_mem_tail hwR) hn
      (Or.inr (Or.inl (hJP w hwJ)))
    have hnd := hR.support_nodup
    rw [← R.cons_tail_support, List.nodup_cons] at hnd
    exact hnd.1 (he ▸ hwR)
  refine ⟨W, hW, ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, ?_⟩
  · rintro w ⟨hw, hw₀, hwy⟩
    rcases (Walk.mem_support_append_iff J R).mp hw with hwJ | hwR
    · exact T.second.internal_off w (hJQ w hwJ) hw₀ (fun he => hdJ (he ▸ hwJ))
    · by_cases he : w = x
      · exact he ▸ hxS
      · exact hOff ⟨hwR, he, hwy⟩
  · intro w hw hwP
    rcases (Walk.mem_support_append_iff J R).mp hw with hwJ | hwR
    · exact Set.disjoint_left.mp T.disjoint hwP (hJQ w hwJ)
    · by_cases he : w = x
      · exact Set.disjoint_left.mp T.disjoint (he ▸ hwP) hxQ
      · exact hCore w hwR he (Or.inl hwP)
  · intro w hw hwLink
    rcases (Walk.mem_support_append_iff J R).mp hw with hwJ | hwR
    · exact hrJ (T.link.second_contact w hwLink (hJQ w hwJ) ▸ hwJ)
    · by_cases he : w = x
      · exact hxr (T.link.second_contact x (he ▸ hwLink) hxQ)
      · exact hCore w hwR he (Or.inr (Or.inr hwLink))
  · intro w hw hwy hwL
    rcases (Walk.mem_support_append_iff J R).mp hw with hwJ | hwR
    · exact hrJ (T.shelterCore_meets_leg (Or.inr (Or.inl (hJP w hwJ))) hwL ▸ hwJ)
    · exact hLeg w hwR hwy hwL

end Paper2.ExtNT2016
