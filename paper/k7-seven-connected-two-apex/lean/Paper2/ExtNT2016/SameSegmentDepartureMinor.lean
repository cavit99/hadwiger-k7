module

public import Paper2.ExtNT2016.SameSegmentFaceMinor
public import Paper2.ExtNT2016.SameSegmentOuterMinor
public import Paper2.ExtNT2016.TripodReduction
import Paper2.ExtNT2016.FreeCell
import Paper2.ExtNT2016.AdjacentIntervalOrientation

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- Once the sheltered escape reaches the ladder beyond the original
segment, either a cross or a tunnel forces a seven-clique minor. -/
theorem hasK7Minor_of_shelter_connector_away_from_segment [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a))
    (hc : IsKConnected 6 G) (hS : S.carrier.verts ⊆ (range hubs)ᶜ)
    {e : LadderEdge} {rev : Bool} {d : ↥(range hubs)ᶜ}
    (T : SameSegmentTripod (restrictLadder S hS) e rev d)
    (A : FaceAllocation (restrictLadder S hS)) (F : LadderFace)
    (hF : F.uses e) (hd : d ∈ F.boundary (restrictLadder S hS))
    (o : Fin (F.boundaryList (restrictLadder S hS)).length)
    (hGet : ∀ k ≤ (directedPath (restrictLadder S hS) (e, rev)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance o k) =
        (directedPath (restrictLadder S hS) (e, rev)).getVert k)
    (hInterval : ∀ q, (F.boundaryList (restrictLadder S hS)).get q ∈
      segmentVerts (restrictLadder S hS) e ↔ cycleOffset o q ≤
        (directedPath (restrictLadder S hS) (e, rev)).length)
    {lo hi : ℕ} (hLo : ¬ sameSegmentSheltered T lo) (hHi : ¬ sameSegmentSheltered T hi)
    (hBlock : ∀ j, lo < j → j < hi → sameSegmentSheltered T j)
    {x y : ↥(range hubs)ᶜ}
    (hx : x ∈ sameSegmentShelterRegion T lo hi)
    (hxLo : x ≠ (directedPath (restrictLadder S hS) (e, rev)).getVert lo)
    (hxHi : x ≠ (directedPath (restrictLadder S hS) (e, rev)).getVert hi)
    (hxLeg : x ≠ T.link.finish)
    (hy : y ∈ (restrictLadder S hS).carrier.verts \ sameSegmentShelterRegion T lo hi)
    (hyOff : y ∉ segmentVerts (restrictLadder S hS) e)
    (R : (delete G (range hubs)).Walk x y) (hR : R.IsPath)
    (hInt : walkInterior R ⊆ (sameSegmentShelterRegion T lo hi ∪ (restrictLadder S hS).carrier.verts)ᶜ)
    (hLeg : ∀ z ∈ R.support, z ∉ T.leg.support) : HasK7Minor G := by
  classical
  by_contra hfree
  let U := restrictLadder S hS
  let p := directedPath U (e, rev)
  let L := F.boundaryList U
  let X := sameSegmentShelterRegion T lo hi
  have hyF := face_of_shelter_connector M hM hc hfree hS T A F hF hd hLo hHi hBlock hx hxLo hxHi
    hxLeg hy.1 R hR hInt
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((F.mem_boundaryList U y).mpr hyF)
  obtain ⟨t, ht⟩ := List.mem_iff_get.mp ((F.mem_boundaryList U d).mpr hd)
  have hne : t ≠ j := by
    intro he
    have he' : d = y := ht.symm.trans ((congrArg L.get he).trans hj)
    exact hLeg y R.end_mem_support (he' ▸ T.leg.end_mem_support)
  have hlen : p.length < L.length := by
    have he : cycleAdvance o L.length = o := by
      apply Fin.ext
      change (o.val + L.length) % L.length = o.val
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt o.isLt]
    by_contra! h
    have hp : p.IsPath := by
      cases rev
      · exact U.isPath e
      · exact (U.isPath e).reverse
    have hh := hGet L.length h
    rw [he] at hh
    have h0 := hGet 0 (Nat.zero_le p.length)
    rw [cycleAdvance_zero] at h0
    have hr := hp.getVert_injOn h (Nat.zero_le p.length) (hh.symm.trans h0)
    exact (Nat.ne_of_gt (Nat.zero_le o.val |>.trans_lt o.isLt)) hr
  have hOff : walkInterior R ⊆ U.carrier.vertsᶜ :=
    fun _ hz hS => hInt hz (Or.inr hS)
  have hCore (P : SameSegmentTripod U e rev d) (hP : P.shelterCore ⊆ X) :
      ∀ z ∈ R.support, z ≠ x → z ∉ P.shelterCore := by
    intro z hz hzx hzP
    by_cases hzy : z = y
    · exact hy.2 (hzy ▸ hP hzP)
    · exact hInt ⟨hz, hzx, hzy⟩ (Or.inl (hP hzP))
  have close (P : SameSegmentTripod U e rev d) {k : Fin (p.length + 1)}
      (hk : P.shelters k.val) (Q : OffLadderPath U (p.getVert k.val) y)
      (hPQ : Disjoint {w | w ∈ P.first.walk.support} {w | w ∈ Q.walk.support})
      (hLQ : Disjoint {w | w ∈ P.link.walk.support ∨ w ∈ P.leg.support} {w | w ∈ Q.walk.support}) :
      HasK7Minor G := by
    let W : OffLadderPath U (p.getVert k.val) (L.get j) := hj.symm ▸ Q
    have hW : W.walk.support = Q.walk.support := Q.support_transport rfl hj.symm
    exact hasK7Minor_of_sameSegment_face_departure M hM hc hS P A hF o j t hGet hInterval hlen
      (fun h => hyOff (hj ▸ h)) ht hne hk W (hW.symm ▸ hPQ) (hW.symm ▸ hLQ)
  by_cases hxS : x ∈ U.carrier.verts
  · obtain ⟨P, hL, k, hk, hK, hk₀, hk₁⟩ :=
      sameSegment_shelter_carrier_location_in_block T hLo hHi hBlock hx hxS hxLo hxHi hxLeg
    let k' : Fin (p.length + 1) := ⟨k, Nat.lt_succ_of_le
      (hk.2.le.trans (Nat.le_of_lt_succ P.right.isLt))⟩
    have hP : P.shelterCore ⊆ X := fun _ h => Or.inr ⟨P, hL, ⟨k, hk₀, hk₁, hk⟩, h⟩
    let W : (delete G (range hubs)).Walk (p.getVert k'.val) y := R.copy hK.symm rfl
    have hW : W.support = R.support := Walk.support_copy _ _ _
    have hWI : W.IsPath := (Walk.isPath_def _).mpr (hW.symm ▸ hR.support_nodup)
    have hWO : walkInterior W ⊆ U.carrier.vertsᶜ :=
      fun z ⟨hz, ha, hb⟩ => hOff ⟨hW ▸ hz, fun h => ha (h.trans hK.symm), hb⟩
    obtain ⟨Q, _, hq, hqL⟩ := P.departure_path_of_segment_contact hk hy.1 hyOff W hWI hWO
      (fun z hz hn => hCore P hP z (hW ▸ hz) (fun he => hn (he.trans hK.symm)))
      (fun z hz h => hLeg z (hW ▸ hz) (hL ▸ h))
    exact hfree (close P hk Q hq hqL)
  · rcases hx with ⟨k, _, _, he⟩ | ⟨P, hL, hj, hxP⟩
    · exact hxS (he ▸ segment_subset U e (directedPath_getVert_mem_segment U (e, rev) k))
    · have hP : P.shelterCore ⊆ X := fun _ h => Or.inr ⟨P, hL, hj, h⟩
      have hxr : x ≠ P.link.finish := fun h => hxLeg (h.trans (T.same_leg_start P hL))
      have hRLeg : ∀ z ∈ R.support, z ∉ P.leg.support := fun z hz h => hLeg z hz (hL ▸ h)
      by_cases hxQ : x ∈ P.secondPrefix.support
      · obtain ⟨Q, hPQ, hLQ⟩ := P.departure_path_of_inner_contact hxQ hxr hxS hy.1 hyOff
          R hR hOff (hCore P hP) hRLeg
        exact hfree (close P ⟨P.left_lt, P.right_lt⟩ Q hPQ hLQ)
      · have hx' : x ∈ walkInterior P.first.walk ∨ x ∈ P.link.walk.dropLast.support := by
          rcases hxP with h | h | h
          · exact Or.inl ⟨h, fun he => hxS (he.symm ▸ P.first.start_mem),
              fun he => hxS (he.symm ▸ P.first.end_mem)⟩
          · exact (hxQ h).elim
          · rw [← P.link.walk.support_dropLast_concat P.link.nontrivial, List.mem_append, List.mem_singleton] at h
            exact Or.inr (h.resolve_right hxr)
        exact hfree (hasK7Minor_of_sameSegment_outer_departure M hM hc hS P A hF o t hGet hInterval hlen ht
          hxS hx' hy.1 hyOff R hR hOff (hCore P hP) hRLeg)

end Paper2.ExtNT2016
