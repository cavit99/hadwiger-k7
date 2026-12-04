module

public import Paper2.ExtNT2016.SameSegmentOuterDeparture
public import Paper2.ExtNT2016.SameSegmentFaceMinor

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A tripod departure from the outer core to a ladder foot off
the base segment gives a seven-clique minor. Its new foot belongs to
the same allocated face as the old outward foot. -/
theorem hasK7Minor_of_sameSegment_outer_departure [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ) {e : LadderEdge} {rev : Bool} {d x y : ↥(range hubs)ᶜ}
    (T : SameSegmentTripod (restrictLadder S hS) e rev d)
    {F : LadderFace} (A : FaceAllocation (restrictLadder S hS)) (hF : F.uses e)
    (o t : Fin (F.boundaryList (restrictLadder S hS)).length)
    (hGet : ∀ k ≤ (directedPath (restrictLadder S hS) (e, rev)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance o k) =
        (directedPath (restrictLadder S hS) (e, rev)).getVert k)
    (hInterval : ∀ q, (F.boundaryList (restrictLadder S hS)).get q ∈
      segmentVerts (restrictLadder S hS) e ↔ cycleOffset o q ≤
        (directedPath (restrictLadder S hS) (e, rev)).length)
    (hlen : (directedPath (restrictLadder S hS) (e, rev)).length <
      (F.boundaryList (restrictLadder S hS)).length)
    (ht : (F.boundaryList (restrictLadder S hS)).get t = d)
    (hxS : x ∉ (restrictLadder S hS).carrier.verts)
    (hx : x ∈ walkInterior T.first.walk ∨ x ∈ T.link.walk.dropLast.support)
    (hyS : y ∈ (restrictLadder S hS).carrier.verts) (hyOff : y ∉ segmentVerts (restrictLadder S hS) e)
    (R : (delete G (range hubs)).Walk x y) (hR : R.IsPath)
    (hOff : walkInterior R ⊆ (restrictLadder S hS).carrier.vertsᶜ)
    (hCore : ∀ w ∈ R.support, w ≠ x → w ∉ T.shelterCore)
    (hLeg : ∀ w ∈ R.support, w ∉ T.leg.support) : HasK7Minor G := by
  let U := restrictLadder S hS
  let L := F.boundaryList U
  let p := directedPath U (e, rev)
  have hd : d ∈ F.boundary U := ht ▸ (F.mem_boundaryList U _).mp (List.get_mem _ t)
  have hP := T.first_path_in_patch A F hF hd
  have hMid : p.getVert T.middle.val ∈ U.interior e :=
    segment_middle_interior U e rev ((Nat.zero_le T.left.val).trans_lt T.left_lt)
      ((show T.middle.val < T.right.val from T.right_lt).trans_le (Nat.le_of_lt_succ T.right.isLt))
  have htOff : L.get t ∉ segmentVerts U e := ht.symm ▸ T.outside_foot
  have ht' : p.length < cycleOffset o t := lt_of_not_ge fun h => htOff ((hInterval t).mpr h)
  let Q := SameSegmentCyclicCross.copyOffLadderPath T.second rfl ht.symm
  have hQ : Q.walk.support = T.second.walk.support := SameSegmentCyclicCross.copyOffLadderPath_support _ _ _
  have hPQ : Disjoint {w | w ∈ T.first.walk.support} {w | w ∈ Q.walk.support} := by
    rw [hQ]
    exact T.disjoint
  obtain ⟨X, h₀, h₁, h₂, h₃, hXP, hXQ⟩ :=
    T.exists_cyclic_cross_of_departure o t hGet hlen ht' ⟨T.left_lt, T.right_lt⟩ Q hPQ
  have hQpatch := offLadderPath_in_patch_of_strict_foot A F hF hMid hd T.outside_foot T.second
  have hPatch : X.inPatch A := by
    constructor
    · rw [hXP]
      exact hP
    · rw [hXQ, hQ]
      exact hQpatch
  have get₀ : X.foot 0 = p.getVert T.left.val := by
    change L.get (X.q 0) = _
    rw [h₀]
    exact hGet _ (Nat.le_of_lt_succ T.left.isLt)
  have get₁ : X.foot 1 = p.getVert T.middle.val := by
    change L.get (X.q 1) = _
    rw [h₁]
    exact hGet _ (Nat.le_of_lt_succ T.middle.isLt)
  have get₂ : X.foot 2 = p.getVert T.right.val := by
    change L.get (X.q 2) = _
    rw [h₂]
    exact hGet _ (Nat.le_of_lt_succ T.right.isLt)
  have get₃ : X.foot 3 = L.get t := congrArg L.get h₃
  have ha : X.foot 0 ∈ segmentVerts U e := get₀.symm ▸ directedPath_getVert_mem_segment U (e, rev) _
  have hb : X.foot 1 ∈ segmentVerts U e := get₁.symm ▸ hMid.1
  have hc : X.foot 2 ∈ segmentVerts U e := get₂.symm ▸ directedPath_getVert_mem_segment U (e, rev) _
  have h₃Off : X.foot 3 ∉ segmentVerts U e := get₃.symm ▸ htOff
  obtain ⟨z, hz, W, hW, hWO, hWmeet, hWQ⟩ := T.exists_departure_from_outer_path hxS hx R hR hOff hCore hLeg
  obtain ⟨hyF, hWpatch⟩ := exterior_continuation_in_patch A F T.first hP hz hyS W hW hWO
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((F.mem_boundaryList U y).mpr hyF)
  have hjOff : L.get j ∉ segmentVerts U e := hj.symm ▸ hyOff
  have hne : j ≠ X.q 3 := by
    intro he
    have hyD : y = d := hj.symm.trans ((congrArg L.get (he.trans h₃)).trans ht)
    exact hLeg y R.end_mem_support (hyD.symm ▸ T.leg.end_mem_support)
  let P := W.copy rfl hj.symm
  have hPpath : P.IsPath := (Walk.isPath_copy W rfl hj.symm).mpr hW
  have hPS : P.support = W.support := Walk.support_copy _ _ _
  have hPO (w : _) (hw : w ∈ P.support) (hwy : w ≠ L.get j) : w ∉ U.carrier.verts :=
    hWO w (hPS ▸ hw) (fun he => hwy (he.trans hj.symm))
  have hPPatch : {w | w ∈ P.support} ⊆ A.patchVerts F := by rw [hPS]; exact hWpatch
  have hz₀ : z ≠ X.foot 0 := by rw [get₀]; exact hz.2.1
  have hz₂ : z ≠ X.foot 2 := by rw [get₂]; exact hz.2.2
  have hzX : z ∈ walkInterior X.first.walk := ⟨hXP.symm ▸ hz.1, hz₀, hz₂⟩
  have hPmeet (w : _) (hw : w ∈ P.support) (hwX : w ∈ X.first.walk.support) : w = z :=
    hWmeet w (hPS ▸ hw) (hXP ▸ hwX)
  have hPX : Disjoint {w | w ∈ P.support} {w | w ∈ X.second.walk.support} := by
    rw [hPS, hXQ, hQ]
    exact hWQ
  rcases sameSegment_face_departure_splice X A hPatch e rev hGet hInterval hc h₃Off j hjOff hne hzX
      P hPpath hPO hPPatch hPmeet hPX with ⟨Y, hY, hFree⟩ | ⟨f, hfe, hOn, hSide⟩
  · obtain ⟨Y', hYa, hYb, hYc, hYd⟩ := Y.exists_ladderCross A hY hFree
    exact hasK7Minor_of_weakly_free_patch_cross M hM hcon hS A Y' hYa hYb hYc hYd
  · obtain ⟨C, D, hFace, hD, hDC, hDQ, hDa, hDc, hDj, _⟩ :=
      sameSegment_departure_core X A hPatch hzX P hPpath hPO hPX
    exact hasK7Minor_of_sameSegment_adjacent_departure M hM hcon hS X j hfe hOn hjOff hSide rev
      hGet hInterval ha hb hc h₃Off A hPatch C hFace D hD hDC hDQ hDa hDc hDj

end Paper2.ExtNT2016
