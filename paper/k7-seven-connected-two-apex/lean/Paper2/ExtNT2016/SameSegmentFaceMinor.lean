module

public import Paper2.ExtNT2016.SameSegmentDeparturePath
public import Paper2.ExtNT2016.AdjacentExceptionalReduction
public import Paper2.ExtNT2016.SameSegmentNormalize

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A same-face shelter departure from an interior rank gives a
seven-clique minor, including when the two disjoint exterior cores
of its adjacent exception share a component. -/
theorem hasK7Minor_of_sameSegment_face_departure [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ) {e : LadderEdge} {rev : Bool} {d : ↥(range hubs)ᶜ}
    (T : SameSegmentTripod (restrictLadder S hS) e rev d)
    {F : LadderFace} (A : FaceAllocation (restrictLadder S hS)) (hF : F.uses e)
    (o j t : Fin (F.boundaryList (restrictLadder S hS)).length)
    (hGet : ∀ k ≤ (directedPath (restrictLadder S hS) (e, rev)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance o k) =
        (directedPath (restrictLadder S hS) (e, rev)).getVert k)
    (hInterval : ∀ q, (F.boundaryList (restrictLadder S hS)).get q ∈
      segmentVerts (restrictLadder S hS) e ↔ cycleOffset o q ≤
        (directedPath (restrictLadder S hS) (e, rev)).length)
    (hlen : (directedPath (restrictLadder S hS) (e, rev)).length <
      (F.boundaryList (restrictLadder S hS)).length)
    (hjOff : (F.boundaryList (restrictLadder S hS)).get j ∉ segmentVerts (restrictLadder S hS) e)
    (ht : (F.boundaryList (restrictLadder S hS)).get t = d) (htj : t ≠ j)
    {k : Fin ((directedPath (restrictLadder S hS) (e, rev)).length + 1)} (hk : T.shelters k.val)
    (Q : OffLadderPath (restrictLadder S hS)
      ((directedPath (restrictLadder S hS) (e, rev)).getVert k.val)
      ((F.boundaryList (restrictLadder S hS)).get j))
    (hPQ : Disjoint {w | w ∈ T.first.walk.support} {w | w ∈ Q.walk.support})
    (hLQ : Disjoint {w | w ∈ T.link.walk.support ∨ w ∈ T.leg.support} {w | w ∈ Q.walk.support}) :
    HasK7Minor G := by
  let U := restrictLadder S hS
  have hInt : (directedPath U (e, rev)).getVert k.val ∈ U.interior e :=
    segment_middle_interior U e rev ((Nat.zero_le T.left.val).trans_lt hk.1)
      (hk.2.trans_le (Nat.le_of_lt_succ T.right.isLt))
  have hd : d ∈ F.boundary U := ht ▸ (F.mem_boundaryList U _).mp (List.get_mem _ t)
  have hj : (F.boundaryList U).get j ∈ F.boundary U := (F.mem_boundaryList U _).mp (List.get_mem _ j)
  have hP := T.first_path_in_patch A F hF hd
  have hQ := offLadderPath_in_patch_of_strict_foot A F hF hInt hj hjOff Q
  rcases T.same_face_departure A o j t hGet hInterval hlen hjOff ht htj hk Q hPQ hLQ hP hQ with
    ⟨X, hPatch, hWeak⟩ | ⟨X, f, C, D, hPatch, ha, hb, hc, he, hfe, hOn, hSide, hC, hD, hDC, hDQ, hL, hR, hN⟩
  · obtain ⟨Y, hY₀, hY₁, hsep₀, hsep₁⟩ := X.exists_ladderCross A hPatch hWeak
    exact hasK7Minor_of_weakly_free_patch_cross M hM hcon hS A Y hY₀ hY₁ hsep₀ hsep₁
  · have htOff : (F.boundaryList U).get t ∉ segmentVerts U e := ht.symm ▸ T.outside_foot
    exact hasK7Minor_of_sameSegment_adjacent_departure M hM hcon hS X t hfe hOn htOff hSide rev
      hGet hInterval ha hb hc he A hPatch C hC D hD hDC hDQ hL hR hN

end Paper2.ExtNT2016
