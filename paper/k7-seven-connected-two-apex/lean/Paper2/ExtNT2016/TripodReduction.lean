module

public import Paper2.ExtNT2016.AdjacentExceptionalReduction
public import Paper2.ExtNT2016.NonfreeReduction
public import Paper2.ExtNT2016.SameSegmentPatch
public import Paper2.ExtNT2016.SameSegmentTunnelLift
import Paper2.ExtNT2016.AdjacentIntervalOrientation

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- The remaining obstruction to full-cast planarity is a tripod
based on one segment, with a shortest leg for its fourth foot. -/
theorem exists_minimal_sameSegment_tripod_of_counterexample [Finite V] (M : FeasibleMould S hubs)
    (hc : IsKConnected 6 G) (hfree : ¬ HasK7Minor G)
    (hnp : ¬ IsPlanar (delete G (range hubs))) :
    ∃ (S' : LadderSubdivision G) (N : FeasibleMould S' hubs),
      RigidLadder S' hubs ∧ (∀ i a, FullLink S'.carrier (range hubs) (N.link i a)) ∧
      ∃ hS : S'.carrier.verts ⊆ (range hubs)ᶜ,
        let T := restrictLadder S' hS
        ∃ (A : FaceAllocation T) (F : LadderFace) (e : LadderEdge) (rev : Bool)
          (o : Fin (F.boundaryList T).length) (d : ↥(range hubs)ᶜ) (P : SameSegmentTripod T e rev d),
          let p := directedPath T (e, rev)
          (∀ j ≤ p.length, (F.boundaryList T).get (cycleAdvance o j) = p.getVert j) ∧
          (∀ j, (F.boundaryList T).get j ∈ segmentVerts T e ↔ cycleOffset o j ≤ p.length) ∧
          F.uses e ∧ d ∈ F.boundary T ∧
          {x | x ∈ P.first.walk.support} ⊆ A.patchVerts F ∧
          ∀ W : SameSegmentTripod T e rev d, P.leg.length ≤ W.leg.length := by
  obtain ⟨S', N, hR, hN, hS, A, F, e, hUse, hObs⟩ :=
    exists_tripod_or_adjacent_escape_of_counterexample M hc hfree hnp
  rcases hObs with ⟨rev, o, d, P, hGet, hI, hd, _, _⟩ | ⟨rev, o, Y, hGet, hI, hY, ha, hb, hc', hd, ⟨E⟩⟩
  · obtain ⟨U, hmin⟩ := P.exists_minimal_leg
    exact ⟨S', N, hR, hN, hS, A, F, e, rev, o, d, U, hGet, hI,
      hUse, hd, U.first_path_in_patch A F hUse hd, hmin⟩
  · exact (hfree (hasK7Minor_of_sameSegment_adjacent_escape N hN hc hS Y A hY E rev hGet hI ha hb hc' hd)).elim

/-- In a minor-free full cast, an escape from the sheltered region
that reaches the carrier must end in the face of the tripod. -/
theorem face_of_shelter_connector [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a))
    (hc : IsKConnected 6 G) (hfree : ¬ HasK7Minor G) (hS : S.carrier.verts ⊆ (range hubs)ᶜ)
    {e : LadderEdge} {rev : Bool} {d : ↥(range hubs)ᶜ}
    (T : SameSegmentTripod (restrictLadder S hS) e rev d)
    (A : FaceAllocation (restrictLadder S hS)) (F : LadderFace)
    (hF : F.uses e) (hd : d ∈ F.boundary (restrictLadder S hS))
    {lo hi : ℕ} (hLo : ¬ sameSegmentSheltered T lo) (hHi : ¬ sameSegmentSheltered T hi)
    (hBlock : ∀ j, lo < j → j < hi → sameSegmentSheltered T j)
    {x y : ↥(range hubs)ᶜ}
    (hx : x ∈ sameSegmentShelterRegion T lo hi)
    (hxLo : x ≠ (directedPath (restrictLadder S hS) (e, rev)).getVert lo)
    (hxHi : x ≠ (directedPath (restrictLadder S hS) (e, rev)).getVert hi)
    (hxLeg : x ≠ T.link.finish) (hy : y ∈ (restrictLadder S hS).carrier.verts)
    (R : (delete G (range hubs)).Walk x y) (hR : R.IsPath)
    (hInt : walkInterior R ⊆ (sameSegmentShelterRegion T lo hi ∪ (restrictLadder S hS).carrier.verts)ᶜ) :
    y ∈ F.boundary (restrictLadder S hS) := by
  classical
  let U := restrictLadder S hS
  let p := directedPath U (e, rev)
  let X := sameSegmentShelterRegion T lo hi
  by_cases hxS : x ∈ U.carrier.verts
  · obtain ⟨P, hLeg, k, hSpan, hk, hk₀, hk₁⟩ :=
      sameSegment_shelter_carrier_location_in_block T hLo hHi hBlock hx hxS hxLo hxHi hxLeg
    have hPX : P.shelterCore ⊆ X := fun _ hz => Or.inr ⟨P, hLeg, ⟨k, hk₀, hk₁, hSpan⟩, hz⟩
    let Q : (delete G (range hubs)).Walk (p.getVert k) y := R.copy hk.symm rfl
    have hs : Q.support = R.support := Walk.support_copy _ _ _
    have hq : Q.IsPath := (Walk.isPath_def _).mpr (hs.symm ▸ hR.support_nodup)
    have hq' : walkInterior Q ⊆ (X ∪ U.carrier.verts)ᶜ := by
      rintro z ⟨hz, hzx, hzy⟩
      exact hInt ⟨hs ▸ hz, fun h => hzx (h.trans hk.symm), hzy⟩
    have hDis : Disjoint (walkInterior Q) (walkInterior P.first.walk) := by
      apply Set.disjoint_left.mpr
      exact fun _ hz h => hq' hz (Or.inl (hPX (Or.inl h.1)))
    by_contra hn
    exact hfree (hasK7Minor_of_sheltered_escape_outside_first_face M hM hc hS P A F hF hd hy hn
      (P.first_path_in_patch A F hF hd) hSpan Q hq (fun _ hz h => hq' hz (Or.inr h)) hDis)
  · have hxPatch : x ∈ A.patchVerts F := by
      rcases hx with ⟨j, _, _, he⟩ | ⟨P, _, _, hxP⟩
      · exact (hxS (he ▸ segment_subset U e (directedPath_getVert_mem_segment U (e, rev) j))).elim
      · exact P.shelterCore_in_patch A F hF hd hxP
    obtain ⟨C, hCF, hxC⟩ := hxPatch.resolve_left (fun h => hxS (F.boundary_subset U h))
    have hRn : ¬ R.Nil := fun h => hxS (h.eq.symm ▸ hy)
    let D := {v | v ∈ R.dropLast.support}
    have hD : D ⊆ U.carrier.vertsᶜ := by
      intro v hv
      change v ∈ R.dropLast.support at hv
      have hv' : v ∈ ({x} : Set _) ∪ walkInterior R := walkPrefix_eq R hR hRn ▸ hv
      rcases hv' with h | h
      · have h' : v = x := h
        exact h'.symm ▸ hxS
      · exact fun hS => hInt h (Or.inr hS)
    obtain ⟨C', hC'⟩ := connected_in_component hD R.dropLast.connected_induce_support
    have he := component_eq_of_mem (hC' R.dropLast.start_mem_support) hxC
    have hPen : R.penultimate ∈ componentVerts C := he ▸ hC' R.dropLast.end_mem_support
    exact hCF ▸ A.component_feet C ⟨hy, R.penultimate, hPen, (R.adj_penultimate hRn).symm⟩

end Paper2.ExtNT2016
