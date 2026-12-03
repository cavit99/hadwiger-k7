module

public import Paper2.ExtNT2016.SameSegmentDeparturePath

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- An exterior continuation from an interior vertex of an allocated
path has its final attachment in the same face patch. -/
theorem exterior_continuation_in_patch {a b x y : V} (A : FaceAllocation S) (F : LadderFace)
    (P : OffLadderPath S a b) (hPatch : {w | w ∈ P.walk.support} ⊆ A.patchVerts F)
    (hx : x ∈ walkInterior P.walk) (hy : y ∈ S.carrier.verts)
    (R : G.Walk x y) (hR : R.IsPath)
    (hRO : ∀ w ∈ R.support, w ≠ y → w ∉ S.carrier.verts) :
    y ∈ F.boundary S ∧ {w | w ∈ R.support} ⊆ A.patchVerts F := by
  let I := walkInterior P.walk
  let J : Set V := {w | w ∈ R.dropLast.support}
  let D := I ∪ J
  have hxOut := P.internal_off x hx.1 hx.2.1 hx.2.2
  have hRn : ¬ R.Nil := fun hn => hxOut (hn.eq.symm ▸ hy)
  have hJ : J = {x} ∪ walkInterior R := walkPrefix_eq R hR hRn
  have hOff : D ⊆ S.carrier.vertsᶜ := by
    rintro w (hw | hw)
    · exact P.internal_off w hw.1 hw.2.1 hw.2.2
    · rw [hJ] at hw
      rcases hw with hw | hw
      · have he : w = x := hw
        exact he.symm ▸ hxOut
      · exact hRO w hw.1 hw.2.2
  have hConn : (G.induce D).Connected :=
    induce_union_connected (walk_interior_connected _ P.isPath P.nontrivial ⟨x, hx⟩).preconnected
      R.dropLast.connected_induce_support.preconnected ⟨x, hx, R.dropLast.start_mem_support⟩
  obtain ⟨C, hC⟩ := connected_in_component hOff hConn
  obtain ⟨C', hF, hxC'⟩ := (hPatch hx.1).resolve_left (fun h => hxOut (F.boundary_subset S h))
  have hFace : A.componentFace C = F := (component_eq_of_mem (hC (Or.inl hx)) hxC').symm ▸ hF
  have hyC : y ∈ componentAttachments S C :=
    ⟨hy, R.penultimate, hC (Or.inr R.dropLast.end_mem_support), (R.adj_penultimate hRn).symm⟩
  have hyF : y ∈ F.boundary S := hFace ▸ A.component_feet C hyC
  refine ⟨hyF, fun w hw => ?_⟩
  by_cases hwy : w = y
  · exact Or.inl (hwy.symm ▸ hyF)
  · have hwJ : w ∈ J := by
      rw [hJ]
      by_cases hwx : w = x
      · exact Or.inl hwx
      · exact Or.inr ⟨hw, hwx, hwy⟩
    exact Or.inr ⟨C, hFace, hC (Or.inr hwJ)⟩

/-- An outer-core contact can be reached from the old outer path,
using the prefix of the joining path if necessary. -/
theorem SameSegmentTripod.exists_departure_from_outer_path {e : LadderEdge} {rev : Bool} {d x y : V}
    (T : SameSegmentTripod S e rev d) (hxS : x ∉ S.carrier.verts)
    (hx : x ∈ walkInterior T.first.walk ∨ x ∈ T.link.walk.dropLast.support)
    (R : G.Walk x y) (hR : R.IsPath) (hOff : walkInterior R ⊆ S.carrier.vertsᶜ)
    (hCore : ∀ w ∈ R.support, w ≠ x → w ∉ T.shelterCore)
    (hLeg : ∀ w ∈ R.support, w ∉ T.leg.support) :
    ∃ z ∈ walkInterior T.first.walk, ∃ W : G.Walk z y, W.IsPath ∧
      (∀ w ∈ W.support, w ≠ y → w ∉ S.carrier.verts) ∧
      (∀ w ∈ W.support, w ∈ T.first.walk.support → w = z) ∧
      Disjoint {w | w ∈ W.support} {w | w ∈ T.second.walk.support} := by
  classical
  have hRO (w : V) (hw : w ∈ R.support) (hwy : w ≠ y) : w ∉ S.carrier.verts := by
    by_cases he : w = x
    · exact he.symm ▸ hxS
    · exact hOff ⟨hw, he, hwy⟩
  have hP (w : V) (hw : w ∈ R.support) (hwP : w ∈ T.first.walk.support) : w = x :=
    not_ne_iff.mp fun he => hCore w hw he (Or.inl hwP)
  have hQ (w : V) (hw : w ∈ R.support) (hwQ : w ∈ T.second.walk.support) : w = x := by
    by_contra he
    have h := T.second.walk.take_spec T.link_finish_mem_second
    change (T.secondPrefix.append T.leg) = T.second.walk at h
    rcases (Walk.mem_support_append_iff T.secondPrefix T.leg).mp (h.symm ▸ hwQ) with hP' | hL
    · exact hCore w hw he (Or.inr (Or.inl hP'))
    · exact hLeg w hw hL
  have hRQ (h : x ∉ T.second.walk.support) :
      Disjoint {w | w ∈ R.support} {w | w ∈ T.second.walk.support} :=
    Set.disjoint_left.mpr fun w hw hwQ => h (hQ w hw hwQ ▸ hwQ)
  by_cases hxP : x ∈ walkInterior T.first.walk
  · exact ⟨x, hxP, R, hR, hRO, hP, hRQ (Set.disjoint_left.mp T.disjoint hxP.1)⟩
  · have hxL := hx.resolve_left hxP
    let J := T.link.walk
    let r := T.link.finish
    have hxJ : x ∈ J.support := J.support_dropLast_concat T.link.nontrivial ▸ List.mem_append_left _ hxL
    have hxr : x ≠ r := fun he => hLeg x R.start_mem_support (he.symm ▸ T.leg.start_mem_support)
    have hxQ : x ∉ T.second.walk.support := fun hw => hxr (T.link.second_contact x hxJ hw)
    let I := J.takeUntil x hxJ
    have hI : I.IsPath := T.link.isPath.takeUntil hxJ
    have hrI : r ∉ I.support := Walk.endpoint_notMem_support_takeUntil T.link.isPath hxJ hxr.symm
    have hIJ (w : V) (hw : w ∈ I.support) : w ∈ J.support := J.support_takeUntil_subset_support hxJ hw
    have hMeet (w : V) (hw : w ∈ I.support) (hwR : w ∈ R.support) : w = x :=
      not_ne_iff.mp fun he => hCore w hwR he (Or.inr (Or.inr (hIJ w hw)))
    let W := I.append R
    have hW : W.IsPath := by
      apply (Walk.isPath_append _ _).mpr
      refine ⟨hI, hR.tail, fun w hwI hw => ?_⟩
      have he := hMeet w hwI (List.mem_of_mem_tail hw)
      have hN := hR.support_nodup
      rw [← R.cons_tail_support, List.nodup_cons] at hN
      exact hN.1 (he ▸ hw)
    refine ⟨T.link.start, T.link.on_first, W, hW, ?_, ?_, Set.disjoint_left.mpr ?_⟩
    · intro w hw hwy
      rcases (Walk.mem_support_append_iff I R).mp hw with hwI | hwR
      · exact T.link.avoids_carrier w (hIJ w hwI) (fun he => hrI (by
          have he' : w = r := he
          rw [← he']
          exact hwI))
      · exact hRO w hwR hwy
    · intro w hw hwP
      rcases (Walk.mem_support_append_iff I R).mp hw with hwI | hwR
      · exact T.link.first_contact w (hIJ w hwI) hwP
      · have he := hP w hwR hwP
        exact (hxP ⟨he ▸ hwP, fun hn => hxS (hn.symm ▸ T.first.start_mem),
          fun hn => hxS (hn.symm ▸ T.first.end_mem)⟩).elim
    · intro w hw hwQ
      rcases (Walk.mem_support_append_iff I R).mp hw with hwI | hwR
      · have he : w = r := T.link.second_contact w (hIJ w hwI) hwQ
        exact hrI (by rw [← he]; exact hwI)
      · exact Set.disjoint_left.mp (hRQ hxQ) hwR hwQ

end Paper2.ExtNT2016
