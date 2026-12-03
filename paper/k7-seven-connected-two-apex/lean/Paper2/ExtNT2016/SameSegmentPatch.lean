module

public import Paper2.ExtNT2016.SameSegmentShelter
public import Paper2.ExtNT2016.TunnelCore

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- The two distinct faces using a segment intersect along exactly
that segment. -/
theorem face_inter_of_shared_segment (S : LadderSubdivision G) (e : LadderEdge) {F J : LadderFace}
    (hne : F ≠ J) (hF : F.uses e) (hJ : J.uses e) :
    F.boundary S ∩ J.boundary S = segmentVerts S e := by
  cases e with
  | rim s i =>
    have h (D : LadderFace) (hD : D.uses (.rim s i)) : D = .rim s ∨ D = .cell i := by
      cases D with
      | rim t => exact Or.inl (congrArg LadderFace.rim hD)
      | cell j => exact Or.inr (congrArg LadderFace.cell hD)
    rcases h F hF with rfl | rfl <;> rcases h J hJ with rfl | rfl
    · exact (hne rfl).elim
    · exact rim_cell_inter S s i
    · rw [inter_comm]
      exact rim_cell_inter S s i
    · exact (hne rfl).elim
  | rung i =>
    have h (D : LadderFace) (hD : D.uses (.rung i)) : D = .cell (i - 1) ∨ D = .cell i := by
      cases D with
      | rim t => exact hD.elim
      | cell j =>
        rcases hD with hD | hD
        · exact Or.inr (congrArg LadderFace.cell hD.symm)
        · exact Or.inl (congrArg LadderFace.cell ((eq_sub_iff_add_eq).mpr hD.symm))
    have hi : i - 1 + 1 = i := sub_add_cancel _ _
    have hInter :
        (LadderFace.cell (i - 1)).boundary S ∩ (LadderFace.cell i).boundary S =
          segmentVerts S (.rung i) := by
      have hh : (LadderFace.cell (i - 1)).boundary S ∩ (LadderFace.cell (i - 1 + 1)).boundary S =
          segmentVerts S (.rung (i - 1 + 1)) := consecutive_cell_inter S (i - 1)
      rw [hi] at hh
      exact hh
    rcases h F hF with rfl | rfl <;> rcases h J hJ with rfl | rfl
    · exact (hne rfl).elim
    · exact hInter
    · rw [inter_comm]
      exact hInter
    · exact (hne rfl).elim

private theorem length_gt_one_of_interior {u v : V} {P : G.Walk u v}
    (h : (walkInterior P).Nonempty) : 1 < P.length := by
  obtain ⟨x, hx, hu, hv⟩ := h
  obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have h0 : j ≠ 0 := fun h => hu (hj.symm.trans (h ▸ P.getVert_zero))
  have hL : j ≠ P.length := fun h => hv (hj.symm.trans (h ▸ P.getVert_length))
  omega

private theorem subset_same_exterior_component {D : Set V} {C : LadderComponent S}
    (hD : (G.induce D).Connected) (hOff : D ⊆ S.carrier.vertsᶜ)
    (hMeet : (D ∩ componentVerts C).Nonempty) : D ⊆ componentVerts C := by
  obtain ⟨D', hD'⟩ := connected_in_component hOff hD
  obtain ⟨x, hx, hxC⟩ := hMeet
  have he := component_eq_of_mem (hD' hx) hxC
  exact he ▸ hD'

namespace SameSegmentTripod

/-- Among the tripods with the given segment and fourth foot, one has
a shortest leg. -/
theorem exists_minimal_leg {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) :
    ∃ U : SameSegmentTripod S e rev d, ∀ W : SameSegmentTripod S e rev d, U.leg.length ≤ W.leg.length := by
  classical
  let P (n : ℕ) := ∃ W : SameSegmentTripod S e rev d, W.leg.length = n
  have hP : ∃ n, P n := ⟨T.leg.length, T, rfl⟩
  obtain ⟨U, hU⟩ := Nat.find_spec hP
  exact ⟨U, fun W => hU.symm ▸ Nat.find_min' hP ⟨W, rfl⟩⟩

/-- The first path belongs to the patch containing the fourth foot.
This is preserved for any choice of tripod based on the segment, so
minimising the leg requires no additional allocation hypothesis. -/
theorem first_path_in_patch {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) (A : FaceAllocation S) (F : LadderFace)
    (hF : F.uses e) (hd : d ∈ F.boundary S) :
    {x | x ∈ T.first.walk.support} ⊆ A.patchVerts F := by
  let I := walkInterior T.first.walk
  have hI : I.Nonempty := ⟨T.link.start, T.link.on_first⟩
  have hIL := length_gt_one_of_interior hI
  obtain ⟨C, hIC, hLeft, hRight⟩ := path_interior_component T.first hIL
  have hI0 : I ⊆ S.carrier.vertsᶜ := fun z ⟨hz, ha, hb⟩ => T.first.internal_off z hz ha hb
  have hIConn : (G.induce I).Connected :=
    walk_interior_connected _ T.first.isPath T.first.nontrivial hI
  have hAttach : d ∈ componentAttachments S C := by
    rcases T.link.on_second with hJ | he
    · let J := walkInterior T.second.walk
      let K := {z | z ∈ T.link.walk.support}
      have hJConn : (G.induce J).Connected :=
        walk_interior_connected _ T.second.isPath T.second.nontrivial ⟨T.link.finish, hJ⟩
      have hK0 : K ⊆ S.carrier.vertsᶜ := by
        intro z hz
        by_cases he : z = T.link.finish
        · exact he.symm ▸ T.second.internal_off _ hJ.1 hJ.2.1 hJ.2.2
        · exact T.link.avoids_carrier z hz he
      have hJ0 : J ⊆ S.carrier.vertsᶜ := fun z ⟨hz, ha, hb⟩ => T.second.internal_off z hz ha hb
      have hIK := induce_union_connected hIConn.preconnected T.link.walk.connected_induce_support.preconnected
        ⟨T.link.start, T.link.on_first, T.link.walk.start_mem_support⟩
      have hD : (G.induce ((I ∪ K) ∪ J)).Connected :=
        induce_union_connected hIK.preconnected hJConn.preconnected
          ⟨T.link.finish, Or.inr T.link.walk.end_mem_support, hJ⟩
      have hDJ : J ⊆ componentVerts C := fun _ hz =>
        subset_same_exterior_component hD (union_subset (union_subset hI0 hK0) hJ0)
          ⟨T.link.start, Or.inl (Or.inl T.link.on_first), hIC T.link.on_first⟩ (Or.inr hz)
      obtain ⟨D, hJD, _, hdD⟩ := path_interior_component T.second
        (length_gt_one_of_interior ⟨T.link.finish, hJ⟩)
      exact component_eq_of_mem (hJD hJ) (hDJ hJ) ▸ hdD
    · let K := {z | z ∈ T.link.walk.dropLast.support}
      have hK0 : K ⊆ S.carrier.vertsᶜ := by
        intro z hz
        have h := T.link.walk.support_dropLast_concat T.link.nontrivial
        have hn := h.symm ▸ T.link.isPath.support_nodup
        exact T.link.avoids_carrier z (h ▸ List.mem_append_left _ hz)
          (fun he => List.disjoint_of_nodup_append hn hz (List.mem_singleton.mpr he))
      have hIK : (G.induce (I ∪ K)).Connected :=
        induce_union_connected hIConn.preconnected T.link.walk.dropLast.connected_induce_support.preconnected
          ⟨T.link.start, T.link.on_first, T.link.walk.dropLast.start_mem_support⟩
      have hKC : K ⊆ componentVerts C := fun _ hz =>
        subset_same_exterior_component hIK (union_subset hI0 hK0)
          ⟨T.link.start, Or.inl T.link.on_first, hIC T.link.on_first⟩ (Or.inr hz)
      refine ⟨T.second.end_mem, T.link.walk.penultimate, hKC T.link.walk.dropLast.end_mem_support, ?_⟩
      exact (congrArg (fun w => G.Adj w T.link.walk.penultimate) he).mp
        (T.link.walk.adj_penultimate T.link.nontrivial).symm
  let p := directedPath S (e, rev)
  have hRank (j : ℕ) : p.getVert j ∈ segmentVerts S e := by
    cases rev
    · exact (S.path e).getVert_mem_support j
    · change (S.path e).reverse.getVert j ∈ (S.path e).support
      rw [Walk.getVert_reverse]
      exact (S.path e).getVert_mem_support _
  have hne : p.getVert T.left.val ≠ p.getVert T.right.val :=
    fun h => T.first.nontrivial (T.first.isPath.nil_iff_eq.mpr h)
  have hCuses := TunnelSpan.face_uses_of_two_segment_vertices S e (A.componentFace C) hne
    (hRank _) (hRank _) (A.component_feet C hLeft) (A.component_feet C hRight)
  have hCF : A.componentFace C = F := by
    by_contra h
    have hd' : d ∈ (A.componentFace C).boundary S ∩ F.boundary S :=
      ⟨A.component_feet C hAttach, hd⟩
    exact T.outside_foot (face_inter_of_shared_segment S e h hCuses hF ▸ hd')
  intro z hz
  by_cases hza : z = p.getVert T.left.val
  · exact Or.inl ⟨e, hF, hza.symm ▸ hRank _⟩
  by_cases hzb : z = p.getVert T.right.val
  · exact Or.inl ⟨e, hF, hzb.symm ▸ hRank _⟩
  exact Or.inr ⟨C, hCF, hIC ⟨hz, hza, hzb⟩⟩

theorem second_path_in_patch {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) (A : FaceAllocation S) (F : LadderFace)
    (hF : F.uses e) (hd : d ∈ F.boundary S) :
    {x | x ∈ T.second.walk.support} ⊆ A.patchVerts F := by
  let p := directedPath S (e, rev)
  let b := p.getVert T.middle.val
  have hb : b ∈ S.interior e :=
    segment_middle_interior S e rev (lt_of_le_of_lt (Nat.zero_le _) T.left_lt)
      (Nat.lt_of_lt_of_le (show T.middle.val < T.right.val from T.right_lt)
        (Nat.le_of_lt_succ T.right.isLt))
  intro z hz
  by_cases hzb : z = b
  · exact Or.inl (hzb.symm ▸ (face_at_interior S hb F).mpr hF)
  by_cases hzd : z = d
  · exact Or.inl (hzd.symm ▸ hd)
  obtain ⟨C, hI, hbC, hdC⟩ := path_interior_component T.second
    (length_gt_one_of_interior ⟨z, hz, hzb, hzd⟩)
  have hUse := (face_at_interior S hb _).mp (A.component_feet C hbC)
  have hCF : A.componentFace C = F := by
    by_contra h
    have hd' : d ∈ (A.componentFace C).boundary S ∩ F.boundary S :=
      ⟨A.component_feet C hdC, hd⟩
    exact T.outside_foot (face_inter_of_shared_segment S e h hUse hF ▸ hd')
  exact Or.inr ⟨C, hCF, hI ⟨hz, hzb, hzd⟩⟩

/-- Each vertex of the sheltered core belongs to the face
patch of the tripod, including the joining path. -/
theorem shelterCore_in_patch {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) (A : FaceAllocation S) (F : LadderFace)
    (hF : F.uses e) (hd : d ∈ F.boundary S) {x : V}
    (hx : x ∈ T.shelterCore) : x ∈ A.patchVerts F := by
  classical
  rcases hx with hx | hx | hx
  · exact T.first_path_in_patch A F hF hd hx
  · exact T.second_path_in_patch A F hF hd
      (T.second.walk.support_takeUntil_subset_support T.link_finish_mem_second hx)
  · by_cases he : x = T.link.finish
    · exact T.second_path_in_patch A F hF hd (he.symm ▸ T.link_finish_mem_second)
    · let K := {z | z ∈ T.link.walk.dropLast.support}
      have hK : K ⊆ S.carrier.vertsᶜ := by
        intro z hz
        have h := T.link.walk.support_dropLast_concat T.link.nontrivial
        have hn := h.symm ▸ T.link.isPath.support_nodup
        exact T.link.avoids_carrier z (h ▸ List.mem_append_left _ hz)
          (fun he => List.disjoint_of_nodup_append hn hz (List.mem_singleton.mpr he))
      have hin : T.link.start ∈ A.patchVerts F :=
        T.first_path_in_patch A F hF hd T.link.on_first.1
      have hStartOff : T.link.start ∉ F.boundary S := fun h =>
        T.first.internal_off T.link.start T.link.on_first.1 T.link.on_first.2.1 T.link.on_first.2.2
          (F.boundary_subset S h)
      obtain ⟨C, hCF, hStart⟩ := hin.resolve_left hStartOff
      have hKC := subset_same_exterior_component T.link.walk.dropLast.connected_induce_support hK
        ⟨T.link.start, T.link.walk.dropLast.start_mem_support, hStart⟩
      rw [← T.link.walk.support_dropLast_concat T.link.nontrivial, List.mem_append, List.mem_singleton] at hx
      exact Or.inr ⟨C, hCF, hKC (hx.resolve_right he)⟩

end SameSegmentTripod

end Paper2.ExtNT2016
