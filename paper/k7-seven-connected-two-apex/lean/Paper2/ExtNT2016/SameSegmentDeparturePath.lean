module

public import Paper2.ExtNT2016.SameSegmentFaceDeparture
public import Paper2.ExtNT2016.SameSegmentInnerLeg
public import Paper2.ExtNT2016.SameSegmentPatch

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- A path from the interior of a segment to an exterior foot of the
ladder is an off-ladder path, including when it is a single edge. -/
def offLadderPath_of_strict_departure {e : LadderEdge} {a b : V}
    (ha : a ∈ S.interior e) (hb : b ∈ S.carrier.verts) (hb' : b ∉ segmentVerts S e)
    (P : G.Walk a b) (hP : P.IsPath) (hOff : walkInterior P ⊆ S.carrier.vertsᶜ) : OffLadderPath S a b where
  walk := P
  isPath := hP
  start_mem := segment_subset S e ha.1
  end_mem := hb
  nontrivial := fun hn => hb' (hn.eq ▸ ha.1)
  internal_off := fun w hw hwa hwb => hOff ⟨hw, hwa, hwb⟩
  chord_if_short := by
    intro _ h
    rw [LadderSubdivision.carrier, Subgraph.iSup_adj] at h
    obtain ⟨f, hf⟩ := h
    have haF : a ∈ segmentVerts S f := (Walk.mem_verts_toSubgraph _).mp ((S.path f).toSubgraph.edge_vert hf)
    have hbF : b ∈ segmentVerts S f := (Walk.mem_verts_toSubgraph _).mp ((S.path f).toSubgraph.edge_vert hf.symm)
    by_cases he : e = f
    · exact hb' (he.symm ▸ hbF)
    · exact (end_of_common_segments S he ha.1 haF).elim ha.2.1 ha.2.2

/-- At a strict sheltered rank the connector is disjoint from the
outer path and from the old link and leg. -/
theorem SameSegmentTripod.departure_path_of_segment_contact {e : LadderEdge} {rev : Bool} {d y : V}
    (T : SameSegmentTripod S e rev d) {k : Fin ((directedPath S (e, rev)).length + 1)}
    (hk : T.shelters k.val) (hyS : y ∈ S.carrier.verts) (hyOff : y ∉ segmentVerts S e)
    (R : G.Walk ((directedPath S (e, rev)).getVert k.val) y) (hR : R.IsPath)
    (hOff : walkInterior R ⊆ S.carrier.vertsᶜ)
    (hCore : ∀ w ∈ R.support, w ≠ (directedPath S (e, rev)).getVert k.val → w ∉ T.shelterCore)
    (hLeg : ∀ w ∈ R.support, w ∉ T.leg.support) :
    ∃ Q : OffLadderPath S ((directedPath S (e, rev)).getVert k.val) y, Q.walk = R ∧
      Disjoint {w | w ∈ T.first.walk.support} {w | w ∈ Q.walk.support} ∧
      Disjoint {w | w ∈ T.link.walk.support ∨ w ∈ T.leg.support} {w | w ∈ Q.walk.support} := by
  let p := directedPath S (e, rev)
  let x := p.getVert k.val
  have hp : p.IsPath := by
    cases rev
    · exact S.isPath e
    · exact (S.path e).isPath_reverse_iff.mpr (S.isPath e)
  have hxI : x ∈ S.interior e := segment_middle_interior S e rev
    ((Nat.zero_le T.left.val).trans_lt hk.1) (hk.2.trans_le (Nat.le_of_lt_succ T.right.isLt))
  have hxS : x ∈ S.carrier.verts := segment_subset S e hxI.1
  have hxP : x ∉ T.first.walk.support := by
    intro h
    have hl : x ≠ p.getVert T.left.val := fun he => hk.1.ne'
      (hp.getVert_injOn (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ T.left.isLt) he)
    have hr : x ≠ p.getVert T.right.val := fun he => hk.2.ne
      (hp.getVert_injOn (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ T.right.isLt) he)
    exact T.first.internal_off x h hl hr hxS
  have hxLink : x ∉ T.link.walk.support := by
    intro h
    apply T.link.avoids_carrier x h _ hxS
    intro he
    exact hLeg x R.start_mem_support (by rw [he]; exact T.leg.start_mem_support)
  let Q := offLadderPath_of_strict_departure hxI hyS hyOff R hR hOff
  refine ⟨Q, rfl, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · intro w hwP hwR
    by_cases he : w = x
    · exact hxP (by rw [← he]; exact hwP)
    · exact hCore w hwR he (Or.inl hwP)
  · intro w hwL hwR
    rcases hwL with hwLink | hwLeg
    · by_cases he : w = x
      · exact hxLink (by rw [← he]; exact hwLink)
      · exact hCore w hwR he (Or.inr (Or.inr hwLink))
    · exact hLeg w hwR hwLeg

/-- A departure to a ladder foot from the inner part of the tripod
can be preceded by the old path to that part. -/
theorem SameSegmentTripod.departure_path_of_inner_contact {e : LadderEdge} {rev : Bool} {d x y : V}
    (T : SameSegmentTripod S e rev d) (hx : x ∈ T.secondPrefix.support)
    (hxr : x ≠ T.link.finish) (hxS : x ∉ S.carrier.verts)
    (hyS : y ∈ S.carrier.verts) (hyOff : y ∉ segmentVerts S e)
    (R : G.Walk x y) (hR : R.IsPath) (hOff : walkInterior R ⊆ S.carrier.vertsᶜ)
    (hCore : ∀ w ∈ R.support, w ≠ x → w ∉ T.shelterCore)
    (hLeg : ∀ w ∈ R.support, w ∉ T.leg.support) :
    ∃ Q : OffLadderPath S ((directedPath S (e, rev)).getVert T.middle.val) y,
      Disjoint {w | w ∈ T.first.walk.support} {w | w ∈ Q.walk.support} ∧
      Disjoint {w | w ∈ T.link.walk.support ∨ w ∈ T.leg.support} {w | w ∈ Q.walk.support} := by
  obtain ⟨W, hW, hWO, hWP, hWL, hLeg'⟩ := T.exists_replacement_prefix_of_inner_contact hx hxr hxS
    R hR hOff hCore (fun w hw _ => hLeg w hw)
  have hMid : (directedPath S (e, rev)).getVert T.middle.val ∈ S.interior e :=
    segment_middle_interior S e rev ((Nat.zero_le T.left.val).trans_lt T.left_lt)
      ((show T.middle.val < T.right.val from T.right_lt).trans_le (Nat.le_of_lt_succ T.right.isLt))
  let Q := offLadderPath_of_strict_departure hMid hyS hyOff W hW hWO
  refine ⟨Q, hWP.symm, Set.disjoint_left.mpr ?_⟩
  rintro w (hw | hw) hwW
  · exact Set.disjoint_left.mp hWL hwW hw
  · by_cases he : w = y
    · exact hLeg y R.end_mem_support (he ▸ hw)
    · exact hLeg' w hwW he hw

/-- An off-ladder path from the interior of a segment to a foot off
that segment lies in the allocated patch of their common face. -/
theorem offLadderPath_in_patch_of_strict_foot {e : LadderEdge} {a b : V}
    (A : FaceAllocation S) (F : LadderFace) (hF : F.uses e)
    (ha : a ∈ S.interior e) (hb : b ∈ F.boundary S) (hb' : b ∉ segmentVerts S e)
    (P : OffLadderPath S a b) : {w | w ∈ P.walk.support} ⊆ A.patchVerts F := by
  intro w hw
  by_cases hwa : w = a
  · exact Or.inl (hwa.symm ▸ ((face_at_interior S ha F).mpr hF))
  · by_cases hwb : w = b
    · exact Or.inl (hwb.symm ▸ hb)
    · have hI : w ∈ walkInterior P.walk := ⟨hw, hwa, hwb⟩
      obtain ⟨j, hj, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hw
      have hj₀ : j ≠ 0 := fun he => hwa (hj.symm.trans (he ▸ P.walk.getVert_zero))
      have hj₁ : j ≠ P.walk.length := fun he => hwb (hj.symm.trans (he ▸ P.walk.getVert_length))
      obtain ⟨C, hC, hCa, hCb⟩ := path_interior_component P (by omega)
      have haC : a ∈ (A.componentFace C).boundary S := A.component_feet C hCa
      have hbC : b ∈ (A.componentFace C).boundary S := A.component_feet C hCb
      have hFC : (A.componentFace C).uses e := (face_at_interior S ha _).mp haC
      have he : A.componentFace C = F := by
        by_contra hne
        have hBoth : b ∈ (A.componentFace C).boundary S ∩ F.boundary S := ⟨hbC, hb⟩
        rw [face_inter_of_shared_segment S e hne hFC hF] at hBoth
        exact hb' hBoth
      exact Or.inr ⟨C, he, hC hI⟩

end Paper2.ExtNT2016
