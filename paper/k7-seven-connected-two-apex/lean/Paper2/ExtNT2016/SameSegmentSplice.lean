module

public import Paper2.ExtNT2016.SameSegmentGeometry
public import Paper2.ExtNT2016.SameSegmentTripod
import Paper2.ExtNT2016.FreeCell

/-! Splice the escape path into a cross whose feet lie on one segment. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- The four cyclic feet of two disjoint off-ladder paths, with an
arbitrary starting boundary index. -/
structure SameSegmentCyclicCross (S : LadderSubdivision G) (F : LadderFace)
    (o : Fin (F.boundaryList S).length) where
  q : Fin 4 → Fin (F.boundaryList S).length
  order : StrictMono (fun i => cycleOffset o (q i))
  first : OffLadderPath S ((F.boundaryList S).get (q 0)) ((F.boundaryList S).get (q 2))
  second : OffLadderPath S ((F.boundaryList S).get (q 1)) ((F.boundaryList S).get (q 3))
  disjoint : Disjoint {x | x ∈ first.walk.support} {x | x ∈ second.walk.support}

namespace SameSegmentCyclicCross

variable {F : LadderFace} {o : Fin (F.boundaryList S).length}

def foot (X : SameSegmentCyclicCross S F o) (i : Fin 4) : V := (F.boundaryList S).get (X.q i)

def inPatch (X : SameSegmentCyclicCross S F o) (A : FaceAllocation S) : Prop :=
  {x | x ∈ X.first.walk.support} ⊆ A.patchVerts F ∧ {x | x ∈ X.second.walk.support} ⊆ A.patchVerts F

def WeaklyFree (X : SameSegmentCyclicCross S F o) : Prop :=
  (∀ e, ¬ (X.foot 0 ∈ segmentVerts S e ∧ X.foot 2 ∈ segmentVerts S e)) ∧
    (∀ e, ¬ (X.foot 1 ∈ segmentVerts S e ∧ X.foot 3 ∈ segmentVerts S e))

end SameSegmentCyclicCross

/-- The exceptional escape in the three-feet case goes to a second
segment sharing one extreme old foot. The side records the order
of the new attachment and the fourth old foot around the face. -/
structure SameSegmentAdjacentEscape {F : LadderFace} {o : Fin (F.boundaryList S).length}
    (X : SameSegmentCyclicCross S F o) (A : FaceAllocation S) (e : LadderEdge) where
  edge : LadderEdge
  distinct : edge ≠ e
  index : Fin (F.boundaryList S).length
  goal_on : (F.boundaryList S).get index ∈ segmentVerts S edge
  goal_off : (F.boundaryList S).get index ∉ segmentVerts S e
  side :
    (X.foot 0 ∈ segmentVerts S edge ∧ cycleOffset o index < cycleOffset o (X.q 3)) ∨
    (X.foot 2 ∈ segmentVerts S edge ∧ cycleOffset o (X.q 3) < cycleOffset o index)
  start : V
  start_inside : start ∈ walkInterior X.first.walk
  walk : G.Walk start ((F.boundaryList S).get index)
  isPath : walk.IsPath
  off_ladder : ∀ y ∈ walk.support, y ≠ (F.boundaryList S).get index → y ∉ S.carrier.verts
  patch : {y | y ∈ walk.support} ⊆ A.patchVerts F
  first_only : ∀ y ∈ walk.support, y ∈ X.first.walk.support → y = start
  avoids_second : Disjoint {y | y ∈ walk.support} {y | y ∈ X.second.walk.support}
  component : LadderComponent S
  component_face : A.componentFace component = F
  first_in_component : walkInterior X.first.walk ⊆ componentVerts component
  first_start_attaches : X.foot 0 ∈ componentAttachments S component
  first_end_attaches : X.foot 2 ∈ componentAttachments S component
  foot_attaches : (F.boundaryList S).get index ∈ componentAttachments S component
  escape_in_component : ∀ y ∈ walk.support, y ≠ (F.boundaryList S).get index → y ∈ componentVerts component
  second_avoids_component : Disjoint (componentVerts component) {y | y ∈ X.second.walk.support}

def SameSegmentCyclicCross.reversePath {u v : V} (P : OffLadderPath S u v) : OffLadderPath S v u where
  walk := P.walk.reverse
  isPath := P.walk.isPath_reverse_iff.mpr P.isPath
  start_mem := P.end_mem
  end_mem := P.start_mem
  nontrivial := fun h => P.nontrivial (Walk.nil_reverse.mp h)
  internal_off := fun z hz huv hvu => P.internal_off z
    (List.mem_reverse.mp (P.walk.support_reverse ▸ hz)) hvu huv
  chord_if_short := fun h hc => P.chord_if_short (P.walk.length_reverse ▸ h) hc.symm

theorem SameSegmentCyclicCross.reversePath_support {u v : V} (P : OffLadderPath S u v) :
    {x | x ∈ (reversePath P).walk.support} = {x | x ∈ P.walk.support} := by
  ext x
  change x ∈ P.walk.reverse.support ↔ x ∈ P.walk.support
  rw [Walk.support_reverse, List.mem_reverse]

private abbrev reversed := @SameSegmentCyclicCross.reversePath V G S
private abbrev reversed_support := @SameSegmentCyclicCross.reversePath_support V G S

private theorem reversed_interior {u v : V} (P : OffLadderPath S u v) :
    walkInterior (reversed P).walk = walkInterior P.walk := by
  ext x
  change (x ∈ P.walk.reverse.support ∧ x ≠ v ∧ x ≠ u) ↔ (x ∈ P.walk.support ∧ x ≠ u ∧ x ≠ v)
  rw [Walk.support_reverse, List.mem_reverse]
  exact and_congr_right' and_comm

private theorem segment_middle_interior (S : LadderSubdivision G) (e : LadderEdge)
    (rev : Bool) {j : ℕ} (h₀ : 0 < j) (h₁ : j < (directedPath S (e, rev)).length) :
    (directedPath S (e, rev)).getVert j ∈ S.interior e := by
  have interior (k : ℕ) (hk₀ : 0 < k) (hk₁ : k < (S.path e).length) :
      (S.path e).getVert k ∈ S.interior e :=
    ⟨(S.path e).getVert_mem_support _,
      fun h => hk₀.ne' (((S.isPath e).getVert_eq_start_iff hk₁.le).mp h),
      fun h => hk₁.ne (((S.isPath e).getVert_eq_end_iff hk₁.le).mp h)⟩
  cases rev with
  | false => exact interior j h₀ h₁
  | true =>
    change j < (S.path e).reverse.length at h₁
    rw [Walk.length_reverse] at h₁
    change (S.path e).reverse.getVert j ∈ S.interior e
    rw [Walk.getVert_reverse]
    exact interior _ (by omega) (by omega)

private theorem splice_initial_path {u v x z : V} (P : OffLadderPath S u v)
    (hx : x ∈ walkInterior P.walk) (hz : z ∈ S.carrier.verts)
    (R : G.Walk x z) (hR : R.IsPath)
    (hOff : ∀ y ∈ R.support, y ≠ z → y ∉ S.carrier.verts)
    (hMeet : ∀ y ∈ R.support, y ∈ P.walk.support → y = x) :
    ∃ Q : OffLadderPath S u z, {y | y ∈ Q.walk.support} ⊆
      {y | y ∈ P.walk.support} ∪ {y | y ∈ R.support} := by
  classical
  let U := P.walk.takeUntil x hx.1
  have hU : U.IsPath := P.isPath.takeUntil hx.1
  have hUn : ¬ U.Nil := fun h => hx.2.1 h.eq.symm
  have hRn : ¬ R.Nil := fun h => P.internal_off x hx.1 hx.2.1 hx.2.2 (h.eq.symm ▸ hz)
  have hUv : v ∉ U.support := Walk.endpoint_notMem_support_takeUntil P.isPath hx.1 hx.2.2.symm
  have hsub (y : V) (hy : y ∈ U.support) : y ∈ P.walk.support :=
    P.walk.support_takeUntil_subset_support hx.1 hy
  have hd : U.support.dropLast.Disjoint R.support := by
    intro y hy hyR
    have hEq := U.dropLast_support_concat
    have hyU : y ∈ U.support := by rw [← hEq]; exact List.mem_append_left _ hy
    have he := hMeet y hyR (hsub y hyU)
    have hN := hU.support_nodup
    rw [← hEq] at hN
    exact List.disjoint_of_nodup_append hN hy (List.mem_singleton.mpr he)
  let W := U.append R
  have hl : 1 < W.length := by
    change 1 < (U.append R).length
    rw [Walk.length_append]
    have hu := Nat.pos_of_ne_zero (fun he => hUn (Walk.length_eq_zero_iff.mp he))
    have hr := Nat.pos_of_ne_zero (fun he => hRn (Walk.length_eq_zero_iff.mp he))
    omega
  have hW : W.IsPath := (Walk.isPath_append' U R).mpr ⟨hU.dropLast, hR, hd⟩
  have hOff' (y : V) (hy : y ∈ W.support) (hyu : y ≠ u) (hyz : y ≠ z) :
      y ∉ S.carrier.verts := by
    rcases (Walk.mem_support_append_iff U R).mp hy with hyU | hyR
    · exact P.internal_off y (hsub y hyU) hyu (fun he => hUv (he ▸ hyU))
    · exact hOff y hyR hyz
  refine ⟨⟨W, hW, P.start_mem, hz, fun h => ?_, hOff', fun h => by omega⟩, ?_⟩
  · have := h.length_eq_zero
    omega
  · intro y hy
    exact ((Walk.mem_support_append_iff U R).mp hy).imp (hsub y) id

/-- Starting with all four feet on the segment, the rigid bridge
escape yields another allocated cross with exactly three consecutive
feet on that segment. -/
theorem sameSegment_splice_four_feet {F : LadderFace} {o : Fin (F.boundaryList S).length}
    (X : SameSegmentCyclicCross S F o) (A : FaceAllocation S) (hPatch : X.inPatch A)
    (e : LadderEdge) (len : ℕ)
    (hInterval : ∀ q, (F.boundaryList S).get q ∈ segmentVerts S e ↔ cycleOffset o q ≤ len)
    (hAll : ∀ i, X.foot i ∈ segmentVerts S e)
    (hr : ∀ C : LadderComponent S, RigidFeet S (componentAttachments S C))
    (hchord : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S {u, v}) :
    ∃ Y : SameSegmentCyclicCross S F o, Y.inPatch A ∧
      Y.foot 0 ∈ segmentVerts S e ∧ Y.foot 1 ∈ segmentVerts S e ∧
      Y.foot 2 ∈ segmentVerts S e ∧ Y.foot 3 ∉ segmentVerts S e := by
  obtain ⟨z, hzF, hzE, x, hx, R, hR, hOff, hRpatch, hContact⟩ :=
    sameSegment_four_feet_escape A F X.first X.second e (hAll 0) (hAll 1) (hAll 2) (hAll 3)
      hr (fun _ _ h => hchord h) (fun _ hy => hPatch.1 hy.1)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((F.mem_boundaryList S z).mpr hzF)
  have hzS := F.boundary_subset S hzF
  have hjlt : len < cycleOffset o j := by
    apply lt_of_not_ge
    intro h
    exact hzE (hj ▸ (hInterval j).mpr h)
  have hlt (i : Fin 4) : cycleOffset o (X.q i) < cycleOffset o j :=
    ((hInterval (X.q i)).mp (hAll i)).trans_lt hjlt
  rcases hx with hx | hx
  · let P := reversed X.first
    have hxP : x ∈ walkInterior P.walk := (reversed_interior X.first).symm ▸ hx
    obtain ⟨T, hT⟩ := splice_initial_path P hxP hzS R hR hOff (by
      intro y hy hyP
      change y ∈ X.first.walk.reverse.support at hyP
      rw [Walk.support_reverse, List.mem_reverse] at hyP
      exact hContact y hy (Or.inl hyP))
    let q : Fin 4 → Fin (F.boundaryList S).length := ![X.q 1, X.q 2, X.q 3, j]
    have hq : StrictMono fun i => cycleOffset o (q i) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact X.order (show (1 : Fin 4) < 2 by decide)
      · exact X.order (show (2 : Fin 4) < 3 by decide)
      · exact hlt 3
    let T' : OffLadderPath S (X.foot 2) ((F.boundaryList S).get j) := hj.symm ▸ T
    have hTs : T'.walk.support = T.walk.support := T.support_transport rfl hj.symm
    have hTsub : {y | y ∈ T'.walk.support} ⊆
        {y | y ∈ X.first.walk.support} ∪ {y | y ∈ R.support} := by
      rw [hTs, ← reversed_support X.first]
      exact hT
    have hpair : Disjoint {y | y ∈ X.second.walk.support} {y | y ∈ T'.walk.support} := by
      apply Set.disjoint_left.mpr
      intro y hyQ hyT
      rcases hTsub hyT with hyP | hyR
      · exact Set.disjoint_left.mp X.disjoint hyP hyQ
      · have he := hContact y hyR (Or.inr hyQ)
        exact Set.disjoint_left.mp X.disjoint hx.1 (he ▸ hyQ)
    let Y : SameSegmentCyclicCross S F o := ⟨q, hq, X.second, T', hpair⟩
    exact ⟨Y, ⟨hPatch.2, hTsub.trans (union_subset hPatch.1 hRpatch)⟩,
      hAll 1, hAll 2, hAll 3, fun h => hzE (hj ▸ h)⟩
  · obtain ⟨T, hT⟩ := splice_initial_path X.second hx hzS R hR hOff
      (fun y hy hyQ => hContact y hy (Or.inr hyQ))
    let q : Fin 4 → Fin (F.boundaryList S).length := ![X.q 0, X.q 1, X.q 2, j]
    have hq : StrictMono fun i => cycleOffset o (q i) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact X.order (show (0 : Fin 4) < 1 by decide)
      · exact X.order (show (1 : Fin 4) < 2 by decide)
      · exact hlt 2
    let T' : OffLadderPath S (X.foot 1) ((F.boundaryList S).get j) := hj.symm ▸ T
    have hTs : T'.walk.support = T.walk.support := T.support_transport rfl hj.symm
    have hTsub : {y | y ∈ T'.walk.support} ⊆
        {y | y ∈ X.second.walk.support} ∪ {y | y ∈ R.support} := by
      rw [hTs]
      exact hT
    have hpair : Disjoint {y | y ∈ X.first.walk.support} {y | y ∈ T'.walk.support} := by
      apply Set.disjoint_left.mpr
      intro y hyP hyT
      rcases hTsub hyT with hyQ | hyR
      · exact Set.disjoint_left.mp X.disjoint hyP hyQ
      · have he := hContact y hyR (Or.inl hyP)
        exact Set.disjoint_left.mp X.disjoint (he ▸ hyP) hx.1
    let Y : SameSegmentCyclicCross S F o := ⟨q, hq, X.first, T', hpair⟩
    exact ⟨Y, ⟨hPatch.1, hTsub.trans (union_subset hPatch.2 hRpatch)⟩,
      hAll 0, hAll 1, hAll 2, fun h => hzE (hj ▸ h)⟩

/-- On an oriented face segment with three consecutive feet, rigidity
gives a tripod, a weakly free allocated cross, or the exceptional
escape onto a segment sharing an extreme foot. -/
theorem sameSegment_splice_three_feet {F : LadderFace} {o : Fin (F.boundaryList S).length}
    (X : SameSegmentCyclicCross S F o) (A : FaceAllocation S) (hPatch : X.inPatch A)
    (e : LadderEdge) (rev : Bool)
    (hGet : ∀ j ≤ (directedPath S (e, rev)).length,
      (F.boundaryList S).get (cycleAdvance o j) = (directedPath S (e, rev)).getVert j)
    (hInterval : ∀ q, (F.boundaryList S).get q ∈ segmentVerts S e ↔
      cycleOffset o q ≤ (directedPath S (e, rev)).length)
    (ha : X.foot 0 ∈ segmentVerts S e) (hb : X.foot 1 ∈ segmentVerts S e)
    (hc : X.foot 2 ∈ segmentVerts S e) (hd : X.foot 3 ∉ segmentVerts S e)
    (hr : ∀ C : LadderComponent S, RigidFeet S (componentAttachments S C))
    (hchord : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S {u, v}) :
    Nonempty (SameSegmentTripodLink X.first X.second) ∨
      (∃ Y : SameSegmentCyclicCross S F o, Y.inPatch A ∧ Y.WeaklyFree) ∨
      Nonempty (SameSegmentAdjacentEscape X A e) := by
  classical
  rcases sameSegment_three_feet_transition A F X.first X.second e ha hb hc X.disjoint
    hr (fun _ _ h => hchord h) (fun _ h => hPatch.1 h.1) with hTrip |
    ⟨z, hzF, hzE, hzd, x, hx, R, hR, hOff, hRpatch, hMeet, hdj, C, hF, hPC, hca, hcc, hzC, hRC, hCQ⟩
  · exact Or.inl hTrip
  let d (i : Fin 4) := cycleOffset o (X.q i)
  let p := directedPath S (e, rev)
  have hbI : X.foot 1 ∈ S.interior e := by
    have h₀ : 0 < d 1 := lt_of_le_of_lt (Nat.zero_le (d 0))
      (X.order (show (0 : Fin 4) < 1 by decide))
    have h₂ : d 2 ≤ p.length := (hInterval (X.q 2)).mp hc
    have h₁ : d 1 < p.length := (X.order (show (1 : Fin 4) < 2 by decide)).trans_le h₂
    have h := hGet (d 1) h₁.le
    rw [show cycleAdvance o (d 1) = X.q 1 from cycleAdvance_offset _ _] at h
    change (F.boundaryList S).get (X.q 1) ∈ S.interior e
    exact h.symm ▸ segment_middle_interior S e rev h₀ h₁
  have hbd (f : LadderEdge) :
      ¬ (X.foot 1 ∈ segmentVerts S f ∧ X.foot 3 ∈ segmentVerts S f) := by
    rintro ⟨hbf, hdf⟩
    by_cases he : e = f
    · exact hd (he.symm ▸ hdf)
    · exact (end_of_common_segments S he hb hbf).elim hbI.2.1 hbI.2.2
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((F.mem_boundaryList S z).mpr hzF)
  have hlenz : p.length < cycleOffset o j := by
    apply lt_of_not_ge
    intro h
    exact hzE (hj ▸ (hInterval j).mpr h)
  have hne : cycleOffset o j ≠ d 3 := by
    intro he
    have he' : j = X.q 3 := by
      rw [← cycleAdvance_offset o j, he, cycleAdvance_offset]
    exact hzd (hj.symm.trans (congrArg (F.boundaryList S).get he'))
  let W : G.Walk x ((F.boundaryList S).get j) := R.copy rfl hj.symm
  have hWs : W.support = R.support := Walk.support_copy _ _ _
  have hWOff (y : V) (hy : y ∈ W.support) (hyz : y ≠ (F.boundaryList S).get j) :
      y ∉ S.carrier.verts := hOff y (hWs ▸ hy) (fun he => hyz (he.trans hj.symm))
  have hWpatch : {y | y ∈ W.support} ⊆ A.patchVerts F := by rw [hWs]; exact hRpatch
  have hRW : W.IsPath := (Walk.isPath_def _).mpr (hWs.symm ▸ hR.support_nodup)
  have hjS : (F.boundaryList S).get j ∈ S.carrier.verts := hj.symm ▸ F.boundary_subset S hzF
  have hMeetW (y : V) (hy : y ∈ W.support) (hyP : y ∈ X.first.walk.support) : y = x :=
    hMeet y (hWs ▸ hy) hyP
  have hWC (y : V) (hy : y ∈ W.support) (hne : y ≠ (F.boundaryList S).get j) :
      y ∈ componentVerts C := hRC y (hWs ▸ hy) (fun h => hne (h.trans hj.symm))
  have hWd : Disjoint {y | y ∈ W.support} {y | y ∈ X.second.walk.support} := by
    rw [hWs]
    exact hdj
  have hgoalOff : (F.boundaryList S).get j ∉ segmentVerts S e := fun h => hzE (hj ▸ h)
  suffices h : (∃ Y : SameSegmentCyclicCross S F o, Y.inPatch A ∧ Y.WeaklyFree) ∨
      Nonempty (SameSegmentAdjacentEscape X A e) from Or.inr h
  rcases lt_or_gt_of_ne hne with hzBefore | hzAfter
  · by_cases hweak : ∀ f, ¬ (X.foot 0 ∈ segmentVerts S f ∧ (F.boundaryList S).get j ∈ segmentVerts S f)
    · obtain ⟨T, hT⟩ := splice_initial_path X.first hx hjS W hRW hWOff hMeetW
      let q : Fin 4 → Fin (F.boundaryList S).length := ![X.q 0, X.q 1, j, X.q 3]
      have hq : StrictMono fun i => cycleOffset o (q i) := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i
        · exact X.order (show (0 : Fin 4) < 1 by decide)
        · exact ((hInterval (X.q 1)).mp hb).trans_lt hlenz
        · exact hzBefore
      have hTd : Disjoint ({y | y ∈ X.first.walk.support} ∪ {y | y ∈ W.support})
          {y | y ∈ X.second.walk.support} := disjoint_union_left.mpr ⟨X.disjoint, hWd⟩
      let Y : SameSegmentCyclicCross S F o := ⟨q, hq, T, X.second, hTd.mono_left hT⟩
      exact Or.inl ⟨Y, ⟨hT.trans (union_subset hPatch.1 hWpatch), hPatch.2⟩, hweak, hbd⟩
    · push Not at hweak
      obtain ⟨f, hf, hzf⟩ := hweak
      exact Or.inr ⟨⟨f, fun he => hgoalOff (he ▸ hzf), j, hzf, hgoalOff,
        Or.inl ⟨hf, hzBefore⟩, x, hx, W, hRW, hWOff, hWpatch, hMeetW, hWd,
        C, hF, hPC, hca, hcc, hj.symm ▸ hzC, hWC, hCQ⟩⟩
  · by_cases hweak : ∀ f, ¬ (X.foot 2 ∈ segmentVerts S f ∧ (F.boundaryList S).get j ∈ segmentVerts S f)
    · let P := reversed X.first
      have hxP : x ∈ walkInterior P.walk := (reversed_interior X.first).symm ▸ hx
      obtain ⟨T, hT⟩ := splice_initial_path P hxP hjS W hRW hWOff
        (by
          intro y hy hyP
          change y ∈ X.first.walk.reverse.support at hyP
          rw [Walk.support_reverse, List.mem_reverse] at hyP
          exact hMeetW y hy hyP)
      have hTsub : {y | y ∈ T.walk.support} ⊆
          {y | y ∈ X.first.walk.support} ∪ {y | y ∈ W.support} := by
        rw [← reversed_support X.first]
        exact hT
      let q : Fin 4 → Fin (F.boundaryList S).length := ![X.q 1, X.q 2, X.q 3, j]
      have hq : StrictMono fun i => cycleOffset o (q i) := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i
        · exact X.order (show (1 : Fin 4) < 2 by decide)
        · exact X.order (show (2 : Fin 4) < 3 by decide)
        · exact hzAfter
      have hTd : Disjoint ({y | y ∈ X.first.walk.support} ∪ {y | y ∈ W.support})
          {y | y ∈ X.second.walk.support} := disjoint_union_left.mpr ⟨X.disjoint, hWd⟩
      let Y : SameSegmentCyclicCross S F o := ⟨q, hq, X.second, T, (hTd.mono_left hTsub).symm⟩
      exact Or.inl ⟨Y, ⟨hPatch.2, hTsub.trans (union_subset hPatch.1 hWpatch)⟩, hbd, hweak⟩
    · push Not at hweak
      obtain ⟨f, hf, hzf⟩ := hweak
      exact Or.inr ⟨⟨f, fun he => hgoalOff (he ▸ hzf), j, hzf, hgoalOff,
        Or.inr ⟨hf, hzAfter⟩, x, hx, W, hRW, hWOff, hWpatch, hMeetW, hWd,
        C, hF, hPC, hca, hcc, hj.symm ▸ hzC, hWC, hCQ⟩⟩

end Paper2.ExtNT2016
