module

public import Paper2.ExtNT2016.SameSegmentSplice
public import Paper2.ExtNT2016.AdjacentIntervalOrientation

/-! The adjacent-segment exception in the same-segment splice. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {F : LadderFace}

private theorem cycle_advance_full {n : ℕ} (q : Fin n) : cycleAdvance q n = q := by
  apply Fin.ext
  simp [cycleAdvance, Nat.mod_eq_of_lt q.isLt]

private theorem initial_interval_foot {o : Fin (F.boundaryList S).length}
    (X : SameSegmentCyclicCross S F o) {e : LadderEdge} {rev : Bool} {v : LadderVertex} {i : Fin 4}
    (hGet : ∀ j ≤ (directedPath S (e, rev)).length,
      (F.boundaryList S).get (cycleAdvance o j) = (directedPath S (e, rev)).getVert j)
    (h : X.foot i = S.vertex v) (hv : DirectedSegment.start (e, rev) = v) : X.q i = o := by
  apply List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)
  have he := hGet 0 (Nat.zero_le _)
  rw [cycleAdvance_zero, Walk.getVert_zero, hv] at he
  exact h.trans he.symm

private theorem final_interval_foot {o : Fin (F.boundaryList S).length}
    (X : SameSegmentCyclicCross S F o) {e : LadderEdge} {rev : Bool} {v : LadderVertex} {i : Fin 4}
    (hGet : ∀ j ≤ (directedPath S (e, rev)).length,
      (F.boundaryList S).get (cycleAdvance o j) = (directedPath S (e, rev)).getVert j)
    (h : X.foot i = S.vertex v) (hv : DirectedSegment.finish (e, rev) = v) :
    X.q i = cycleAdvance o (directedPath S (e, rev)).length := by
  apply List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)
  have he := hGet _ le_rfl
  rw [Walk.getVert_length] at he
  exact h.trans ((he.trans (congrArg S.vertex hv)).symm)

private theorem meeting_segment_branch (S : LadderSubdivision G) {e f : LadderEdge} {x : V}
    (hef : e ≠ f) (he : x ∈ segmentVerts S e) (hf : x ∈ segmentVerts S f) :
    ∃ v : LadderVertex, x = S.vertex v ∧ e.incidentTo v ∧ f.incidentTo v := by
  rcases end_of_common_segments S hef he hf with rfl | rfl
  · exact ⟨_, rfl, Or.inl rfl, (branch_on_edge S e.start f).mp hf⟩
  · exact ⟨_, rfl, Or.inr rfl, (branch_on_edge S e.finish f).mp hf⟩

/-- The fourth old foot and the escape foot lie on the same adjacent
segment in the exceptional splice, including when the old segment
straddles the boundary list seam. -/
theorem SameSegmentAdjacentEscape.fourth_on_edge {o : Fin (F.boundaryList S).length}
    {X : SameSegmentCyclicCross S F o} {A : FaceAllocation S} {e : LadderEdge}
    (E : SameSegmentAdjacentEscape X A e) (rev : Bool)
    (hGet : ∀ j ≤ (directedPath S (e, rev)).length,
      (F.boundaryList S).get (cycleAdvance o j) = (directedPath S (e, rev)).getVert j)
    (hInterval : ∀ j, (F.boundaryList S).get j ∈ segmentVerts S e ↔
      cycleOffset o j ≤ (directedPath S (e, rev)).length)
    (hlen : (directedPath S (e, rev)).length < (F.boundaryList S).length)
    (ha : X.foot 0 ∈ segmentVerts S e) (hc : X.foot 2 ∈ segmentVerts S e)
    (hd : X.foot 3 ∉ segmentVerts S e) : X.foot 3 ∈ segmentVerts S E.edge := by
  let p := directedPath S (e, rev)
  let n := (F.boundaryList S).length
  have hF (j : Fin n) : (F.boundaryList S).get j ∈ F.boundary S :=
    (F.mem_boundaryList S _).mp (List.get_mem _ _)
  have hsep (i : Fin 4) (hi : X.foot i ∈ segmentVerts S e)
      (hfi : X.foot i ∈ segmentVerts S E.edge) : F.uses E.edge :=
    face_uses_edge_of_two_feet S F _ (fun h : X.foot i = (F.boundaryList S).get E.index =>
      E.goal_off (h ▸ hi))
      (hF _) (hF _) hfi E.goal_on
  have h₂ : cycleOffset o (X.q 2) ≤ p.length := (hInterval _).mp hc
  have hd' : p.length < cycleOffset o (X.q 3) := lt_of_not_ge (fun h => hd ((hInterval _).mpr h))
  have h₀₂ : cycleOffset o (X.q 0) < cycleOffset o (X.q 2) :=
    X.order (show (0 : Fin 4) < 2 by decide)
  have hp : 0 < p.length := Walk.not_nil_iff_lt_length.mp (directedPath_nonnil S (e, rev))
  rcases E.side with ⟨hfa, hzd⟩ | ⟨hfc, hdz⟩
  · obtain ⟨v, hv, hev, hfv⟩ := meeting_segment_branch S E.distinct.symm ha hfa
    obtain ⟨r, t, hlt, hGet', hInterval'⟩ :=
      exists_face_segment_interval S F E.edge (hsep 0 ha hfa)
    let q := directedPath S (E.edge, r)
    have hor := face_intervals_meet_orientation S F E.distinct.symm hev hfv rev r o t hGet hGet'
    have hor' := hor.resolve_left fun h => by
      have hz := congrArg (cycleOffset o) (final_interval_foot X hGet hv h.1)
      rw [cycleOffset_advance o hlen] at hz
      change cycleOffset o (X.q 2) ≤ p.length at h₂
      change cycleOffset o (X.q 0) = p.length at hz
      omega
    have hjoin : q.getVert q.length = p.getVert 0 := by
      rw [Walk.getVert_length, Walk.getVert_zero, hor'.1, hor'.2]
    obtain ⟨ht, _⟩ := face_intervals_align S F E.distinct r rev t o hGet' hGet hjoin hlt
    let k := cycleOffset t E.index
    have hk : k < q.length := by
      have hkle : k ≤ q.length := (hInterval' _).mp E.goal_on
      apply lt_of_le_of_ne hkle
      intro he
      have hi : E.index = o :=
        (cycleAdvance_offset t E.index).symm.trans ((congrArg (cycleAdvance t) he).trans ht)
      have hx : X.q 0 = o := initial_interval_foot X hGet hv hor'.2
      exact E.goal_off ((congrArg (F.boundaryList S).get (hx.trans hi.symm)) ▸ ha)
    have hrot : cycleAdvance o (n - q.length) = t := by
      calc
        cycleAdvance o (n - q.length) = cycleAdvance (cycleAdvance t q.length) (n - q.length) :=
          congrArg (fun v => cycleAdvance v (n - q.length)) ht.symm
        _ = cycleAdvance t (q.length + (n - q.length)) := cycleAdvance_add _ _ _
        _ = cycleAdvance t n := congrArg (cycleAdvance t) (Nat.add_sub_of_le hlt.le)
        _ = t := cycle_advance_full t
    have hzv : cycleOffset o E.index = n - q.length + k := by
      have hp' : n - q.length + k < n := by
        change q.length < n at hlt
        omega
      have hi : cycleAdvance o (n - q.length + k) = E.index := by
        rw [← cycleAdvance_add, hrot, cycleAdvance_offset]
      rw [← hi, cycleOffset_advance o hp']
    let d := cycleOffset o (X.q 3)
    have hdlt : d < n := cycleOffset_lt _ _
    have hdlo : n - q.length ≤ d := by
      change cycleOffset o E.index < d at hzd
      omega
    let j := d - (n - q.length)
    have hj : j ≤ q.length := by
      change q.length < n at hlt
      dsimp only [j]
      omega
    have hidx : cycleAdvance t j = X.q 3 := by
      rw [← hrot, cycleAdvance_add, show n - q.length + j = d from Nat.add_sub_of_le hdlo,
        cycleAdvance_offset]
    have hdidx : cycleOffset t (X.q 3) = j := hidx ▸ cycleOffset_advance t (hj.trans_lt hlt)
    exact (hInterval' _).mpr (hdidx.symm ▸ hj)
  · obtain ⟨v, hv, hev, hfv⟩ := meeting_segment_branch S E.distinct.symm hc hfc
    obtain ⟨r, t, hlt, hGet', _⟩ :=
      exists_face_segment_interval S F E.edge (hsep 2 hc hfc)
    let q := directedPath S (E.edge, r)
    have hor := face_intervals_meet_orientation S F E.distinct.symm hev hfv rev r o t hGet hGet'
    have hor' := hor.resolve_right fun h => by
      have hz := congrArg (cycleOffset o) (initial_interval_foot X hGet hv h.2)
      have ho : cycleOffset o o = 0 :=
        (congrArg (cycleOffset o) (cycleAdvance_zero o)).symm.trans
          (cycleOffset_advance o (Nat.zero_lt_of_lt o.isLt))
      rw [ho] at hz
      omega
    have hjoin : p.getVert p.length = q.getVert 0 := by
      rw [Walk.getVert_length, Walk.getVert_zero, hor'.1, hor'.2]
    obtain ⟨ht, hbound⟩ := face_intervals_align S F E.distinct.symm rev r o t hGet hGet' hjoin hlen
    have hI (j : Fin n) := face_second_interval_iff S F E.edge r o t j p.length ht hbound hGet'
    have hgoal := (hI E.index).mp E.goal_on
    exact (hI (X.q 3)).mpr ⟨hd'.le, hdz.le.trans hgoal.2⟩

end Paper2.ExtNT2016
