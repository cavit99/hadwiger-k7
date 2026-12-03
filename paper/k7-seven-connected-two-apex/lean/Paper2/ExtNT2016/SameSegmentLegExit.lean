module

public import Paper2.ExtNT2016.SameSegmentInnerLeg
import Paper2.ExtNT2016.AdjacentIntervalOrientation

/-! An escape from the sheltered segment to a later point on the
fixed leg gives a tripod with a shorter leg. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

private theorem splice_at_contact {u v w : V} {A : G.Walk u v} {B : G.Walk v w}
    (hA : A.IsPath) (hB : B.IsPath) (h : ∀ x ∈ A.support, x ∈ B.support → x = v) :
    (A.append B).IsPath := by
  apply (Walk.isPath_append A B).mpr
  refine ⟨hA, hB.tail, fun x hx hy => ?_⟩
  have he := h x hx (List.mem_of_mem_tail hy)
  have hnd := hB.support_nodup
  rw [← B.cons_tail_support, List.nodup_cons] at hnd
  exact hnd.1 (he ▸ hy)

theorem drop_at_append_contact {u v w : V} [DecidableEq V]
    (A : G.Walk u v) (B : G.Walk v w) (hA : A.IsPath)
    (hv : v ∈ (A.append B).support) : (A.append B).dropUntil v hv = B := by
  have ht : (A.append B).takeUntil v hv = A := by
    rw [Walk.takeUntil_append_of_mem_left A B A.end_mem_support]
    have he := A.take_spec A.end_mem_support
    have hn := ((hA.dropUntil A.end_mem_support).nil_iff_eq.mpr rfl).eq_nil
    rwa [hn, Walk.append_nil] at he
  have he := (A.append B).take_spec hv
  rw [ht] at he
  have hs := congrArg Walk.support he
  rw [Walk.support_append_eq_support_dropLast_append, Walk.support_append_eq_support_dropLast_append] at hs
  exact Walk.support_injective (List.append_cancel_left hs)

/-- Replacing the approach to the old leg with a path that first
meets it later gives a strictly shorter leg. -/
theorem SameSegmentTripod.exists_shorter_leg_of_replacement_prefix
    {e : LadderEdge} {rev : Bool} {d y : V}
    (T : SameSegmentTripod S e rev d)
    {k : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.shelters k.val)
    (hy : y ∈ T.leg.support) (hyr : y ≠ T.link.finish)
    (R : G.Walk ((directedPath S (e, rev)).getVert k.val) y) (hR : R.IsPath)
    (hOff : walkInterior R ⊆ S.carrier.vertsᶜ)
    (hFirst : Disjoint {w | w ∈ R.support} {w | w ∈ T.first.walk.support})
    (hLink : Disjoint {w | w ∈ R.support} {w | w ∈ T.link.walk.support})
    (hLeg : ∀ w ∈ R.support, w ≠ y → w ∉ T.leg.support) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.length < T.leg.length ∧ U.left = T.left ∧ U.right = T.right := by
  classical
  let p := directedPath S (e, rev)
  let x := p.getVert k.val
  let r := T.link.finish
  let L := T.leg
  let A := L.takeUntil y hy
  let B := L.dropUntil y hy
  have hLp : L.IsPath := T.second.isPath.dropUntil T.link_finish_mem_second
  have hAp : A.IsPath := hLp.takeUntil hy
  have hBp : B.IsPath := hLp.dropUntil hy
  have hLQ (z : V) (hz : z ∈ L.support) : z ∈ T.second.walk.support :=
    T.second.walk.support_dropUntil_subset_support T.link_finish_mem_second hz
  have hAL (z : V) (hz : z ∈ A.support) : z ∈ L.support := L.support_takeUntil_subset_support hy hz
  have hBL (z : V) (hz : z ∈ B.support) : z ∈ L.support := L.support_dropUntil_subset_support hy hz
  have hsplit : (A.append B).IsPath := by
    change ((L.takeUntil y hy).append (L.dropUntil y hy)).IsPath
    rw [Walk.take_spec]
    exact hLp
  have hAB (z : V) (hzA : z ∈ A.support) (hzB : z ∈ B.support) : z = y :=
    not_ne_iff.mp fun hne => hsplit.ne_of_mem_support_of_append hne hzA hzB rfl
  have hrB : r ∉ B.support := fun h => hyr (hAB r A.start_mem_support h).symm
  have hdA (h : d ≠ y) : d ∉ A.support :=
    Walk.endpoint_notMem_support_takeUntil hLp hy h
  have hqStart : p.getVert T.middle.val ∉ L.support := by
    intro h
    have h' := T.shelterCore_meets_leg (Or.inr (Or.inl T.secondPrefix.start_mem_support)) h
    rcases T.link.on_second with hr | hr
    · exact hr.2.1 h'.symm
    · exact T.outside_foot (h'.trans hr ▸ directedPath_getVert_mem_segment S (e, rev) T.middle.val)
  have hrD : r ≠ d := by
    intro he
    have hn := (hLp.nil_iff_eq.mpr he)
    exact hyr (List.mem_singleton.mp ((Walk.nil_iff_support_eq.mp hn) ▸ hy))
  have hLO (z : V) (hz : z ∈ L.support) (hzd : z ≠ d) : z ∉ S.carrier.verts :=
    T.second.internal_off z (hLQ z hz) (fun h => hqStart (h ▸ hz)) hzd
  have hp : p.IsPath := by
    cases rev with
    | false => exact S.isPath e
    | true => exact (S.path e).isPath_reverse_iff.mpr (S.isPath e)
  have hxE : x ∈ segmentVerts S e := directedPath_getVert_mem_segment S (e, rev) k.val
  have hxs : x ∈ S.carrier.verts := segment_subset S e hxE
  have hxd : x ≠ d := fun he => T.outside_foot (he ▸ hxE)
  have hxy : x ≠ y := by
    intro he
    by_cases hyd : y = d
    · exact hxd (he.trans hyd)
    · exact hLO y hy hyd (he ▸ hxs)
  let Q := R.append B
  have hQ : Q.IsPath := splice_at_contact hR hBp
    (fun z hz hzB => not_ne_iff.mp fun hne => hLeg z hz hne (hBL z hzB))
  have hInside : x ∈ S.interior e := by
    have hlo : 0 < k.val := (Nat.zero_le T.left.val).trans_lt hk.1
    have hhi : k.val < p.length := hk.2.trans_le (Nat.le_of_lt_succ T.right.isLt)
    have hp₀ : x ≠ S.vertex (DirectedSegment.start (e, rev)) := fun h =>
      hlo.ne' (((hp.getVert_eq_start_iff hhi.le).mp h))
    have hp₁ : x ≠ S.vertex (DirectedSegment.finish (e, rev)) := fun h =>
      hhi.ne (((hp.getVert_eq_end_iff hhi.le).mp h))
    cases rev
    · exact ⟨hxE, hp₀, hp₁⟩
    · exact ⟨hxE, hp₁, hp₀⟩
  have hNoEdge : ¬ S.carrier.Adj x d := by
    intro h
    rw [LadderSubdivision.carrier, Subgraph.iSup_adj] at h
    obtain ⟨f, hf⟩ := h
    have hxF : x ∈ segmentVerts S f :=
      (Walk.mem_verts_toSubgraph _).mp ((S.path f).toSubgraph.edge_vert hf)
    have hdF : d ∈ segmentVerts S f :=
      (Walk.mem_verts_toSubgraph _).mp ((S.path f).toSubgraph.edge_vert hf.symm)
    have hef : e = f := by
      by_contra hne
      exact (end_of_common_segments S hne hxE hxF).elim hInside.2.1 hInside.2.2
    exact T.outside_foot (hef.symm ▸ hdF)
  have hQoff (z : V) (hz : z ∈ Q.support) (hzx : z ≠ x) (hzd : z ≠ d) : z ∉ S.carrier.verts := by
    rcases (Walk.mem_support_append_iff R B).mp hz with hzR | hzB
    · by_cases h : z = y
      · exact hLO z (h.symm ▸ hy) hzd
      · exact hOff ⟨hzR, hzx, h⟩
    · exact hLO z (hBL z hzB) hzd
  let Q' : OffLadderPath S x d := ⟨Q, hQ, hxs, T.second.end_mem, fun h => hxd h.eq, hQoff,
    fun _ => hNoEdge⟩
  have hPQ : Disjoint {z | z ∈ T.first.walk.support} {z | z ∈ Q'.walk.support} := by
    apply Set.disjoint_left.mpr
    intro z hzP hzQ
    rcases (Walk.mem_support_append_iff R B).mp hzQ with hzR | hzB
    · exact Set.disjoint_left.mp hFirst hzR hzP
    · exact Set.disjoint_left.mp T.disjoint hzP (hLQ z (hBL z hzB))
  let M := T.link.walk.append A
  have hM : M.IsPath := splice_at_contact T.link.isPath hAp
    (fun z hz hzA => T.link.second_contact z hz (hLQ z (hAL z hzA)))
  have hMP (z : V) (hz : z ∈ M.support) (hzP : z ∈ T.first.walk.support) : z = T.link.start := by
    rcases (Walk.mem_support_append_iff T.link.walk A).mp hz with hz | hz
    · exact T.link.first_contact z hz hzP
    · exact (Set.disjoint_left.mp T.disjoint hzP (hLQ z (hAL z hz))).elim
  have hMQ (z : V) (hz : z ∈ M.support) (hzQ : z ∈ Q'.walk.support) : z = y := by
    rcases (Walk.mem_support_append_iff T.link.walk A).mp hz with hz | hz <;>
      rcases (Walk.mem_support_append_iff R B).mp hzQ with hR | hB
    · exact (Set.disjoint_left.mp hLink hR hz).elim
    · have hr := T.link.second_contact z hz (hLQ z (hBL z hB))
      have hz_eq : z = r := hr
      exact (hrB (by rw [← hz_eq]; exact hB)).elim
    · exact not_ne_iff.mp fun hne => hLeg z hR hne (hAL z hz)
    · exact hAB z hz hB
  have hyQ : y ∈ Q'.walk.support := (Walk.mem_support_append_iff R B).mpr (Or.inl R.end_mem_support)
  let M' : SameSegmentTripodLink T.first Q' := {
    start := T.link.start
    finish := y
    on_first := T.link.on_first
    on_second := by
      by_cases h : y = d
      · exact Or.inr h
      · exact Or.inl ⟨hyQ, hxy.symm, h⟩
    walk := M
    isPath := hM
    nontrivial := by
      intro hn
      have he := hn.length_eq_zero
      change (T.link.walk.append A).length = 0 at he
      rw [Walk.length_append] at he
      have hn' := Walk.not_nil_iff_lt_length.mp T.link.nontrivial
      omega
    avoids_carrier := by
      intro z hz hzy
      rcases (Walk.mem_support_append_iff T.link.walk A).mp hz with hz | hz
      · by_cases h : z = r
        · exact hLO z (h.symm ▸ L.start_mem_support) (h.trans_ne hrD)
        · exact T.link.avoids_carrier z hz h
      · exact hLO z (hAL z hz) (fun he => hdA (he.symm.trans_ne hzy) (he ▸ hz))
    first_contact := hMP
    second_contact := hMQ
  }
  let U : SameSegmentTripod S e rev d :=
    ⟨T.left, k, T.right, hk.1, hk.2, T.first, Q', T.outside_foot, hPQ, M'⟩
  have he : U.leg = B := drop_at_append_contact R B hR _
  have hsum := congrArg Walk.length (L.take_spec hy)
  change (A.append B).length = L.length at hsum
  rw [Walk.length_append] at hsum
  have hApos : 0 < A.length := Walk.not_nil_iff_lt_length.mp (fun h => hyr h.eq.symm)
  refine ⟨U, ?_, rfl, rfl⟩
  rw [he]
  change B.length < L.length
  omega

/-- An escape from a strictly sheltered segment vertex to a later
point of the leg gives a shorter leg. -/
theorem SameSegmentTripod.exists_shorter_leg_of_segment_contact {e : LadderEdge} {rev : Bool} {d y : V}
    (T : SameSegmentTripod S e rev d)
    {k : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.shelters k.val)
    (hy : y ∈ T.leg.support) (hyr : y ≠ T.link.finish)
    (R : G.Walk ((directedPath S (e, rev)).getVert k.val) y) (hR : R.IsPath)
    (hOff : walkInterior R ⊆ S.carrier.vertsᶜ)
    (hCore : ∀ w ∈ R.support, w ≠ (directedPath S (e, rev)).getVert k.val → w ∉ T.shelterCore)
    (hLeg : ∀ w ∈ R.support, w ≠ y → w ∉ T.leg.support) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.length < T.leg.length ∧ U.left = T.left ∧ U.right = T.right := by
  let p := directedPath S (e, rev)
  let x := p.getVert k.val
  have hp : p.IsPath := by
    cases rev
    · exact S.isPath e
    · exact (S.path e).isPath_reverse_iff.mpr (S.isPath e)
  have hxs : x ∈ S.carrier.verts := segment_subset S e (directedPath_getVert_mem_segment S (e, rev) k.val)
  have hxp : x ∉ T.first.walk.support := by
    intro hx
    have hx₀ : x ≠ p.getVert T.left.val := fun h => hk.1.ne'
      (hp.getVert_injOn (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ T.left.isLt) h)
    have hx₁ : x ≠ p.getVert T.right.val := fun h => hk.2.ne
      (hp.getVert_injOn (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ T.right.isLt) h)
    exact T.first.internal_off x hx hx₀ hx₁ hxs
  have hxr : x ≠ T.link.finish := by
    intro he
    apply hLeg x R.start_mem_support (he.trans_ne hyr.symm)
    rw [he]
    exact T.leg.start_mem_support
  have hxLink : x ∉ T.link.walk.support := fun h => T.link.avoids_carrier x h hxr hxs
  refine T.exists_shorter_leg_of_replacement_prefix hk hy hyr R hR hOff
    (Set.disjoint_left.mpr ?_) (Set.disjoint_left.mpr ?_) hLeg
  · intro w hw hwP
    by_cases he : w = x
    · exact hxp (by rw [← he]; exact hwP)
    · exact hCore w hw he (Or.inl hwP)
  · intro w hw hwL
    by_cases he : w = x
    · exact hxLink (by rw [← he]; exact hwL)
    · exact hCore w hw he (Or.inr (Or.inr hwL))

/-- An escape from the old inner path before the leg also gives
a shorter leg by recutting the inner approach at the contact. -/
theorem SameSegmentTripod.exists_shorter_leg_of_inner_contact {e : LadderEdge} {rev : Bool} {d x y : V}
    (T : SameSegmentTripod S e rev d) (hx : x ∈ T.secondPrefix.support)
    (hxr : x ≠ T.link.finish) (hxS : x ∉ S.carrier.verts)
    (hy : y ∈ T.leg.support) (hyr : y ≠ T.link.finish)
    (R : G.Walk x y) (hR : R.IsPath) (hOff : walkInterior R ⊆ S.carrier.vertsᶜ)
    (hCore : ∀ w ∈ R.support, w ≠ x → w ∉ T.shelterCore)
    (hLeg : ∀ w ∈ R.support, w ≠ y → w ∉ T.leg.support) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.length < T.leg.length ∧ U.left = T.left ∧ U.right = T.right := by
  obtain ⟨W, hW, hWOff, hWFirst, hWLink, hWLeg⟩ :=
    T.exists_replacement_prefix_of_inner_contact hx hxr hxS R hR hOff hCore hLeg
  exact T.exists_shorter_leg_of_replacement_prefix ⟨T.left_lt, T.right_lt⟩ hy hyr W hW hWOff
    hWFirst hWLink hWLeg

end Paper2.ExtNT2016
