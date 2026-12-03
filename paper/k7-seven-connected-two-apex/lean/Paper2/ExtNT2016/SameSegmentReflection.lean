module

public import Paper2.ExtNT2016.SameSegmentOutward
import Paper2.ExtNT2016.AdjacentIntervalOrientation
import Paper2.ExtNT2016.FreeCell

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

theorem directedPath_flip_length (S : LadderSubdivision G) (e : LadderEdge) (rev : Bool) :
    (directedPath S (e, !rev)).length = (directedPath S (e, rev)).length := by
  cases rev
  · exact (S.path e).length_reverse
  · exact (S.path e).length_reverse.symm

theorem directedPath_flip_getVert (S : LadderSubdivision G) (e : LadderEdge) (rev : Bool) {j : ℕ}
    (hj : j ≤ (directedPath S (e, rev)).length) :
    (directedPath S (e, !rev)).getVert ((directedPath S (e, rev)).length - j) =
      (directedPath S (e, rev)).getVert j := by
  cases rev
  · change (S.path e).reverse.getVert ((S.path e).length - j) = (S.path e).getVert j
    change j ≤ (S.path e).length at hj
    rw [Walk.getVert_reverse, Nat.sub_sub_self hj]
  · change (S.path e).getVert ((S.path e).reverse.length - j) = (S.path e).reverse.getVert j
    rw [Walk.length_reverse, Walk.getVert_reverse]

private theorem dropUntil_support_of_support_eq {a b c d x : V} [DecidableEq V]
    {P : G.Walk a b} {Q : G.Walk c d} (he : P.support = Q.support)
    (hp : x ∈ P.support) (hq : x ∈ Q.support) :
    (P.dropUntil x hp).support = (Q.dropUntil x hq).support := by
  have hl : P.length = Q.length := by
    have hh := congrArg List.length he
    rw [Walk.length_support, Walk.length_support] at hh
    omega
  simp only [Walk.dropUntil_eq_drop, Walk.support_copy, Walk.drop_support_eq_support_drop_min, he, hl]

private theorem takeUntil_support_of_support_eq {a b c d x : V} [DecidableEq V]
    {P : G.Walk a b} {Q : G.Walk c d} (he : P.support = Q.support)
    (hp : x ∈ P.support) (hq : x ∈ Q.support) :
    (P.takeUntil x hp).support = (Q.takeUntil x hq).support := by
  simp only [Walk.takeUntil_eq_take, Walk.support_copy, Walk.support_take, he]

namespace SameSegmentTripod

/-- Reverse the direction used to index the segment, preserving the
inner approach and the fixed leg. -/
theorem exists_reflected {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d) :
    ∃ U : SameSegmentTripod S e (!rev) d,
      let n := (directedPath S (e, rev)).length
      U.left.val = n - T.right.val ∧ U.middle.val = n - T.middle.val ∧ U.right.val = n - T.left.val ∧
      U.leg.support = T.leg.support ∧ walkInterior U.first.walk = walkInterior T.first.walk ∧
      U.secondPrefix.support = T.secondPrefix.support ∧
      U.link.walk.dropLast.support = T.link.walk.dropLast.support ∧ U.shelterCore = T.shelterCore := by
  classical
  let n := (directedPath S (e, rev)).length
  let p := directedPath S (e, rev)
  let q := directedPath S (e, !rev)
  have hl : q.length = n := directedPath_flip_length S e rev
  let ρ (j : Fin (n + 1)) : Fin (q.length + 1) :=
    ⟨n - j.val, Nat.lt_succ_of_le ((Nat.sub_le n _).trans hl.ge)⟩
  have hρ (j : Fin (n + 1)) : q.getVert (ρ j).val = p.getVert j.val :=
    directedPath_flip_getVert S e rev (Nat.le_of_lt_succ j.isLt)
  have hlt {j k : Fin (n + 1)} (hjk : j < k) : ρ k < ρ j := by
    change j.val < k.val at hjk
    change n - k.val < n - j.val
    have hj := j.isLt
    have hk := k.isLt
    omega
  let P : OffLadderPath S (q.getVert (ρ T.right).val) (q.getVert (ρ T.left).val) :=
    (hρ T.right).symm ▸ (hρ T.left).symm ▸ SameSegmentCyclicCross.reversePath T.first
  let Q : OffLadderPath S (q.getVert (ρ T.middle).val) d := (hρ T.middle).symm ▸ T.second
  have hP : P.walk.support = T.first.walk.support.reverse :=
    ((SameSegmentCyclicCross.reversePath T.first).support_transport (hρ T.right).symm
      (hρ T.left).symm).trans (Walk.support_reverse _)
  have hQ : Q.walk.support = T.second.walk.support :=
    T.second.support_transport (hρ T.middle).symm rfl
  have hpI : walkInterior P.walk = walkInterior T.first.walk := by
    ext x
    change (x ∈ P.walk.support ∧ x ≠ q.getVert (ρ T.right).val ∧ x ≠ q.getVert (ρ T.left).val) ↔
      (x ∈ T.first.walk.support ∧ x ≠ p.getVert T.left.val ∧ x ≠ p.getVert T.right.val)
    rw [hP, List.mem_reverse, hρ, hρ, and_comm (a := x ≠ p.getVert T.right.val)]
  have hqI : walkInterior Q.walk = walkInterior T.second.walk := by
    ext x
    change (x ∈ Q.walk.support ∧ x ≠ q.getVert (ρ T.middle).val ∧ x ≠ d) ↔
      (x ∈ T.second.walk.support ∧ x ≠ p.getVert T.middle.val ∧ x ≠ d)
    rw [hQ, hρ]
  let L : SameSegmentTripodLink P Q := {
    start := T.link.start
    finish := T.link.finish
    on_first := hpI.symm ▸ T.link.on_first
    on_second := hqI.symm ▸ T.link.on_second
    walk := T.link.walk
    isPath := T.link.isPath
    nontrivial := T.link.nontrivial
    avoids_carrier := T.link.avoids_carrier
    first_contact := fun x hx hm => T.link.first_contact x hx (List.mem_reverse.mp (hP ▸ hm))
    second_contact := fun x hx hm => T.link.second_contact x hx (hQ ▸ hm)
  }
  have hDis : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support} := by
    exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
      Set.disjoint_left.mp T.disjoint (List.mem_reverse.mp (hP ▸ h₁)) (hQ ▸ h₂)
  let U : SameSegmentTripod S e (!rev) d :=
    ⟨ρ T.right, ρ T.middle, ρ T.left, hlt T.right_lt, hlt T.left_lt, P, Q, T.outside_foot, hDis, L⟩
  have hPrefix : U.secondPrefix.support = T.secondPrefix.support :=
    takeUntil_support_of_support_eq hQ U.link_finish_mem_second T.link_finish_mem_second
  refine ⟨U, rfl, rfl, rfl, ?_, hpI, hPrefix, rfl, ?_⟩
  · exact dropUntil_support_of_support_eq hQ U.link_finish_mem_second T.link_finish_mem_second
  · ext x
    change
      (x ∈ P.walk.support ∨ x ∈ U.secondPrefix.support ∨ x ∈ T.link.walk.support) ↔
      (x ∈ T.first.walk.support ∨ x ∈ T.secondPrefix.support ∨ x ∈ T.link.walk.support)
    rw [hP, List.mem_reverse, hPrefix]

/-- Moving the right foot to a new position through the exterior core
leaves the left foot at or before the old middle foot. -/
theorem reattach_right_of_core_contact {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) {x : V} {k : Fin ((directedPath S (e, rev)).length + 1)}
    (hk : T.right < k) (hx : x ∈ T.shelterCore) (hxS : x ∉ S.carrier.verts) (hxRoot : x ≠ T.link.finish)
    (R : G.Walk x ((directedPath S (e, rev)).getVert k.val))
    (hRO : ∀ z ∈ R.dropLast.support, z ∉ S.carrier.verts)
    (hRaway : ∀ z ∈ R.dropLast.support, z ≠ x → z ∉ T.shelterCore ∪ {a | a ∈ T.leg.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.support = T.leg.support ∧
      U.left ≤ T.middle ∧ U.right = k := by
  classical
  by_cases hP : x ∈ T.secondPrefix.support
  · have hi : x ∈ walkInterior T.secondPrefix :=
      ⟨hP, fun he => hxS (he.symm ▸ T.second.start_mem), hxRoot⟩
    obtain ⟨U, hu, hl, _, hr⟩ := T.reattach_right_of_inner_contact hk hi R hRO hRaway
    exact ⟨U, hu, hl ▸ le_rfl, hr⟩
  · have hxO : x ∈ walkInterior T.first.walk ∨ x ∈ T.link.walk.dropLast.support := by
      rcases hx with h | h | h
      · exact Or.inl ⟨h, fun he => hxS (he.symm ▸ T.first.start_mem),
          fun he => hxS (he.symm ▸ T.first.end_mem)⟩
      · exact (hP h).elim
      · rw [← T.link.walk.support_dropLast_concat T.link.nontrivial, List.mem_append, List.mem_singleton] at h
        exact Or.inr (h.resolve_right hxRoot)
    have hRQ : Disjoint {z | z ∈ R.dropLast.support} {z | z ∈ T.second.walk.support} := by
      apply Set.disjoint_left.mpr
      intro z hz hQ
      have he :
          z ∈ T.secondPrefix.support ∨ z ∈ T.leg.support := by
        change z ∈ T.second.walk.support at hQ
        rw [← T.second.walk.take_spec T.link_finish_mem_second, Walk.mem_support_append_iff] at hQ
        exact hQ
      by_cases hzx : z = x
      · subst z
        exact he.elim hP (fun h => hxRoot (T.shelterCore_meets_leg hx h))
      · exact hRaway z hz hzx (he.imp (fun h => Or.inr (Or.inl h)) id)
    obtain ⟨U, hu, hl, _, hr⟩ := T.reattach_right_of_outer_contact hk hxO R hRO hRQ
    exact ⟨U, hu, hl ▸ T.left_lt.le, hr⟩

/-- The reflected version of the exterior-core exchange moves the
left foot and retains a right foot at or beyond the old middle foot. -/
theorem reattach_left_of_core_contact {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) {x : V} {k : Fin ((directedPath S (e, rev)).length + 1)}
    (hk : k < T.left) (hx : x ∈ T.shelterCore) (hxS : x ∉ S.carrier.verts) (hxRoot : x ≠ T.link.finish)
    (R : G.Walk x ((directedPath S (e, rev)).getVert k.val))
    (hRO : ∀ z ∈ R.dropLast.support, z ∉ S.carrier.verts)
    (hRaway : ∀ z ∈ R.dropLast.support, z ≠ x → z ∉ T.shelterCore ∪ {a | a ∈ T.leg.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.support = T.leg.support ∧
      U.left = k ∧ T.middle ≤ U.right := by
  let n := (directedPath S (e, rev)).length
  let q := directedPath S (e, !rev)
  have hLen : q.length = n := directedPath_flip_length S e rev
  let j : Fin (q.length + 1) := ⟨n - k.val, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hLen.ge)⟩
  have hj : q.getVert j.val = (directedPath S (e, rev)).getVert k.val :=
    directedPath_flip_getVert S e rev (Nat.le_of_lt_succ k.isLt)
  obtain ⟨U, _, hUM, hUR, hUL, _, _, _, hUC⟩ := T.exists_reflected
  have hRoot : U.link.finish = T.link.finish := by
    have hHead {a b : V} (P : G.Walk a b) : P.support.head? = some a := by
      rw [List.head?_eq_some_head P.support_ne_nil, P.head_support]
    have h := congrArg List.head? hUL
    rw [hHead, hHead, Option.some.injEq] at h
    exact h
  have hjU : U.right < j := by
    change U.right.val < n - k.val
    rw [hUR]
    have h1 : k.val < T.left.val := hk
    have h2 : T.left.val ≤ n := Nat.le_of_lt_succ T.left.isLt
    omega
  let Q : G.Walk x (q.getVert j.val) := R.copy rfl hj.symm
  have hQ : Q.dropLast.support = R.dropLast.support := by
    have hR : ¬ R.Nil := fun h => hxS (h.eq.symm ▸ segment_subset S e
      (directedPath_getVert_mem_segment S (e, rev) k.val))
    have hQ : ¬ Q.Nil := fun h => hR ((Walk.nil_copy rfl hj.symm).mp h)
    rw [Walk.support_dropLast hQ, Walk.support_dropLast hR]
    exact congrArg List.dropLast (Walk.support_copy _ _ _)
  obtain ⟨W, hW, hWL, hWR⟩ := U.reattach_right_of_core_contact hjU (hUC.symm ▸ hx) hxS
    (fun h => hxRoot (h.trans hRoot)) Q
    (fun z hz => hRO z (hQ ▸ hz)) (fun z hz hzx h =>
      hRaway z (hQ ▸ hz) hzx (h.imp (fun h => hUC ▸ h) (fun h => hUL ▸ h)))
  obtain ⟨Y, hYL, _, hYR, hY, _, _, _, _⟩ := W.exists_reflected
  have hL : Y.left.val = k.val := by
    rw [hYL, hWR]
    change q.length - (n - k.val) = k.val
    rw [hLen]
    exact Nat.sub_sub_self (Nat.le_of_lt_succ k.isLt)
  have hR' : T.middle.val ≤ Y.right.val := by
    rw [hYR]
    have h₁ : W.left.val ≤ U.middle.val := hWL
    have h₂ : U.middle.val = n - T.middle.val := hUM
    have h₃ : T.middle.val ≤ n := Nat.le_of_lt_succ T.middle.isLt
    change T.middle.val ≤ q.length - W.left.val
    omega
  have hY' : ∃ V : SameSegmentTripod S e (!(!rev)) d,
      V.leg.support = T.leg.support ∧ V.left.val = k.val ∧ T.middle.val ≤ V.right.val :=
    ⟨Y, hY.trans (hW.trans hUL), hL, hR'⟩
  obtain ⟨V, hV, hl, hr⟩ : ∃ V : SameSegmentTripod S e rev d,
      V.leg.support = T.leg.support ∧ V.left.val = k.val ∧ T.middle.val ≤ V.right.val := by
    cases rev <;> exact hY'
  exact ⟨V, hV, Fin.ext hl, hr⟩

end SameSegmentTripod

end Paper2.ExtNT2016
