module

public import Paper2.ExtNT2016.SameSegmentLegExit

/-! A bridge disjoint from the old tripod can enclose a larger
interval when its only available outward foot is the old leg end. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

private theorem tripod_trivial_leg_of_finish {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) (he : T.link.finish = d) : T.leg.Nil := by
  classical
  exact (T.second.isPath.dropUntil T.link_finish_mem_second).nil_iff_eq.mpr he

/-- The second path remains disjoint when the first path uses a
different exterior component and the four feet are distinct. -/
private theorem paths_disjoint_of_external_component {a b c d : V}
    (P : OffLadderPath S a c) (Q : OffLadderPath S b d) (D : Set V)
    (hPC : walkInterior P.walk ⊆ D)
    (hCQ : Disjoint D {x | x ∈ Q.walk.support})
    (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d) :
    Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support} := by
  apply Set.disjoint_left.mpr
  intro x hxP hxQ
  by_cases hxa : x = a
  · subst x
    exact Q.internal_off a hxQ hab had P.start_mem
  · by_cases hxc : x = c
    · subst x
      exact Q.internal_off c hxQ hcb hcd P.end_mem
    · exact Set.disjoint_left.mp hCQ (hPC ⟨hxP, hxa, hxc⟩) hxQ

private theorem directed_rank_mem (S : LadderSubdivision G) (e : LadderEdge) (rev : Bool) (j : ℕ) :
    (directedPath S (e, rev)).getVert j ∈ segmentVerts S e := by
  cases rev with
  | false => exact (S.path e).getVert_mem_support _
  | true =>
    change (S.path e).reverse.getVert j ∈ (S.path e).support
    rw [Walk.getVert_reverse]
    exact (S.path e).getVert_mem_support _

private theorem directed_rank_injective (S : LadderSubdivision G) (e : LadderEdge) (rev : Bool) :
    Function.Injective (fun i : Fin ((directedPath S (e, rev)).length + 1) =>
      (directedPath S (e, rev)).getVert i.val) := by
  have hP : (directedPath S (e, rev)).IsPath := by
    cases rev with
    | false => exact S.isPath e
    | true => exact (S.path e).isPath_reverse_iff.mpr (S.isPath e)
  exact fun i j h => Fin.ext (hP.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h)

/-- An exterior bridge enclosing an old inner foot and attached to
the old outward foot produces a tripod with a trivial final leg. -/
theorem exists_sameSegment_trivial_leg_of_disjoint_component
    (e : LadderEdge) (rev : Bool)
    {l m r : Fin ((directedPath S (e, rev)).length + 1)} (hlm : l < m) (hmr : m < r)
    {d : V} (hd : d ∉ segmentVerts S e)
    (P : OffLadderPath S ((directedPath S (e, rev)).getVert l.val)
      ((directedPath S (e, rev)).getVert r.val))
    (Q : OffLadderPath S ((directedPath S (e, rev)).getVert m.val) d)
    (C : LadderComponent S) (hP : (walkInterior P.walk).Nonempty)
    (hPC : walkInterior P.walk ⊆ componentVerts C) (hdC : d ∈ componentAttachments S C)
    (hCQ : Disjoint (componentVerts C) {x | x ∈ Q.walk.support}) :
    ∃ T : SameSegmentTripod S e rev d, T.left = l ∧ T.middle = m ∧ T.right = r ∧ T.leg.Nil := by
  classical
  let p := directedPath S (e, rev)
  have hi := directed_rank_injective S e rev
  have hld : p.getVert l.val ≠ d := fun h => hd (h ▸ directed_rank_mem S e rev l.val)
  have hrd : p.getVert r.val ≠ d := fun h => hd (h ▸ directed_rank_mem S e rev r.val)
  have hPQ := paths_disjoint_of_external_component P Q (componentVerts C) hPC hCQ (hi.ne hlm.ne) hld
    (hi.ne hmr.ne.symm) hrd
  obtain ⟨hdS, a, ha, hda⟩ := hdC
  obtain ⟨x, hx, y, hy, R, hR, hRC, hAvoid, _⟩ := core_connector (componentVerts_connected C)
    hP (singleton_nonempty a) hPC (singleton_subset_iff.mpr ha)
  have he : y = a := hy
  subst y
  let W := R.concat hda.symm
  have hWm {w : V} (hw : w ∈ W.support) : w ∈ R.support ∨ w = d := by
    change w ∈ (R.concat hda.symm).support at hw
    rwa [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
  have hWP (w : V) (hw : w ∈ W.support) (hwP : w ∈ P.walk.support) : w = x := by
    rcases hWm hw with hwR | rfl
    · have hwS := componentVerts_outside C (hRC w hwR)
      exact not_ne_iff.mp fun hne => hAvoid w hwR hne
        ⟨hwP, fun h => hwS (h.symm ▸ P.start_mem), fun h => hwS (h.symm ▸ P.end_mem)⟩
    · exact (P.internal_off _ hwP hld.symm hrd.symm hdS).elim
  let L : SameSegmentTripodLink P Q := {
    start := x
    finish := d
    on_first := hx
    on_second := Or.inr rfl
    walk := W
    isPath := hR.concat (fun h => componentVerts_outside C (hRC d h) hdS) _
    nontrivial := fun h => componentVerts_outside C (h.eq ▸ hPC hx) hdS
    avoids_carrier := fun w hw hn => componentVerts_outside C (hRC w ((hWm hw).resolve_right hn))
    first_contact := hWP
    second_contact := fun w hw hwQ =>
      (hWm hw).elim (fun h => (Set.disjoint_left.mp hCQ (hRC w h) hwQ).elim) id
  }
  let T : SameSegmentTripod S e rev d := ⟨l, m, r, hlm, hmr, P, Q, hd, hPQ, L⟩
  exact ⟨T, rfl, rfl, rfl, tripod_trivial_leg_of_finish T rfl⟩

/-- A connected exterior set approaching the old leg root can link
the new outer path to the same leg at that root. -/
theorem exists_sameSegment_fixed_leg_of_connected_core
    (e : LadderEdge) (rev : Bool)
    {l m r : Fin ((directedPath S (e, rev)).length + 1)} (hlm : l < m) (hmr : m < r)
    {d v : V} (hd : d ∉ segmentVerts S e)
    (P : OffLadderPath S ((directedPath S (e, rev)).getVert l.val)
      ((directedPath S (e, rev)).getVert r.val))
    (Q : OffLadderPath S ((directedPath S (e, rev)).getVert m.val) d)
    (A : G.Walk ((directedPath S (e, rev)).getVert m.val) v) (L : G.Walk v d)
    (hAL : A.append L = Q.walk) (hvQ : v ∈ walkInterior Q.walk ∨ v = d)
    (D : Set V) (hD : (G.induce D).Connected) (hDO : D ⊆ S.carrier.vertsᶜ)
    (hP : (walkInterior P.walk).Nonempty) (hPD : walkInterior P.walk ⊆ D)
    (hvD : ∃ a ∈ D, G.Adj v a) (hDQ : Disjoint D {x | x ∈ Q.walk.support}) :
    ∃ T : SameSegmentTripod S e rev d,
      T.left = l ∧ T.middle = m ∧ T.right = r ∧ T.link.finish = v ∧ T.leg.support = L.support := by
  classical
  let p := directedPath S (e, rev)
  have hi := directed_rank_injective S e rev
  have hld : p.getVert l.val ≠ d := fun h => hd (h ▸ directed_rank_mem S e rev l.val)
  have hrd : p.getVert r.val ≠ d := fun h => hd (h ▸ directed_rank_mem S e rev r.val)
  have hPQ := paths_disjoint_of_external_component P Q D hPD hDQ (hi.ne hlm.ne) hld
    (hi.ne hmr.ne.symm) hrd
  have hv : v ∈ Q.walk.support := hvQ.elim And.left (fun he => he.symm ▸ Q.walk.end_mem_support)
  have hvOut : v ∉ D := fun h => Set.disjoint_left.mp hDQ h hv
  obtain ⟨a, ha, hva⟩ := hvD
  obtain ⟨x, hx, y, hy, R, hR, hRD, hAvoid, _⟩ := core_connector hD
    hP (singleton_nonempty a) hPD (singleton_subset_iff.mpr ha)
  have he : y = a := hy
  subst y
  let W := R.concat hva.symm
  have hWm {w : V} (hw : w ∈ W.support) : w ∈ R.support ∨ w = v := by
    change w ∈ (R.concat hva.symm).support at hw
    rwa [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
  have hWP (w : V) (hw : w ∈ W.support) (hwP : w ∈ P.walk.support) : w = x := by
    rcases hWm hw with hwR | hwv
    · have hwS := hDO (hRD w hwR)
      exact not_ne_iff.mp fun hne => hAvoid w hwR hne
        ⟨hwP, fun he => hwS (he.symm ▸ P.start_mem), fun he => hwS (he.symm ▸ P.end_mem)⟩
    · exact (Set.disjoint_left.mp hPQ hwP (hwv.symm ▸ hv)).elim
  let J : SameSegmentTripodLink P Q := {
    start := x
    finish := v
    on_first := hx
    on_second := hvQ
    walk := W
    isPath := hR.concat (fun h => hvOut (hRD v h)) _
    nontrivial := fun h => hvOut (h.eq ▸ hPD hx)
    avoids_carrier := fun w hw hn => hDO (hRD w ((hWm hw).resolve_right hn))
    first_contact := hWP
    second_contact := fun w hw hwQ =>
      (hWm hw).elim (fun h => (Set.disjoint_left.mp hDQ (hRD w h) hwQ).elim) id
  }
  let T : SameSegmentTripod S e rev d := ⟨l, m, r, hlm, hmr, P, Q, hd, hPQ, J⟩
  have hA : A.IsPath := (show (A.append L).IsPath from hAL.symm ▸ Q.isPath).of_append_left
  have hDrop (W' : G.Walk (p.getVert m.val) d) (hw : v ∈ W'.support) (he : A.append L = W') :
      W'.dropUntil v hw = L := by
    subst W'
    exact drop_at_append_contact A L hA hw
  exact ⟨T, rfl, rfl, rfl, rfl, congrArg Walk.support (hDrop Q.walk _ hAL)⟩

/-- When the escape runs right from a sheltered point in a disjoint
component with an attachment at the old outward foot, its ends
enclose a new tripod with a trivial final leg. The alternate inner
path is used when the escape starts after the old inner foot. -/
theorem SameSegmentTripod.reattach_right_of_disjoint_component
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d)
    {k j : Fin ((directedPath S (e, rev)).length + 1)}
    (hk : T.shelters k.val) (hj : T.right < j)
    (P : OffLadderPath S ((directedPath S (e, rev)).getVert k.val)
      ((directedPath S (e, rev)).getVert j.val))
    (C : LadderComponent S) (hP : (walkInterior P.walk).Nonempty)
    (hPC : walkInterior P.walk ⊆ componentVerts C) (hdC : d ∈ componentAttachments S C)
    (hCQ : Disjoint (componentVerts C) {x | x ∈ T.second.walk.support})
    (Q' : OffLadderPath S ((directedPath S (e, rev)).getVert T.right.val) d)
    (hCQ' : Disjoint (componentVerts C) {x | x ∈ Q'.walk.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.left = k ∧ U.right = j ∧ U.leg.Nil := by
  by_cases hm : k < T.middle
  · obtain ⟨U, h₁, _, h₂, hL⟩ := exists_sameSegment_trivial_leg_of_disjoint_component
      e rev hm (T.right_lt.trans hj) T.outside_foot P T.second C hP hPC hdC hCQ
    exact ⟨U, h₁, h₂, hL⟩
  · obtain ⟨U, h₁, _, h₂, hL⟩ := exists_sameSegment_trivial_leg_of_disjoint_component
      e rev (show k < T.right from hk.2) hj T.outside_foot P Q' C hP hPC hdC hCQ'
    exact ⟨U, h₁, h₂, hL⟩

/-- The disjoint-component extension towards the left end of the
segment. -/
theorem SameSegmentTripod.reattach_left_of_disjoint_component
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d)
    {k j : Fin ((directedPath S (e, rev)).length + 1)}
    (hk : T.shelters k.val) (hj : j < T.left)
    (P : OffLadderPath S ((directedPath S (e, rev)).getVert j.val)
      ((directedPath S (e, rev)).getVert k.val))
    (C : LadderComponent S) (hP : (walkInterior P.walk).Nonempty)
    (hPC : walkInterior P.walk ⊆ componentVerts C) (hdC : d ∈ componentAttachments S C)
    (hCQ : Disjoint (componentVerts C) {x | x ∈ T.second.walk.support})
    (Q' : OffLadderPath S ((directedPath S (e, rev)).getVert T.left.val) d)
    (hCQ' : Disjoint (componentVerts C) {x | x ∈ Q'.walk.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.left = j ∧ U.right = k ∧ U.leg.Nil := by
  by_cases hm : T.middle < k
  · obtain ⟨U, h₁, _, h₂, hL⟩ := exists_sameSegment_trivial_leg_of_disjoint_component
      e rev (hj.trans T.left_lt) hm T.outside_foot P T.second C hP hPC hdC hCQ
    exact ⟨U, h₁, h₂, hL⟩
  · obtain ⟨U, h₁, _, h₂, hL⟩ := exists_sameSegment_trivial_leg_of_disjoint_component
      e rev hj (show T.left < k from hk.1) T.outside_foot P Q' C hP hPC hdC hCQ'
    exact ⟨U, h₁, h₂, hL⟩

end Paper2.ExtNT2016
