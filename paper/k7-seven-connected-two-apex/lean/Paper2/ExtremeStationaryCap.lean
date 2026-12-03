module

public import Paper2.StationaryCapEndpoints

/-! The non-rural cap is impossible even when its cross uses the
fourth stationary endpoint. -/

@[expose] public section

namespace Paper2.GroupedRailSections.RepeatedExtremeTriple

open Set SimpleGraph SectionRailBoundary CapModels

variable {V : Type} [Finite V] {G : SimpleGraph V} {q n groups g w : ℕ}
variable {D : GroupedRailSections G q n groups g} {j : Fin n}
variable (T : RepeatedExtremeTriple D j w)

omit [Finite V] in
theorem two_collars_available (hqw : q ≤ w) : 12 * T.t ^ 2 + 2 ≤ sectionGroupSize w := by
  have htq : T.t ≤ q := by simpa using Fintype.card_le_of_injective T.rail T.rail.injective
  have hp : T.t ^ 2 ≤ (w+2)^2 := Nat.pow_le_pow_left (by omega) _
  have hp' : 0 < (w+2)^2 := by positivity
  unfold sectionGroupSize
  omega

/-- Every exterior cross yields a (K_7)-minor, including a cross
whose fourth end is the surviving far stationary attachment. -/
theorem k7_of_exterior_cross_from_zero (hqw : q ≤ w) (side : T.side = 0)
    (one : (D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple).ncard ≤ 1)
    (onlyFar : ∀ d ∈ D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple,
      ∀ x ∈ D.grouped.advancingSectionVertices T.first_lt_last.le T.rail, G.Adj d x →
        x ∈ (D.grouped.route T.first_lt_last.le (T.rail (sideRail T.width 1))).support)
    (X : T.ExteriorCross) : HasK7Minor G := by
  by_cases hord : ∀ i, (X.ends i).val < T.t+T.t
  · exact T.k7_of_ordinary_cross_from_zero hqw side X hord
  obtain ⟨ordinary,hw⟩ := stationary_index_last X.ordered one hord
  let a := T.first
  let b := T.last
  let L := shiftToLeft T.t X.ends
  let E := PortalOrder.literal (hab := T.first_lt_last.le) T.triple_actual.2.1 T.moving T.advances
  let d := E.boundary (X.ends 3)
  have hd : d ∈ D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple := by
    have h : d ∈ range E.boundary := mem_range_self (X.ends 3)
    have nb : d ∉ range (D.grouped.stripEnd a b T.rail) := fun h => Nat.not_lt_of_ge hw (E.ordinary_index h)
    change d ∈ range (D.grouped.stripBoundary (hab := T.first_lt_last.le) T.rail T.triple
      T.moving T.advances T.triple_actual.2.1) at h
    rw [D.grouped.stripBoundary_range] at h
    exact h.resolve_left nb
  have hs := D.grouped.advancingSectionStationary_subset T.first_lt_last.le T.rail hd.1
  let μ := 6*T.t^2+2
  have budget : μ + 6*T.t^2 ≤ sectionGroupSize w := by
    have h := T.two_collars_available hqw
    change 6*T.t^2+2 + 6*T.t^2 ≤ sectionGroupSize w
    omega
  obtain ⟨p,_⟩ := T.active_nonempty
  have order := T.block_nonempty p
  have margins := T.collars p
  have room : a.val+μ < b.val := by
    change (T.left p).val < (T.right p).val at order
    change T.start+1+μ < T.start+cleanSectionCount w-1
    omega
  let c : Fin (groups+1) :=
    if L then ⟨a.val+μ,by have := b.isLt; omega⟩
    else ⟨b.val-μ,by have := b.isLt; omega⟩
  have c_left (h : L = true) : c.val = a.val+μ := by simp [c,h]
  have c_right (h : L = false) : c.val = b.val-μ := by simp [c,h]
  have μpos : 0 < μ := by unfold μ; omega
  have hac : a < c := by
    change a.val < c.val
    cases h : L
    · rw [c_right h]; omega
    · rw [c_left h]; omega
  have hcb : c < b := by
    change c.val < b.val
    cases h : L
    · rw [c_right h]; omega
    · rw [c_left h]; omega
  have hab := T.first_lt_last
  have ht := T.width
  let bottom : Fin T.t := ⟨0,by omega⟩
  let far : Fin T.t := ⟨T.t-1,by omega⟩
  have far_eq : far = sideRail T.width 1 := rfl
  have hFar (x : V) (hx : x ∈ D.grouped.advancingSectionVertices hab.le T.rail) (he : G.Adj d x) :
      x ∈ (D.grouped.route hab.le (T.rail far)).support := by
    rw [far_eq]
    exact onlyFar d hd x hx he
  have diff : bottom ≠ far := by
    intro h
    have he := congrArg Fin.val h
    change 0 = T.t-1 at he
    omega
  have adv : ∀ i, D.grouped.contact (newLeft L a c) (T.rail i) ≠
      D.grouped.contact (newRight L c b) (T.rail i) :=
    fun i => RailDecomp.neq_of_not_stationary D.grouped_homogeneous (new_window_pos L hac hcb) (T.moving i)
  obtain ⟨s,hOrigin⟩ := moved_origins E X.ends ordinary X.ordered ht
  have hPair : Nonempty (EndShift D.grouped T.rail (shiftLeft L a c) (shiftRight L c b) (stripOld L a b) c
      d s bottom far (shift_window_pos L hac hcb).le) := by
    cases hl : L with
    | false =>
      let u : Fin (groups+1) := ⟨c.val+1,by have hb := b.isLt; have hc := c_right hl; unfold μ at hc; omega⟩
      let v : Fin (groups+1) := ⟨c.val+2,by have hb := b.isLt; have hc := c_right hl; unfold μ at hc; omega⟩
      have hcu : c < u := Nat.lt_succ_self _
      have huv : u < v := Nat.lt_succ_self _
      have hvb : v < b := by
        have hc := c_right hl
        have htpos : 0 < 6*T.t^2 := by positivity
        change c.val+2 < b.val
        unfold μ at hc
        omega
      have space : v.val+6*T.t^2 ≤ b.val := by
        have hc := c_right hl
        change c.val+2+6*T.t^2 ≤ b.val
        unfold μ at hc
        omega
      obtain ⟨x,hx,hedge⟩ := far_neighbour_in_subslab D.grouped_homogeneous hab hcu hac.le
        (huv.trans hvb).le hd.1 hFar
      simpa [shiftLeft,shiftRight,stripOld,hl] using right_end_shift D.grouped_homogeneous T.moving
        T.capReference T.cap_adjacent space hvb huv hcu hs s bottom far diff hx hedge
    | true =>
      let u : Fin (groups+1) := ⟨a.val+6*T.t^2,by have hb := b.isLt; unfold μ at room; omega⟩
      let v : Fin (groups+1) := ⟨a.val+6*T.t^2+1,by have hb := b.isLt; unfold μ at room; omega⟩
      have hau : a < u := by
        have hp : 0 < 6*T.t^2 := by positivity
        change a.val < a.val+6*T.t^2
        omega
      have huv : u < v := Nat.lt_succ_self _
      have hvc : v < c := by
        have hc := c_left hl
        change a.val+6*T.t^2+1 < c.val
        unfold μ at hc
        omega
      obtain ⟨x,hx,hedge⟩ := far_neighbour_in_subslab D.grouped_homogeneous hab hvc
        (hau.trans huv).le hcb.le hd.1 hFar
      simpa [shiftLeft,shiftRight,stripOld,hl] using left_end_shift D.grouped_homogeneous T.moving
        T.capReference T.cap_adjacent (show a.val+6*T.t^2 ≤ u.val from le_rfl)
        hau huv hvc hs s bottom far diff hx hedge
  obtain ⟨P⟩ := hPair
  let N := PortalOrder.ordinary (new_window_pos L hac hcb).le adv
  obtain ⟨Y⟩ := cross_of_end_shift D.grouped_homogeneous hac hcb T.triple_actual.2.1 T.moving adv X
    E.covers ht ordinary (show L = shiftToLeft T.t X.ends from rfl) hs (show E.boundary (X.ends 3) = d from rfl)
    s bottom far P hOrigin (moved_bottom X.ends ht ordinary N) (moved_far X.ends ht ordinary N)
    (fixed_endpoint E X.ends ht ordinary N)
  have hleft (i : Fin T.blocks) : (newLeft L a c).val + 6*T.t^2 ≤ (T.left i).val := by
    have h := (T.collars i).1
    change a.val+sectionGroupSize w ≤ (T.left i).val at h
    cases hl : L
    · change a.val + 6*T.t^2 ≤ (T.left i).val
      omega
    · change c.val + 6*T.t^2 ≤ (T.left i).val
      rw [c_left hl]
      omega
  have hright (i : Fin T.blocks) : (T.right i).val + 6*T.t^2 ≤ (newRight L c b).val := by
    have h := (T.collars i).2
    have hb : (T.right i).val + sectionGroupSize w ≤ b.val := by
      change (T.right i).val+sectionGroupSize w ≤ T.start+cleanSectionCount w-1
      omega
    cases hl : L
    · change (T.right i).val + 6*T.t^2 ≤ c.val
      rw [c_right hl]
      omega
    · change (T.right i).val + 6*T.t^2 ≤ b.val
      omega
  exact T.k7_of_window_cross side (new_window_pos L hac hcb) N Y hleft hright (fun i => (Y.ends i).isLt)

end Paper2.GroupedRailSections.RepeatedExtremeTriple
